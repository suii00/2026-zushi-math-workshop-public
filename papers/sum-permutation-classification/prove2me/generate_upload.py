#!/usr/bin/env python3
"""Generate Paper 1's Prove2Me tree from the Stage 1/2 Lean extractors.

All declaration spans, proof cuts, docstring removal, and declaration-head
renames use the elaborator-produced JSON facts.  No declaration is located by
regular expression or by hand-splitting source text.
"""
from __future__ import annotations

import argparse
import json
from collections import defaultdict, deque
from pathlib import Path

MODULES = ["Defs", "Interval", "Reflection", "TwoMatching", "Main"]
MODULE_ORDER = {f"SumPerm.{m}": i for i, m in enumerate(MODULES)}
MATHLIB_IMPORTS = [
    "Mathlib.GroupTheory.Perm.Basic",
    "Mathlib.Data.Set.Card",
    "Mathlib.Data.Nat.Find",
    "Mathlib.LinearAlgebra.Matrix.Determinant.Basic",
]
DEF_MODULES = ["Defs", "Reflection", "TwoMatching", "Main"]
DEF_BUNDLE = {m: f"Def_SumPerm_{m}" for m in DEF_MODULES}
PAPER_TARGETS = {
    "SumPerm.classification_iff",
    "SumPerm.classification_iff_ncard",
    "SumPerm.pow_two_hasUniqueSumPerm",
    "SumPerm.pow_two_add_one_hasUniqueSumPerm",
    "SumPerm.canonicalSet_imp_uniqueInDyadic",
    "SumPerm.canonicalPrefix_inter_le",
    "SumPerm.reflection_unique",
    "SumPerm.canonicalSet_imp_uniqueSumPerm",
    "SumPerm.uniqueSumPerm_involution",
    "SumPerm.reflection_structure",
    "SumPerm.canonicalSet_reflection_recursion",
    "SumPerm.det_sumMatrix_eq_sign",
    "SumPerm.det_sumMatrix_pm_one",
    "SumPerm.det_sumMatrix_eq_neg_one_pow",
    "SumPerm.two_matchings_of_extra",
    "SumPerm.uniqueSumPerm_imp_canonicalSet",
    "SumPerm.uniqueSumPerm_imp_uniqueInDyadic",
    "SumPerm.uniqueInDyadic_imp_canonicalSet",
    "SumPerm.exists_canonicalPrefix",
    "SumPerm.canonicalPrefix_unique",
    "SumPerm.canonicalRestrictions_bijOn",
    "SumPerm.canonicalRestrictions_ncard",
    "SumPerm.goodRestrictions_bijOn",
    "SumPerm.goodRestrictions_ncard",
}


def load_jsonl(path: Path):
    return [json.loads(line) for line in path.read_text().splitlines() if line.strip()]


def slug(name: str) -> str:
    return name.replace(".", "_")


def byte_slice(data: bytes, start: dict, end: dict) -> bytes:
    return data[start["offset"] : end["offset"]]


def edit_span(data: bytes, base: int, edits):
    """Apply (absolute_start, absolute_end, replacement_bytes) right-to-left."""
    out = data
    for start, end, replacement in sorted(edits, reverse=True):
        s, e = start - base, end - base
        assert 0 <= s <= e <= len(out), (base, start, end, len(out))
        out = out[:s] + replacement + out[e:]
    return out


class Planner:
    def __init__(self, root: Path, extraction: Path):
        self.root = root
        self.extraction = extraction
        self.source = {
            f"SumPerm.{m}": (root / "SumPerm" / f"{m}.lean").read_bytes()
            for m in MODULES
        }
        graph = load_jsonl(extraction / "decl_graph.jsonl")
        self.facts = {}
        self.refs = {}
        for m in MODULES:
            rows = load_jsonl(extraction / f"{m}.sketch.jsonl")
            self.facts[f"SumPerm.{m}"] = [r for r in rows if r["kind"] == "decl"]
            self.refs[f"SumPerm.{m}"] = [r for r in rows if r["kind"] == "ref"]
        self.decls = {}
        self.span_to_name = {}
        for row in graph:
            if row["startLine"] == 0:
                continue
            name = row["userName"]
            # This project has no private declarations. Keep the stable userName
            # join required by the playbook in case that changes.
            candidates = [
                d for d in self.facts[row["module"]]
                if d["declStart"]["line"] <= row["startLine"] <= d["declEnd"]["line"]
            ]
            assert candidates, f"No Stage 2 declaration fact for {name}"
            fact = min(
                candidates,
                key=lambda d: d["declEnd"]["line"] - d["declStart"]["line"],
            )
            key = (row["module"], fact["declStart"]["offset"], fact["declEnd"]["offset"])
            if key in self.span_to_name:
                # Compiler companions sharing a source command are provided by
                # that command, not uploaded independently.
                continue
            row = dict(row)
            row["fact"] = fact
            row["proofLines"] = (
                fact["declEnd"]["line"] - fact["valStart"]["line"]
                if fact["valStart"] is not None else 0
            )
            self.decls[name] = row
            self.span_to_name[key] = name
        assert len(self.decls) == 69, len(self.decls)
        self.reachable = self.closure(PAPER_TARGETS, include_value=True)
        missing = PAPER_TARGETS - self.decls.keys()
        assert not missing, missing
        self.defs = {
            n for n, r in self.decls.items()
            if n in self.reachable and r["kind"] == "def"
        }
        assert len(self.defs) == 12, sorted(self.defs)
        self.embedded = self.embedded_theorems()
        self.nodes = self.classify_nodes()
        self.inlines = {
            n for n in self.reachable
            if n in self.decls and self.decls[n]["kind"] == "theorem"
            and n not in self.nodes and n not in self.embedded
        }
        self.node_deps = {n: set() for n in self.nodes}
        self.inline_deps = {n: set() for n in self.nodes}
        for node in self.nodes:
            selected = self.inline_closure(node)
            self.inline_deps[node] = selected
            deps = set()
            for n in selected | {node}:
                deps |= {
                    d for d in self.decls[n]["valueDeps"]
                    if d in self.nodes and d != node
                }
                deps |= {
                    d for d in self.decls[n]["typeDeps"]
                    if d in self.nodes and d != node
                }
            self.node_deps[node] = deps

    def closure(self, seeds, include_value: bool):
        seen = set(seeds)
        work = deque(seeds)
        while work:
            n = work.popleft()
            row = self.decls.get(n)
            if row is None:
                continue
            deps = set(row["typeDeps"])
            if include_value:
                deps |= set(row["valueDeps"])
            for dep in deps:
                if dep not in seen:
                    seen.add(dep)
                    work.append(dep)
        return seen

    def embedded_theorems(self):
        # A Definitions bundle may not import a sorry-stub theorem. Start with
        # every theorem cited by a def body and close through proof dependencies.
        seeds = {
            dep for n in self.defs
            for dep in self.decls[n]["valueDeps"]
            if dep in self.decls and self.decls[dep]["kind"] == "theorem"
        }
        embedded = set()
        work = deque(seeds)
        while work:
            n = work.popleft()
            if n in embedded or n not in self.decls:
                continue
            if self.decls[n]["kind"] != "theorem":
                continue
            embedded.add(n)
            for dep in self.decls[n]["valueDeps"]:
                if dep in self.decls and self.decls[dep]["kind"] == "theorem":
                    work.append(dep)
        assert embedded == {
            "SumPerm.IsCanonicalSeq.pow_two",
            "SumPerm.IsCanonicalPrefix.singleton_two",
            "SumPerm.IsCanonicalPrefix.insert_next",
            "SumPerm.exists_canonicalPrefix",
        }, sorted(embedded)
        return embedded

    def classify_nodes(self):
        candidates = {
            n for n in self.reachable
            if n in self.decls and self.decls[n]["kind"] == "theorem"
            and n not in self.embedded
        }
        nodes = {
            n for n in candidates
            if n in PAPER_TARGETS or self.decls[n]["proofLines"] > 40
        }
        changed = True
        while changed:
            changed = False
            for n in sorted(candidates - nodes):
                r = self.decls[n]
                lines = r["proofLines"]
                if not (11 <= lines <= 40):
                    continue
                consumers = [
                    other for other, orow in self.decls.items()
                    if other in self.reachable and n in orow["valueDeps"]
                ]
                cross_file = any(
                    self.decls[other]["module"] != r["module"] for other in consumers
                )
                used_by_two_nodes = sum(other in nodes for other in consumers) >= 2
                has_doc = r["fact"]["docstring"] is not None
                if cross_file or used_by_two_nodes or has_doc:
                    nodes.add(n)
                    changed = True
        return nodes

    def inline_closure(self, node: str):
        selected = set()
        work = deque(self.decls[node]["valueDeps"])
        while work:
            n = work.popleft()
            if n not in self.decls or n in selected:
                continue
            if n in self.nodes or n in self.embedded or self.decls[n]["kind"] != "theorem":
                continue
            selected.add(n)
            work.extend(self.decls[n]["valueDeps"])
        return selected

    def binding_ref(self, name: str):
        r = self.decls[name]
        f = r["fact"]
        refs = [
            ref for ref in self.refs[r["module"]]
            if ref["const"] == r["name"]
            and f["declStart"]["offset"] <= ref["start"]["offset"]
            and ref["end"]["offset"] <= f["valStart"]["offset"]
        ]
        assert refs, f"No binding reference for {name}"
        return min(refs, key=lambda ref: ref["start"]["offset"])

    def target_text(self, name: str, replacement: str, stub: bool):
        r = self.decls[name]
        f = r["fact"]
        src = self.source[r["module"]]
        end = f["valStart"] if stub else f["declEnd"]
        base = f["declStart"]["offset"]
        data = src[base : end["offset"]]
        edits = []
        if f["docstring"] is not None:
            ds, de = f["docstring"]["start"], f["docstring"]["end"]
            edits.append((ds["offset"], de["offset"], b""))
        ref = self.binding_ref(name)
        edits.append((ref["start"]["offset"], ref["end"]["offset"], replacement.encode()))
        # Prove2Me requires a top-level `theorem solution`, and theorem stubs
        # use the same declaration kind. The binding ref fixes the exact head;
        # this only normalizes an elaborator-confirmed `lemma` keyword.
        head = ref["start"]["offset"]
        if src[head - 6 : head] == b"lemma ":
            edits.append((head - 6, head, b"theorem "))
        else:
            assert src[head - 8 : head] == b"theorem ", name
        data = edit_span(data, base, edits)
        if stub:
            data += b":= by sorry"
        return data.decode()

    def skeleton(self, module: str, keep: set[str]):
        """Original module body minus every unselected declaration span."""
        src = self.source[module]
        lines = src.splitlines(keepends=True)
        offset = 0
        header_end = 0
        for line in lines:
            offset += len(line)
            if line.startswith(b"import "):
                header_end = offset
            elif header_end and line.strip():
                break
        body = src[header_end:]
        removals = []
        for n, r in self.decls.items():
            if r["module"] != module or n in keep:
                continue
            f = r["fact"]
            removals.append((f["declStart"]["offset"], f["declEnd"]["offset"], b""))
        # Deduplicate compiler companions sharing a declaration command.
        removals = list({(s, e, b): None for s, e, b in removals})
        body = edit_span(body, header_end, removals)
        return body.decode().strip("\n")

    def imports(self, extra=(), definitions=True):
        lines = ["-- Generated mechanically from Stage 1/2 Lean facts; do not hand-split."]
        if definitions:
            lines.append("import Definitions.Def_SumPerm_Main")
        lines += [f"import {x}" for x in extra]
        lines += [f"import {x}" for x in MATHLIB_IMPORTS]
        return "\n".join(dict.fromkeys(lines)) + "\n\n"

    def write_tree(self, out: Path):
        for sub in ["Definitions", "Theorems", "Solutions"]:
            (out / sub).mkdir(parents=True, exist_ok=True)
        # Definitions: original source skeletons, with def-embedded proof closure.
        previous = None
        for m in DEF_MODULES:
            module = f"SumPerm.{m}"
            keep = {
                n for n, r in self.decls.items()
                if r["module"] == module and (n in self.defs or n in self.embedded)
            }
            assert keep
            extra = [f"Definitions.{previous}"] if previous else []
            text = self.imports(extra=extra, definitions=False)
            text += self.skeleton(module, keep) + "\n"
            (out / "Definitions" / f"{DEF_BUNDLE[m]}.lean").write_text(text)
            previous = DEF_BUNDLE[m]
        # Exact upload text for every theorem stub.
        for n in sorted(self.nodes, key=lambda n: (MODULE_ORDER[self.decls[n]["module"]], self.decls[n]["startLine"])):
            r = self.decls[n]
            type_nodes = sorted(d for d in r["typeDeps"] if d in self.nodes and d != n)
            extra = [f"Theorems.Thm_{slug(d)}" for d in type_nodes]
            text = self.imports(extra=extra)
            text += "open SumPerm\n\n"
            text += self.target_text(n, n, stub=True) + "\n"
            (out / "Theorems" / f"Thm_{slug(n)}.lean").write_text(text)
        # Solutions: inline helpers grouped in their original namespace/variable
        # contexts, then a genuinely top-level theorem solution.
        for n in sorted(self.nodes, key=lambda n: (MODULE_ORDER[self.decls[n]["module"]], self.decls[n]["startLine"])):
            extra = [f"Theorems.Thm_{slug(d)}" for d in sorted(self.node_deps[n])]
            text = self.imports(extra=extra)
            inlines = self.inline_deps[n]
            for m in MODULES:
                module = f"SumPerm.{m}"
                keep = {d for d in inlines if self.decls[d]["module"] == module}
                if keep:
                    text += self.skeleton(module, keep) + "\n\n"
            text += "open SumPerm in\n"
            text += self.target_text(n, "solution", stub=False) + "\n"
            (out / "Solutions" / f"Sol_{slug(n)}.lean").write_text(text)
        self.write_plan(out)

    def write_plan(self, out: Path):
        # Leaves-first topological order over solution imports.
        remaining = set(self.nodes)
        order = []
        while remaining:
            ready = sorted(n for n in remaining if not (self.node_deps[n] & remaining))
            assert ready, "Cycle in theorem dependency plan"
            order.extend(ready)
            remaining -= set(ready)
        plan = {
            "project": "Paper 1 — Sum Permutation Classification",
            "tag": "sum-permutation-classification",
            "headline": "SumPerm.classification_iff_ncard",
            "source_modules": [f"SumPerm/{m}.lean" for m in MODULES],
            "definitions": [
                {
                    "module": f"SumPerm.{m}",
                    "file": f"Definitions/{DEF_BUNDLE[m]}.lean",
                    "declarations": sorted(
                        n for n, r in self.decls.items()
                        if r["module"] == f"SumPerm.{m}"
                        and (n in self.defs or n in self.embedded)
                    ),
                }
                for m in DEF_MODULES
            ],
            "nodes": [
                {
                    "name": n,
                    "module": self.decls[n]["module"],
                    "source_lines": [self.decls[n]["startLine"], self.decls[n]["endLine"]],
                    "proof_lines": self.decls[n]["proofLines"],
                    "paper_target": n in PAPER_TARGETS,
                    "theorem_file": f"Theorems/Thm_{slug(n)}.lean",
                    "solution_file": f"Solutions/Sol_{slug(n)}.lean",
                    "node_dependencies": sorted(self.node_deps[n]),
                    "inline_helpers": sorted(self.inline_deps[n]),
                }
                for n in order
            ],
            "embedded_theorems": sorted(self.embedded),
            "unreachable_declarations": sorted(set(self.decls) - self.reachable),
        }
        (out.parent / "papers" / "sum-permutation-classification" / "prove2me" / "upload_plan.json").write_text(
            json.dumps(plan, indent=2, ensure_ascii=False) + "\n"
        )
        # Also place the plan beside the generated tree for uploader tooling.
        (out / "upload_plan.json").write_text(json.dumps(plan, indent=2, ensure_ascii=False) + "\n")
        print(f"Generated {len(DEF_MODULES)} definition bundles and {len(self.nodes)} theorem/solution pairs in {out}")
        print(f"Unreachable declarations omitted: {len(set(self.decls) - self.reachable)}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--extraction", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    root = args.root.resolve()
    extraction = args.extraction or root / ".scratch" / "prove2me-sumperm"
    out = args.out or root / "prove2me_workspace"
    planner = Planner(root, extraction)
    planner.write_tree(out)


if __name__ == "__main__":
    main()
