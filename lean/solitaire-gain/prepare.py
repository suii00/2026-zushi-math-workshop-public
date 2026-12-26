"""Generate and type-check the five Prove2Me problems and solutions offline."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

# Run with lake env after building SolitaireGain. Read source positions from
# the two Lean extractors in prove2me_workspace, never from textual searches.
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("workspace", type=Path, help="local checkout of prove2me_workspace")
scripts = parser.parse_args().workspace.resolve() / "scripts"
for filename, expected in {
    "extract_decl_graph.lean": "e421a1d7bb1847697de699ecc6e9d66a1e47fb17c876e627fd665c4ad68db622",
    "extract_sketch_info.lean": "e0a9164a476c61b6da70592e3c7e8f4267910ac3d433d9fd13e6ccca7b7e801b",
}.items():
    if hashlib.sha256((scripts / filename).read_bytes()).hexdigest() != expected:
        parser.error(f"unexpected version of {filename}, see README.md")

out = Path(tempfile.mkdtemp(dir=".lake", prefix="prove2me-")).resolve()
print(out.relative_to(Path.cwd()), flush=True)
env = os.environ.copy()
env["LEAN_PATH"] = str(out) + os.pathsep + env["LEAN_PATH"]
for folder in ("Definitions", "Theorems", "Solutions"):
    (out / folder).mkdir()


def lean(*args):
    subprocess.run(["lean", "-DautoImplicit=false", *args], cwd=out, env=env, check=True)


graph = (scripts / "extract_decl_graph.lean").read_text()
(out / "Graph.lean").write_text(graph.replace("SumSquares", "SolitaireGain"))
lean("Graph.lean")
rows = [json.loads(line) for line in (out / "decl_graph.jsonl").read_text().splitlines()]
nodes = {row["name"]: row for row in rows}
modules = ["Rules", "Game", "Repair", "Gain", "Nine"]
targets = ["EdgeLoss.finish_independent", "EdgeLoss.TargetRepair.repair",
           "EdgeLoss.TargetRepair.adding", "EdgeLoss.gain_le_two", "EdgeLoss.Nine.sharp"]
sources, spans, heads = {}, {}, {}
for mod in modules:
    path = Path("SolitaireGain", mod + ".lean")
    sources[mod] = path.read_bytes()
    facts = subprocess.check_output(["lean", "--run", scripts / "extract_sketch_info.lean",
                                     path, "EdgeLoss"], text=True)
    facts = [json.loads(line) for line in facts.splitlines()]
    for name, row in nodes.items():
        if row["module"] != "SolitaireGain." + mod or not row["startLine"]:
            continue
        decl, = [d for d in facts if d["kind"] == "decl" and
                 d["declStart"]["line"] <= row["startLine"] <= d["declEnd"]["line"]]
        start, end = decl["declStart"]["offset"], decl["declEnd"]["offset"]
        spans[name] = mod, start, end
        if name in targets:
            cut = decl["valStart"]["offset"]
            ref, = [r for r in facts if r.get("const") == name and
                    start <= r["start"]["offset"] < cut]
            heads[name] = sources[mod][ref["end"]["offset"]:cut].decode(), sources[mod][cut:end].decode()


def dependencies(name):
    """Stop at the other four theorem boundaries, retaining compiler intermediates."""
    seen, todo = set(), [name]
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        if n == name or n not in targets:
            todo.extend(nodes[n]["typeDeps"] + nodes[n]["valueDeps"])
    return seen - {name}


def module_text(mod, keep):
    # Preserve sections, notation and variables, removing unwanted declarations.
    raw = sources[mod]
    for name, (m, start, end) in sorted(spans.items(), key=lambda pair: -pair[1][1]):
        if m == mod and name not in keep:
            raw = raw[:start] + raw[end:]
    body = raw.decode().split("\n\n", 1)[1]
    return "\n\n".join(part.strip() for part in body.split("\n\n") if part.strip()) + "\n"


def emit(filename, text, stub=False):
    path = Path(filename).with_suffix(".lean")
    (out / path).write_text(text)
    flags = [] if stub else ["-DwarningAsError=true"]
    lean(*flags, "-o", path.with_suffix(".olean"), path)


definitions = set()
for mod in ("Rules", "Repair", "Nine"):
    keep = {n for n, (m, _, _) in spans.items() if m == mod and nodes[n]["kind"] == "def"}
    bundle = "Def_SolitaireGain_" + mod
    source = sources[mod].decode() if mod == "Rules" else (
        "import Definitions.Def_SolitaireGain_Rules\n\n" + module_text(mod, keep))
    emit("Definitions/" + bundle, source)
    definitions.update(keep)

# The section variables of each headline theorem, in their source order.
contexts = [
    "variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : Finset V}",
    "variable {n : ℕ} {G : SimpleGraph (Fin n)} {Z P : Finset (Fin n)}",
    "variable {n : ℕ} {G H : SimpleGraph (Fin n)} {Z : Finset (Fin n)}",
    "", "",
]
for name, context in zip(targets, contexts, strict=True):
    deps = dependencies(name)
    children = [t for t in targets if t in deps]
    inline = deps.intersection(spans) - definitions - set(children)
    slug = name.replace(".", "_")
    namespace = "open EdgeLoss"
    if name == "EdgeLoss.TargetRepair.repair":
        namespace += " EdgeLoss.TargetRepair"
    common = namespace + " SimpleGraph Finset Relation\nopen scoped Classical\n" + context + "\n"
    imports = "import Definitions.Def_SolitaireGain_Rules\n"
    if name == "EdgeLoss.TargetRepair.repair":
        imports += "import Definitions.Def_SolitaireGain_Repair\n"
    head, proof = heads[name]
    statement = f"theorem {name}{head}:= by sorry\n"
    # Only the Prove2Me problem templates have an empty proof.
    emit("Theorems/Thm_" + slug, imports + common + statement, stub=True)
    imports += "".join("import Theorems.Thm_" + t.replace(".", "_") + "\n" for t in children)
    if name == "EdgeLoss.TargetRepair.adding":
        common += "open EdgeLoss.TargetRepair\n"
    if name == "EdgeLoss.Nine.sharp":
        imports += "import Definitions.Def_SolitaireGain_Nine\nimport Mathlib.Tactic.FinCases\n"
        common += "open EdgeLoss.Nine\n"
    helpers = [module_text(m, inline) for m in modules if any(spans[n][0] == m for n in inline)]
    sol = "\n".join([imports, *helpers, common, f"theorem solution{head}{proof}\n"])
    emit("Solutions/Sol_" + slug, sol)
    # Neither submission imports its counterpart. Compare types in a third module.
    (out / "Check.lean").write_text(f"""import Solutions.Sol_{slug}
import Theorems.Thm_{slug}
open Lean Meta in
run_meta do
  let expected ← getConstInfo `{name}
  let actual ← getConstInfo `solution
  unless ← isDefEq expected.type actual.type do
    throwError "different types"
""")
    lean("Check.lean")
    print(f"{name} OK, uses {children}", flush=True)
