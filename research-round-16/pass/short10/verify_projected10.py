"""Replay prepared 4096 witnesses using only completion values."""

import argparse
import json
import os
from pathlib import Path
import re

from archive_base import COUNT
from archive_four import COUNT4, GROUPS4
from archive_three import COUNT3, GROUPS3
from verify_base10 import Base10Build, CHECK as BASE_CHECK, dependencies, dependency_stamp, put, certify_range, intervals
from verify_three10 import Three10Build, CHECK as THREE_CHECK
from verify_four10 import Four10Build, CHECK as FOUR_CHECK, USED_CHECK

HERE = Path(__file__).resolve().parent
THREE_BOUND = COUNT + COUNT3 - GROUPS3
LAYERS = {
    "base": ("short10-shards.json", BASE_CHECK, COUNT, 24, "Short10Data"),
    "three": ("three10-shards.json", THREE_CHECK, COUNT3, 12, "Short10Data Three10Data"),
    "four": ("four10-shards.json", FOUR_CHECK, COUNT4, 3, "Four10Data Short10Data Three10Data Split10Owners"),
}
PACKED = {"base": ("ChunkedProfile", "Short"), "three": ("ChunkedThree", "Three"), "four": ("ChunkedFour", "Four")}


def prepare_packed(build, projection, layer, inputs):
    source = (projection/"ProjectedWide.lean").read_text()
    row = re.search(r"^  if p then field 13 (.+) b else a \^\^\^ b$", source, flags=re.M)
    if row is None:
        raise ValueError("projected completion rows must use packed 13-bit fields")
    work = build.work
    put(work/"PackedTrue.lean", f"""import ProjectedWide
namespace PassNim
def packedTrue (a : Nat) : Nat := {row[1]}
theorem packedTrue_spec (a b : Nat) : field 13 (packedTrue a) b = projectedData.value true a b := rfl
end PassNim
""")
    print(build.compile("PackedTrue", inputs), flush=True)
    current = work/"PackedTrue.olean"
    modules = dict.fromkeys(("ChunkedProfile", PACKED[layer][0]))
    for name in modules:
        put(work/f"{name}.lean", (HERE/f"{name}.lean").read_text())
        print(build.compile(name, inputs+dependency_stamp([current])), flush=True)
        current = work/f"{name}.olean"
    return inputs+dependency_stamp([work/"PackedTrue.olean", work/"ChunkedProfile.olean", current])


def shard_sources(work, existing, check, block, imports, stamp, packed_after, packed_info, packed_stamp):
    shards = []
    for source in existing:
        start, stop = source["start"], source["stop"]
        packed = packed_after is not None and start >= packed_after
        prefix, eval_check, extra_import, shard_stamp = "P", check, "", stamp
        if packed:
            packed_module, family = packed_info
            prefix, shard_stamp = "Q", packed_stamp
            faster = f"faster{family}10Check"
            eval_check = re.sub(r"^\w+ projectedData", faster, check)
            extra_import = f"import {packed_module}\n"
        name, theorem = prefix+source["module"], prefix.lower()+source["theorem"]
        checks, proof = intervals(eval_check, start, stop, block, "cells")
        if packed:
            proof = f"by\n  rw [← {faster}_eq]\n  exact {proof}"
        put(work/f"{name}.lean", "import ProjectedWide\n" + imports + extra_import +
            "namespace PassNim.Large\nopen PassNim\n"
            "set_option maxHeartbeats 0\nset_option maxRecDepth 500000\nset_option exponentiation.threshold 8192\n"
            f"{checks}theorem {theorem} : Checked ({check}) {start} {stop} := {proof}\n"
            "end PassNim.Large\n")
        shards.append({"module": name, "theorem": theorem, "start": start, "stop": stop, "stamp": shard_stamp})
    return shards


def finalize(parser, build, args, full, projected, checked, used):
    work = build.work
    stop = args.finish_prefix
    chosen = [shard for shard in checked if shard["stop"] <= stop]
    if not chosen or chosen[-1]["stop"] != stop:
        parser.error("final prefix must end on a shard boundary")
    if not (args.projection/"ProjectionBridge.olean").is_file():
        parser.error("the kernel-checked projection equality is required")
    if not args.witness_only and not (args.wide/"WideBox.olean").is_file():
        parser.error("the full 4096 game proof is required; use --witness-only to verify the witnesses separately")
    if not all(build.cached(shard["module"], shard["stamp"]) for shard in chosen):
        parser.error("some projected witness receipts are missing or stale")
    generic_stamp = ""
    if args.layer == "base":
        result = stop
        generic = "Short10Bound"
        earlier = ""
        certified = "short10Certified"
        use = f"  exact short10_bound valid wideOrigin {certified} (by decide) m correct"
    elif args.layer == "three":
        result = COUNT+stop-GROUPS3
        generic = "Three10Bound"
        earlier = f"import WideWitness{COUNT}\n"
        certified = "three10Certified"
        use = (f"  have h := three10_bound valid wideOrigin short10Certified {certified} (by decide) m correct\n"
               "  omega")
        generic_stamp = dependency_stamp([args.base/"Short10Bound.olean", work/"Three10Check.olean"])
    else:
        result = THREE_BOUND+stop-GROUPS4
        generic = "Four10Bound"
        earlier = f"import WideWitness{THREE_BOUND}\n"
        certified = "four10Certified"
        use = (f"  have h := four10_bound valid wideOrigin correct short10Certified three10Certified\n"
               f"    split10Certified {certified} (by decide)\n  omega")
        generic_stamp = dependency_stamp([work/"Four10Check.olean", args.three/"Three10Bound.olean"])
    if args.layer == "base":
        put(work/"CubeSemantics.lean", (HERE.parent/"CubeSemantics.lean").read_text())
        print(build.compile("CubeSemantics"), flush=True)
        generic_stamp = dependency_stamp([work/"CubeSemantics.olean", work/"Short10Check.olean"])
    put(work/f"{generic}.lean", (HERE/f"{generic}.lean").read_text())
    print(build.compile(generic, generic_stamp), flush=True)
    imports = "".join(f"import {s['module']}\n" for s in [*chosen, *used])
    owner_proof = ""
    if used:
        owner_proof = (f"theorem split10Certified : Checked ({USED_CHECK}) 0 {GROUPS3} :=\n"
                       f"  {certify_range([s['theorem'] for s in used])}\n")
    proof = certify_range([s["theorem"] for s in chosen])
    witness = f"WideWitness{result}"
    projected_name = f"{certified}Projected"
    t, u = (full.replace("wideData", lookup, 1) for lookup in ("t", "u"))
    put(work/f"{witness}.lean", f"""import {generic}
import ProjectionBridge
{earlier}{imports}set_option maxHeartbeats 0
set_option maxRecDepth 500000
namespace PassNim.Large
open PassNim

private theorem sameValues {{t u : Certificate}} (eq : t.value = u.value) :
    {t} = {u} := by
  cases t with | mk value used =>
    cases u with | mk other otherUsed =>
      change value = other at eq
      subst other
      rfl

{owner_proof}theorem {projected_name} : Checked ({projected}) 0 {stop} :=
  {proof}
theorem {certified} : Checked ({full}) 0 {stop} := by
  rw [← sameValues (t := projectedData) (u := wideData) projectedValue_eq]
  exact {projected_name}
theorem bound{result}FromWide (valid : Valid wideData 4096)
    (m : Machine) [Fintype m.State] (correct : Correct m) :
    {result} ≤ Fintype.card m.State := by
{use}
#print axioms bound{result}FromWide
end PassNim.Large
""")
    linked = [work/f"{generic}.olean", args.projection/"ProjectionBridge.olean",
              *[work/f"{s['module']}.olean" for s in [*chosen, *used]]]
    if args.layer != "base":
        linked.append(args.base/f"WideWitness{COUNT}.olean")
    if args.layer == "four":
        linked.append(args.three/f"WideWitness{THREE_BOUND}.olean")
    compile_result(parser, build, witness, linked)
    if args.witness_only:
        return
    target = f"State{result}"
    put(work/f"{target}.lean", f"""import {witness}
import WideBox

namespace PassNim.Large
open PassNim
theorem bound{result} (m : Machine) [Fintype m.State] (correct : Correct m) :
    {result} ≤ Fintype.card m.State :=
  bound{result}FromWide wideComplete m correct
#print axioms bound{result}
end PassNim.Large
""")
    compile_result(parser, build, target, [work/f"{witness}.olean", args.wide/"WideBox.olean"])


def compile_result(parser, build, target, linked):
    report = build.compile(target, dependency_stamp(linked))
    print(report, flush=True)
    if not report.startswith("cached ") and "[propext, Classical.choice, Quot.sound]" not in report:
        parser.error("unexpected final axioms")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("layer", choices=LAYERS)
    parser.add_argument("work", type=Path, help="prepared build directory for the selected layer")
    parser.add_argument("foundation", type=Path)
    parser.add_argument("projection", type=Path)
    parser.add_argument("wide", type=Path)
    parser.add_argument("--base", type=Path, help="prepared short10 base directory for later layers")
    parser.add_argument("--three", type=Path, help="prepared three-column directory for the final layer")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--packed-after", type=int, metavar="ROW", help="use packed row lookups from this shard boundary")
    parser.add_argument("--witness-only", action="store_true", help="link the conditional bound while the game table runs")
    stage = parser.add_mutually_exclusive_group()
    stage.add_argument("--rows", nargs=2, type=int, metavar=("START", "STOP"))
    stage.add_argument("--finish-prefix", type=int)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    if args.witness_only and args.finish_prefix is None:
        parser.error("--witness-only requires --finish-prefix")
    for field in ("work", "foundation", "projection", "wide", "base", "three"):
        path = getattr(args, field)
        if path is not None:
            setattr(args, field, path.resolve())
    if (args.layer != "base" and args.base is None) or (args.layer == "four" and args.three is None):
        parser.error("later layers need the prepared base, and the final layer also needs the prepared three-column data")

    file, full, count, block, data = LAYERS[args.layer]
    manifest = json.loads((args.work/file).read_text())
    used, existing = (manifest["owners"], manifest["witnesses"]) if args.layer == "four" else ([], manifest)
    if args.packed_after is not None:
        if args.packed_after not in {s["start"] for s in existing}:
            parser.error("packed lookup must start at a shard boundary")
    projected = full.replace("wideData", "projectedData", 1)
    imports = "".join(f"import {name}\n" for name in data.split())
    if args.layer == "base":
        imports += "import Short10Check\n"
        build = Base10Build(args.work, args.foundation, args.wide)
        witness_inputs = dependencies(args.work, ("Short10Data", "Short10Check"), ("Short10Data*", "Short10Check"))
    elif args.layer == "three":
        build = Three10Build(args.work, args.foundation, args.base, args.wide)
        witness_inputs = dependencies(args.work, ("Three10Data", "Three10Check"), ("Three10Data*", "Three10Check"))
    else:
        build = Four10Build(args.work, args.foundation, args.base, args.three, args.wide)
        witness_inputs = dependencies(args.work, ("Four10Data", "Split10Owners"),
                                      ("Four10Data*", "Four10Check", "Four10Profile", "Split10Owners"))
    paths = build.env["LEAN_PATH"].split(os.pathsep)
    build.env["LEAN_PATH"] = os.pathsep.join([paths[0], str(args.projection), *paths[1:]])
    if args.base is not None:
        witness_inputs += dependencies(args.base, ("Short10Data",), ("Short10Data*", "Short10Check"))
    if args.three is not None:
        witness_inputs += dependencies(args.three, ("Three10Data",), ("Three10Data*", "Three10Check"))
    values = dependencies(args.projection, ("ProjectedWide",), ("ProjectedWide", "ProjectedPart*"))
    stamp = dependency_stamp([*values, *witness_inputs])
    packed_stamp = None if args.packed_after is None else prepare_packed(build, args.projection, args.layer, stamp)
    shards = shard_sources(args.work, existing, projected, block, imports, stamp, args.packed_after,
                           PACKED.get(args.layer), packed_stamp)
    if args.finish_prefix is not None:
        finalize(parser, build, args, full, projected, shards, used)
        return
    start, stop = args.rows or (0, count)
    if not 0 <= start < stop <= count:
        parser.error(f"expected 0 <= START < STOP <= {count}")
    chosen = [s for s in shards if start < s["stop"] and s["start"] < stop]
    for group_stamp in dict.fromkeys(s["stamp"] for s in chosen):
        build.compile_all([s["module"] for s in chosen if s["stamp"] == group_stamp], args.jobs, group_stamp)
    checked = sum(s["stop"]-s["start"] for s in chosen)
    print(f"verified {checked} {args.layer} rows in {len(chosen)} projected shards", flush=True)


if __name__ == "__main__":
    main()
