"""Replay the wider short-response witnesses and link the archived families in Lean."""

import argparse
from bisect import bisect_left
import hashlib
import json
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"short10"))
from archive_base import COUNT as BASE_COUNT, read_records
from verify_base10 import Base10Build, certify_range, dependencies, dependency_stamp, intervals, pack, put, tree
from verify_projected10 import prepare_packed

COUNT = 383066
BASE_BOUND = 1833381
DATA_ROWS = 2048
PACK_ROWS = 32
SHARD_ROWS = 512
RECORD_BITS = 127
FULL_CHECK = f"wideArmCheck wideData short10Entries {BASE_COUNT} armEntries {COUNT}"
PROJECTED_CHECK = FULL_CHECK.replace("wideData", "projectedData", 1)
FASTER_CHECK = PROJECTED_CHECK.replace("wideArmCheck projectedData", "fasterWideArmCheck", 1)


class ArmBuild(Base10Build):
    def __init__(self, args):
        super().__init__(args.work, args.foundation, args.wide)
        inherited = self.env["LEAN_PATH"].split(os.pathsep)
        extras = (args.projection, args.base, args.three, args.four)
        self.env["LEAN_PATH"] = os.pathsep.join(dict.fromkeys([inherited[0], *map(str, extras), *inherited[1:]]))
        inputs = dependencies(args.base, ("Short10Data", "Short10Check", "Short10Bound"),
                              ("Short10Data*", "Short10Check", "Short10Bound", "Short9Check"))
        inputs += dependencies(args.four, ("Four10Profile", "LosingSymmetry"), ("Four10Profile", "LosingSymmetry"))
        scripts = [Path(__file__), HERE/"WideArmProfile.lean", HERE/"WideArmCheck.lean", HERE/"ChunkedWideArm.lean"]
        self.stamp = hashlib.sha256((self.stamp+dependency_stamp([*inputs, *scripts])).encode("ascii")).hexdigest()


def records(base_input, arms_input):
    base = [record >> 30 for record in read_records(base_input)]
    result = []
    prev = -1
    with arms_input.open(encoding="ascii") as source:
        for line in source:
            a, b, c, key = line.split()
            h = [int(a), int(b), int(c)]
            rank = int(key, 16)
            if (not all(0 <= coord < 2048 for coord in h) or sum(coord >= 1024 for coord in h) != 1
                    or not prev < rank < 2**73):
                raise ValueError(f"invalid or unordered wide arm record {len(result)}")
            cut = bisect_left(base, rank)
            if cut < len(base) and rank == base[cut]:
                raise ValueError(f"record {len(result)} has an old key")
            code = (h[0] << 22) | (h[1] << 11) | h[2]
            result.append((rank << 54) | (code << 21) | cut)
            prev = rank
    if len(result) != COUNT:
        raise ValueError(f"expected {COUNT} records, read {len(result)}")
    return result


def generate(work, rows):
    constants = []
    for start in range(0, COUNT, DATA_ROWS):
        name = f"WideArmData{start:06}"
        block = rows[start:start+DATA_ROWS]
        chunks = [hex(pack(block[i:i+PACK_ROWS], RECORD_BITS)) for i in range(0, len(block), PACK_ROWS)]
        put(work/f"{name}.lean", f"""namespace PassNim.Large
def {name.lower()} (j : Nat) : Nat :=
{tree(chunks, 'j')}
end PassNim.Large
""")
        constants.append(name)
    address = [f"{name.lower()} (i / {PACK_ROWS} % {DATA_ROWS//PACK_ROWS})" for name in constants]
    imports = "".join(f"import {name}\n" for name in constants)
    put(work/"WideArmData.lean", f"""import PassCertificate
{imports}namespace PassNim.Large
open PassNim
def armEntries (i : Nat) : Nat :=
  field {RECORD_BITS} ({tree(address, f'i / {DATA_ROWS}')}) (i % {PACK_ROWS})
end PassNim.Large
""")
    shards = []
    for start in range(0, COUNT, SHARD_ROWS):
        stop = min(start+SHARD_ROWS, COUNT)
        name = f"WideArmShard{start:06}"
        proof_name = f"wideArmChunk{start}"
        leaf, proof = intervals(FASTER_CHECK, start, stop, 12, "cells")
        put(work/f"{name}.lean", f"""import ProjectedWide
import ChunkedWideArm
import WideArmData
import Short10Data

namespace PassNim.Large
open PassNim
set_option maxHeartbeats 0
set_option maxRecDepth 500000

{leaf}theorem {proof_name} : Checked ({PROJECTED_CHECK}) {start} {stop} := by
  rw [← fasterWideArmCheck_eq]
  exact {proof}
end PassNim.Large
""")
        shards.append({"module": name, "theorem": proof_name, "start": start, "stop": stop})
    put(work/"wide-arm-shards.json", json.dumps(shards, indent=2)+"\n")
    return constants


def finalize(parser, args, build, shards, stamp):
    chosen = [s for s in shards if s["stop"] <= args.finish_prefix]
    if not chosen or chosen[-1]["stop"] != args.finish_prefix:
        parser.error("prefix must end on a shard boundary")
    prior = args.four/f"WideWitness{BASE_BOUND}.olean"
    bridge = args.projection/"ProjectionBridge.olean"
    if not prior.is_file() or not bridge.is_file():
        parser.error("complete earlier witness chain and actual 4096 projection bridge are required")
    if not all(build.cached(s["module"], stamp) for s in chosen):
        parser.error("some selected witness receipts are missing or stale")
    work = args.work
    put(work/"WideArmBound.lean", (HERE/"WideArmBound.lean").read_text())
    proof_inputs = [work/"WideArmCheck.olean", args.four/"Four10Bound.olean"]
    print(build.compile("WideArmBound", dependency_stamp(proof_inputs)), flush=True)
    imports = "".join(f"import {s['module']}\n" for s in chosen)
    linked = certify_range([s["theorem"] for s in chosen])
    bound = BASE_BOUND+args.finish_prefix
    name = f"WideWitness{bound}"
    full = FULL_CHECK
    put(work/f"{name}.lean", f"""import WideArmBound
import WideWitness{BASE_BOUND}
import ProjectionBridge
{imports}namespace PassNim.Large
open PassNim
set_option maxHeartbeats 0
set_option maxRecDepth 500000

private theorem sameValues {{t u : Certificate}} (eq : t.value = u.value) :
    {full.replace('wideData', 't', 1)} = {full.replace('wideData', 'u', 1)} := by
  cases t with | mk value used =>
    cases u with | mk other otherUsed =>
      change value = other at eq
      subst other
      rfl

theorem armCertified : Checked ({full}) 0 {args.finish_prefix} := by
  rw [← sameValues (t := projectedData) (u := wideData) projectedValue_eq]
  exact {linked}

theorem bound{bound}FromWide (valid : Valid wideData 4096)
    (m : Machine) [Fintype m.State] (correct : Correct m) :
    {bound} ≤ Fintype.card m.State := by
  have h := wide_arm_bound valid wideOrigin correct short10Certified three10Certified
    split10Certified four10Certified (by decide) armCertified (by decide)
  omega

#print axioms bound{bound}FromWide
end PassNim.Large
""")
    validated = [work/"WideArmBound.olean", prior, bridge, *[work/f"{s['module']}.olean" for s in chosen]]
    verify_bound(parser, build, name, validated)
    if args.witness_only:
        return
    if not (args.wide/"WideBox.olean").is_file():
        parser.error("table valid proof pending; the conditional witness proof was checked")
    final = f"State{bound}"
    put(work/f"{final}.lean", f"""import {name}
import WideBox

namespace PassNim.Large
open PassNim

theorem bound{bound} (m : Machine) [Fintype m.State] (correct : Correct m) :
    {bound} ≤ Fintype.card m.State :=
  bound{bound}FromWide wideComplete m correct

#print axioms bound{bound}
end PassNim.Large
""")
    verify_bound(parser, build, final, [work/f"{name}.olean", args.wide/"WideBox.olean"])


def verify_bound(parser, build, name, inputs):
    result = build.compile(name, dependency_stamp(inputs))
    print(result, flush=True)
    if not result.startswith("cached ") and "[propext, Classical.choice, Quot.sound]" not in result:
        parser.error("unexpected axioms in final theorem")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("base_records", "arm_records", "work", "foundation", "projection", "wide"):
        parser.add_argument(field, type=Path)
    for field in ("base", "three", "four"):
        parser.add_argument(f"--{field}", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--witness-only", action="store_true")
    stage = parser.add_mutually_exclusive_group()
    stage.add_argument("--prepare", action="store_true")
    stage.add_argument("--rows", nargs=2, type=int, metavar=("START", "STOP"))
    stage.add_argument("--finish-prefix", type=int)
    args = parser.parse_args()
    if args.jobs < 1 or (args.witness_only and args.finish_prefix is None):
        parser.error("use positive jobs; --witness-only requires --finish-prefix")
    for field in ("work", "foundation", "projection", "wide", "base", "three", "four"):
        setattr(args, field, getattr(args, field).resolve())
    work = args.work
    work.mkdir(parents=True, exist_ok=True)
    names = generate(work, records(args.base_records, args.arm_records))
    build = ArmBuild(args)
    for module in ("WideArmProfile", "WideArmCheck", "ChunkedWideArm"):
        put(work/f"{module}.lean", (HERE/f"{module}.lean").read_text())
    print(build.compile("WideArmProfile"), flush=True)
    print(build.compile("WideArmCheck", dependency_stamp([work/"WideArmProfile.olean"])), flush=True)
    projected = dependencies(args.projection, ("ProjectedWide",), ("ProjectedPart*", "ProjectedWide"))
    packed_stamp = prepare_packed(build, args.projection, "base", dependency_stamp(projected))
    proof_stamp = packed_stamp+dependency_stamp([work/"WideArmCheck.olean"])
    print(build.compile("ChunkedWideArm", proof_stamp), flush=True)
    build.compile_all(names, args.jobs)
    data_stamp = dependency_stamp([work/f"{name}.olean" for name in names])
    print(build.compile("WideArmData", data_stamp), flush=True)
    if args.prepare:
        return
    stamp = proof_stamp+dependency_stamp([work/"ChunkedWideArm.olean", work/"WideArmData.olean"])+data_stamp
    shards = json.loads((work/"wide-arm-shards.json").read_text())
    if args.finish_prefix is not None:
        finalize(parser, args, build, shards, stamp)
        return
    start, stop = args.rows or (0, COUNT)
    if not 0 <= start < stop <= COUNT:
        parser.error(f"expected 0 <= START < STOP <= {COUNT}")
    selected = [s for s in shards if start < s["stop"] and s["start"] < stop]
    build.compile_all([s["module"] for s in selected], args.jobs, stamp)
    print(f"verified {sum(s['stop']-s['start'] for s in selected)} wide arm rows in {len(selected)} shards", flush=True)


if __name__ == "__main__":
    main()
