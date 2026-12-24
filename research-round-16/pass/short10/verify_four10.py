"""Prepare and replay the four-column archive and its split-owner checks."""

import argparse
import hashlib
import json
import os
from pathlib import Path

from archive_base import COUNT
from archive_three import COUNT3, GROUPS3
from archive_four import COUNT4, GROUPS4
from verify_base10 import Base10Build, dependencies, dependency_stamp, put, certify_range, intervals, pack, tree

HERE = Path(__file__).resolve().parent
THREE_BOUND = COUNT + COUNT3 - GROUPS3
DATA_ROWS = 1024
PACK_ROWS = 4
OWNER_BITS = 21
RECORD_BITS = 4140
SHARD_ROWS = 128
USED_SHARD_ROWS = 1024
USED_CHECK = "splitOwnerCheck three10Witnesses split10Used"
CHECK = (f"four10Check wideData short10Entries {COUNT} three10Witnesses {COUNT3} "
         f"split10Used four10Witnesses {GROUPS4} {COUNT4}")


def split_owners(path):
    owners = []
    group = -1
    with path.open(encoding="ascii") as rows:
        for row in rows:
            first, second, _ = row.split(maxsplit=2)
            index, owner = int(first), int(second)
            if index == group+1:
                if not 0 <= owner < COUNT or (owners and owners[-1] >= owner):
                    raise ValueError("unordered 3-column owners")
                owners.append(owner)
                group = index
            elif index != group:
                raise ValueError("missing 3-column group")
    if len(owners) != GROUPS3:
        raise ValueError("incorrect number of 3-column groups")
    return owners


def read_rows(path):
    parents, entries = [], []
    previous_rank = previous_group = -1
    with path.open(encoding="ascii") as rows:
        for line in rows:
            group, parent, code, mask = line.split()
            group, parent, code, mask = int(group), int(parent), int(code), int(mask, 16)
            if not (0 <= code < 1 << 30 and 0 <= mask < 1 << 4096 and 0 <= parent < COUNT+COUNT3):
                raise ValueError(f"invalid row {len(entries)}")
            if group == previous_group+1:
                if parents and parents[-1] >= parent:
                    raise ValueError("unordered 4-column parents")
                parents.append(parent)
                previous_group = group
                previous_rank = -1
            elif group != previous_group or parents[-1] != parent:
                raise ValueError("inconsistent 4-column parent data")
            if mask <= previous_rank:
                raise ValueError("4-column masks are not strictly increasing within their group")
            entries.append((mask << 44) | (code << 14) | group)
            previous_rank = mask
    if len(parents) != GROUPS4 or len(entries) != COUNT4:
        raise ValueError(f"wrong number of parents or rows: {len(parents)}, {len(entries)}")
    return parents, entries


def generate_shards(work, check, prefix, imports, count, step, block):
    shards = []
    for start in range(0, count, step):
        stop = min(start+step, count)
        name = f"{prefix}{start:06}"
        theorem = f"{prefix[0].lower()}{prefix[1:]}{start}"
        checks, proof = intervals(check, start, stop, block, "cells")
        put(work/f"{name}.lean", imports + "namespace PassNim.Large\nopen PassNim\n"
            "set_option maxHeartbeats 0\nset_option maxRecDepth 500000\n"
            "set_option exponentiation.threshold 8192\n"
            f"{checks}theorem {theorem} : Checked ({check}) {start} {stop} := {proof}\n"
            "end PassNim.Large\n")
        shards.append({"module": name, "theorem": theorem, "start": start, "stop": stop})
    return shards


def generate(work, owner_ids, parents, entries):
    data = []
    for start in range(0, COUNT4, DATA_ROWS):
        name = f"Four10Data{start:06}"
        window = entries[start:start+DATA_ROWS]
        chunks = [hex(pack(window[i:i+PACK_ROWS], RECORD_BITS)) for i in range(0, len(window), PACK_ROWS)]
        put(work/f"{name}.lean", "namespace PassNim.Large\n"
            f"def {name.lower()} (j : Nat) : Nat :=\n{tree(chunks, 'j')}\nend PassNim.Large\n")
        data.append(name)

    source = "import Four10Check\n" + "".join(f"import {name}\n" for name in data)
    address = [f"{name.lower()} (i / {PACK_ROWS} % {DATA_ROWS // PACK_ROWS})" for name in data]
    parent_packs = [hex(pack(parents[i:i+64], OWNER_BITS)) for i in range(0, len(parents), 64)]
    source += "namespace PassNim.Large\nopen PassNim\n"
    source += (f"def four10Parent (i : Nat) : Nat :=\n"
               f"  field {OWNER_BITS} ({tree(parent_packs, 'i / 64')}) (i % 64)\n"
               f"def four10Records (i : Nat) : Nat :=\n"
               f"  field {RECORD_BITS} ({tree(address, f'i / {DATA_ROWS}')}) (i % {PACK_ROWS})\n"
               "def four10Witnesses : Four10Family := ⟨four10Parent, four10Records⟩\n"
               "end PassNim.Large\n")
    put(work/"Four10Data.lean", source)
    masks = [0]*((COUNT+4095)//4096)
    for owner in owner_ids:
        masks[owner//4096] |= 1 << (owner%4096)
    put(work/"Split10Owners.lean", "import PassCertificate\nnamespace PassNim.Large\n"
        f"def split10Used (i : Nat) : Bool := ({tree(list(map(hex, masks)), 'i / 4096')}).testBit (i % 4096)\n"
        "end PassNim.Large\n")
    for file in ("LosingSymmetry", "Four10Profile", "Four10Check"):
        put(work/f"{file}.lean", (HERE/f"{file}.lean").read_text())
    used = generate_shards(work, USED_CHECK, "Owner10Shard",
        "import Four10Check\nimport Three10Data\nimport Split10Owners\n", GROUPS3, USED_SHARD_ROWS, 64)
    shards = generate_shards(work, CHECK, "Four10Shard",
        "import Four10Data\nimport Short10Data\nimport Three10Data\nimport Split10Owners\nimport WideData\n",
        COUNT4, SHARD_ROWS, 3)
    put(work/"four10-shards.json", json.dumps({"owners": used, "witnesses": shards}, indent=2)+"\n")
    return data, used, shards


class Four10Build(Base10Build):
    def __init__(self, work, foundation, base, three, wide):
        super().__init__(work, foundation, wide)
        paths = self.env["LEAN_PATH"].split(os.pathsep)
        self.env["LEAN_PATH"] = os.pathsep.join([paths[0], str(base), str(three), *paths[1:]])
        imported = dependencies(base, ("Short10Data", "Short10Check", "Short10Bound"),
            ("Short9Check", "Short10Check", "Short10Bound", "Short10Data*"))
        imported += dependencies(three, ("Three10Data", "Three10Check"), ("Three10Check", "Three10Data*"))
        hashes = dependency_stamp([Path(__file__), *imported])
        self.stamp = hashlib.sha256((self.stamp+hashes).encode("ascii")).hexdigest()


def prepare(build, data, used, jobs):
    build.compile_all(["LosingSymmetry", "Split10Owners", *data], jobs)
    print(build.compile("Four10Profile", dependency_stamp([build.work/"LosingSymmetry.olean"])), flush=True)
    print(build.compile("Four10Check", dependency_stamp([build.work/"Four10Profile.olean"])), flush=True)
    work = build.work
    stamp = dependency_stamp([work/"Four10Check.olean", work/"Four10Profile.olean",
                              work/"Split10Owners.olean", *[work/f"{name}.olean" for name in data]])
    print(build.compile("Four10Data", stamp), flush=True)
    build.compile_all([s["module"] for s in used], jobs, stamp)
    return stamp


def table_stamp(wide):
    return dependency_stamp(dependencies(wide, ("WideData",), ("WideData*", "WidePart*")))


def finish(parser, build, stamp, used, shards, base, three, wide, limit):
    work = build.work
    keep = [s for s in shards if s["stop"] <= limit]
    if not keep or keep[-1]["stop"] != limit:
        parser.error("final prefix must end on a shard boundary")
    required = [base/f"State{COUNT}.olean", three/f"State{THREE_BOUND}.olean", wide/"WideBox.olean"]
    if any(not file.is_file() for file in required):
        parser.error("the completed 4096 table, ten-bit base, and 3-column proofs are required")
    witness_stamp = stamp+table_stamp(wide)
    if not all(build.cached(s["module"], witness_stamp) for s in keep):
        parser.error("some 4-column witness receipts are missing or stale")
    put(work/"Four10Bound.lean", (HERE/"Four10Bound.lean").read_text())
    bound_stamp = dependency_stamp([work/"Four10Check.olean", three/"Three10Bound.olean"])
    print(build.compile("Four10Bound", bound_stamp), flush=True)
    result = THREE_BOUND+limit-GROUPS4
    name = f"State{result}"
    imports = "".join(f"import {s['module']}\n" for s in [*used, *keep])
    owner_proof = certify_range([s["theorem"] for s in used])
    proof = certify_range([s["theorem"] for s in keep])
    put(work/f"{name}.lean", f"""import Four10Bound
import State{THREE_BOUND}
import WideBox
{imports}set_option maxHeartbeats 0
set_option maxRecDepth 500000
namespace PassNim.Large
open PassNim
theorem split10Certified : Checked ({USED_CHECK}) 0 {GROUPS3} :=
  {owner_proof}
theorem four10Certified : Checked ({CHECK}) 0 {limit} :=
  {proof}
theorem bound{result} (m : Machine) [Fintype m.State] (correct : Correct m) :
    {result} ≤ Fintype.card m.State := by
  have h := four10_bound wideComplete wideOrigin correct short10Certified three10Certified
    split10Certified four10Certified (by decide)
  omega
#print axioms bound{result}
end PassNim.Large
""")
    linked = [work/"Four10Bound.olean", *required, *[work/f"{s['module']}.olean" for s in [*used, *keep]]]
    report = build.compile(name, dependency_stamp(linked))
    print(report, flush=True)
    if not report.startswith("cached ") and "[propext, Classical.choice, Quot.sound]" not in report:
        parser.error("unexpected final axioms")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", type=Path)
    parser.add_argument("three_records", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("foundation", type=Path)
    parser.add_argument("base", type=Path, help="ten-bit base certificate build")
    parser.add_argument("three", type=Path, help="3-column certificate build")
    parser.add_argument("--wide", type=Path, help="4096-square table build")
    parser.add_argument("--jobs", type=int, default=4)
    stage = parser.add_mutually_exclusive_group()
    stage.add_argument("--rows", nargs=2, type=int, metavar=("START", "STOP"))
    stage.add_argument("--prepare", action="store_true")
    stage.add_argument("--finish-prefix", type=int)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    start, stop = args.rows or (0, COUNT4)
    if not 0 <= start < stop <= COUNT4:
        parser.error(f"expected 0 <= START < STOP <= {COUNT4}")
    if args.wide is None and not args.prepare:
        parser.error("--wide is required to check witnesses or link the theorem")
    work, foundation, base, three = (p.resolve() for p in (args.work, args.foundation, args.base, args.three))
    wide = args.wide.resolve() if args.wide is not None else None
    work.mkdir(parents=True, exist_ok=True)
    data, used, shards = generate(work, split_owners(args.three_records), *read_rows(args.records))
    build = Four10Build(work, foundation, base, three, wide)
    stamp = prepare(build, data, used, args.jobs)
    if args.finish_prefix is not None:
        finish(parser, build, stamp, used, shards, base, three, wide, args.finish_prefix)
    elif not args.prepare:
        chosen = [s for s in shards if start < s["stop"] and s["start"] < stop]
        build.compile_all([s["module"] for s in chosen], args.jobs, stamp+table_stamp(wide))
        checked = sum(s["stop"]-s["start"] for s in chosen)
        print(f"verified {checked} records in {len(chosen)} shards", flush=True)


if __name__ == "__main__":
    main()
