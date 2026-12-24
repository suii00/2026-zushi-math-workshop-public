"""Prepare, replay, and link the archived 3-column refinements."""

import argparse
import hashlib
import json
import os
from pathlib import Path

from archive_base import COUNT
from archive_three import COUNT3, GROUPS3
from verify_base10 import Base10Build, dependencies, dependency_stamp, put, certify_range, intervals, pack, tree

HERE = Path(__file__).resolve().parent
DATA_ROWS = 2048
PACK_ROWS = 16
RECORD_BITS = 558
OWNER_BITS = 21
SHARD_ROWS = 512
INTERVAL_ROWS = 12
CHECK = f"three10Check wideData short10Entries {COUNT} three10Witnesses {GROUPS3} {COUNT3}"


def read_rows(path):
    owners = []
    entries = []
    previous_group = previous_rank = -1
    with path.open(encoding="ascii") as rows:
        for line in rows:
            group, owner, code, key = line.split()
            group, owner, code, key = int(group), int(owner), int(code), int(key, 16)
            if not (0 <= code < 1 << 30 and 0 <= key < 1 << 512 and 0 <= owner < COUNT):
                raise ValueError(f"invalid row {len(entries)}")
            if group == previous_group + 1:
                if owners and owner <= owners[-1]:
                    raise ValueError("owners are not strictly increasing")
                owners.append(owner)
                previous_rank = -1
                previous_group = group
            elif group != previous_group or owners[-1] != owner:
                raise ValueError("group numbering or parent changed within a group")
            if key <= previous_rank:
                raise ValueError("3-column keys are not strictly increasing within a group")
            entries.append((key << 46) | (code << 16) | group)
            previous_rank = key
    if len(owners) != GROUPS3 or len(entries) != COUNT3:
        raise ValueError(f"wrong number of groups or rows: {len(owners)}, {len(entries)}")
    return owners, entries


def generate(work, owners, entries):
    data = []
    for start in range(0, COUNT3, DATA_ROWS):
        name = f"Three10Data{start:06}"
        window = entries[start:start+DATA_ROWS]
        chunks = [hex(pack(window[i:i+PACK_ROWS], RECORD_BITS)) for i in range(0, len(window), PACK_ROWS)]
        put(work/f"{name}.lean", "namespace PassNim.Large\n"
            f"def {name.lower()} (j : Nat) : Nat :=\n{tree(chunks, 'j')}\nend PassNim.Large\n")
        data.append(name)
    owner_packs = [hex(pack(owners[i:i+64], OWNER_BITS)) for i in range(0, len(owners), 64)]
    source = "import Three10Check\n" + "".join(f"import {name}\n" for name in data)
    address = [f"{name.lower()} (i / {PACK_ROWS} % {DATA_ROWS // PACK_ROWS})" for name in data]
    source += "namespace PassNim.Large\nopen PassNim\n"
    source += (f"def three10Owner (i : Nat) : Nat :=\n"
               f"  field {OWNER_BITS} ({tree(owner_packs, 'i / 64')}) (i % 64)\n"
               f"def three10Records (i : Nat) : Nat :=\n"
               f"  field {RECORD_BITS} ({tree(address, f'i / {DATA_ROWS}')}) (i % {PACK_ROWS})\n"
               "def three10Witnesses : Three10Family := ⟨three10Owner, three10Records⟩\n"
               "end PassNim.Large\n")
    put(work/"Three10Data.lean", source)
    put(work/"Three10Check.lean", (HERE/"Three10Check.lean").read_text())

    shards = []
    for start in range(0, COUNT3, SHARD_ROWS):
        stop = min(start+SHARD_ROWS, COUNT3)
        name = f"Three10Shard{start:06}"
        theorem = f"three10Chunk{start}"
        checks, proof = intervals(CHECK, start, stop, INTERVAL_ROWS, "cells")
        put(work/f"{name}.lean", "import Three10Data\nimport Short10Data\nimport WideData\n"
            "namespace PassNim.Large\nopen PassNim\n"
            "set_option maxHeartbeats 0\nset_option maxRecDepth 500000\n"
            "set_option exponentiation.threshold 8192\n"
            f"{checks}theorem {theorem} : Checked ({CHECK}) {start} {stop} := {proof}\n"
            "end PassNim.Large\n")
        shards.append({"module": name, "theorem": theorem, "start": start, "stop": stop})
    put(work/"three10-shards.json", json.dumps(shards, indent=2)+"\n")
    return data, shards


class Three10Build(Base10Build):
    def __init__(self, work, foundation, base, wide):
        super().__init__(work, foundation, wide)
        paths = self.env["LEAN_PATH"].split(os.pathsep)
        self.env["LEAN_PATH"] = os.pathsep.join([paths[0], str(base), *paths[1:]])
        hashes = dependency_stamp([Path(__file__), HERE/"Three10Check.lean"])
        self.stamp = hashlib.sha256((self.stamp+hashes).encode("ascii")).hexdigest()


def data_keys(work, base, data):
    imported = dependencies(base, ("Short10Data", "Short10Check"),
        ("Short9Check", "Short10Check", "Short10Data*"))
    base_stamp = dependency_stamp(imported)
    data_stamp = dependency_stamp([work/"Three10Check.olean", *[work/f"{name}.olean" for name in data]])
    return base_stamp, data_stamp


def finish(parser, build, data, manifest, base, wide, limit):
    work = build.work
    keep = [s for s in manifest if s["stop"] <= limit]
    if not keep or keep[-1]["stop"] != limit:
        parser.error("final prefix must end on a shard boundary")
    if not (base/f"State{COUNT}.olean").is_file() or not (wide/"WideBox.olean").is_file():
        parser.error("the completed 4096 game-table proof and ten-bit base proof are required")
    base_stamp, data_stamp = data_keys(work, base, data)
    if not all(build.cached(name) for name in data) or not build.cached("Three10Check", base_stamp):
        parser.error("3-column checker or data receipts missing or stale")
    if not build.cached("Three10Data", data_stamp+base_stamp):
        parser.error("assembled 3-column data receipt missing or stale")
    table_stamp = dependency_stamp(dependencies(wide, ("WideData",), ("WideData*", "WidePart*")))
    if not all(build.cached(s["module"], table_stamp+data_stamp+base_stamp) for s in keep):
        parser.error("some 3-column witness receipts are missing or stale")
    put(work/"Three10Bound.lean", (HERE/"Three10Bound.lean").read_text())
    print(build.compile("Three10Bound", dependency_stamp([base/"Short10Bound.olean", work/"Three10Check.olean"])),
          flush=True)
    result = COUNT+limit-GROUPS3
    name = f"State{result}"
    imports = "".join(f"import {s['module']}\n" for s in keep)
    proof = certify_range([s["theorem"] for s in keep])
    put(work/f"{name}.lean", f"""import Three10Bound
import State{COUNT}
import WideBox
{imports}set_option maxHeartbeats 0
set_option maxRecDepth 500000
namespace PassNim.Large
open PassNim
theorem three10Certified : Checked ({CHECK}) 0 {limit} :=
  {proof}
theorem bound{result} (m : Machine) [Fintype m.State] (correct : Correct m) :
    {result} ≤ Fintype.card m.State := by
  have h := three10_bound wideComplete wideOrigin short10Certified three10Certified (by decide) m correct
  omega
#print axioms bound{result}
end PassNim.Large
""")
    linked = [work/"Three10Bound.olean", base/f"State{COUNT}.olean", wide/"WideBox.olean",
              *[work/f"{s['module']}.olean" for s in keep]]
    report = build.compile(name, dependency_stamp(linked))
    print(report, flush=True)
    if not report.startswith("cached ") and "[propext, Classical.choice, Quot.sound]" not in report:
        parser.error("unexpected final axioms")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("foundation", type=Path, help="directory containing LargeChecks and its imports")
    parser.add_argument("base", type=Path, help="the ten-bit base certificate directory")
    parser.add_argument("--wide", type=Path, help="4096-square build directory")
    parser.add_argument("--jobs", type=int, default=4)
    stage = parser.add_mutually_exclusive_group()
    stage.add_argument("--rows", nargs=2, type=int, metavar=("START", "STOP"))
    stage.add_argument("--prepare", action="store_true")
    stage.add_argument("--finish-prefix", type=int)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    start, stop = args.rows or (0, COUNT3)
    if not 0 <= start < stop <= COUNT3:
        parser.error(f"expected 0 <= START < STOP <= {COUNT3}")
    if args.wide is None and not args.prepare:
        parser.error("--wide is required to check witnesses or link the theorem")
    work, foundation, base = (path.resolve() for path in (args.work, args.foundation, args.base))
    wide = args.wide.resolve() if args.wide is not None else None
    work.mkdir(parents=True, exist_ok=True)
    data, manifest = generate(work, *read_rows(args.records))
    build = Three10Build(work, foundation, base, wide)
    if args.finish_prefix is not None:
        finish(parser, build, data, manifest, base, wide, args.finish_prefix)
        return
    imported = dependencies(base, ("Short10Data", "Short10Check"), ("Short9Check", "Short10Check", "Short10Data*"))
    base_stamp = dependency_stamp(imported)
    build.compile_all(data, args.jobs)
    print(build.compile("Three10Check", base_stamp), flush=True)
    _, data_stamp = data_keys(work, base, data)
    print(build.compile("Three10Data", data_stamp+base_stamp), flush=True)
    if not args.prepare:
        chosen = [s for s in manifest if start < s["stop"] and s["start"] < stop]
        table_stamp = dependency_stamp(dependencies(wide, ("WideData",), ("WideData*", "WidePart*")))
        build.compile_all([s["module"] for s in chosen], args.jobs, table_stamp+data_stamp+base_stamp)
        checked = sum(s["stop"]-s["start"] for s in chosen)
        print(f"verified {checked} records in {len(chosen)} shards", flush=True)


if __name__ == "__main__":
    main()
