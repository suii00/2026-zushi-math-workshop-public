"""Prepare, replay, and link the ten-bit first-layer kernel certificates."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

from archive_base import COUNT, read_records

HERE = Path(__file__).resolve().parent
SHORT9 = HERE.parent / "short9"
sys.path.insert(0, str(SHORT9))
from verify_short9 import Build, dependencies, dependency_stamp, put, certify_range, intervals, pack, tree

DATA_ROWS = 2048
PACK_ROWS = 32
RECORD_BITS = 103
SHARD_ROWS = 1024
INTERVAL_ROWS = 24
CHECK = f"short10Check wideData short10Entries {COUNT}"


def generate(work, records):
    data = []
    for start in range(0, COUNT, DATA_ROWS):
        name = f"Short10Data{start:07}"
        window = records[start:start+DATA_ROWS]
        chunks = [hex(pack(window[i:i+PACK_ROWS], RECORD_BITS)) for i in range(0, len(window), PACK_ROWS)]
        put(work/f"{name}.lean", "namespace PassNim.Large\n"
            f"def {name.lower()} (j : Nat) : Nat :=\n{tree(chunks, 'j')}\nend PassNim.Large\n")
        data.append(name)
    source = "import PassCertificate\n" + "".join(f"import {name}\n" for name in data)
    address = [f"{name.lower()} (i / {PACK_ROWS} % {DATA_ROWS // PACK_ROWS})" for name in data]
    source += "namespace PassNim.Large\nopen PassNim\n"
    source += (f"def short10Entries (i : Nat) : Nat :=\n"
               f"  field {RECORD_BITS} ({tree(address, f'i / {DATA_ROWS}')}) (i % {PACK_ROWS})\n")
    put(work/"Short10Data.lean", source + "end PassNim.Large\n")
    for directory, name in ((SHORT9, "Short9Check"), (HERE, "Short10Check")):
        put(work/f"{name}.lean", (directory/f"{name}.lean").read_text())

    shards = []
    for start in range(0, COUNT, SHARD_ROWS):
        stop = min(start+SHARD_ROWS, COUNT)
        name = f"Short10Shard{start:07}"
        theorem = f"short10Chunk{start}"
        checks, proof = intervals(CHECK, start, stop, INTERVAL_ROWS, "cells")
        put(work/f"{name}.lean", "import Short10Check\nimport Short10Data\nimport WideData\n"
            "namespace PassNim.Large\nopen PassNim\n"
            "set_option maxHeartbeats 0\nset_option maxRecDepth 500000\n"
            f"{checks}theorem {theorem} : Checked ({CHECK}) {start} {stop} := {proof}\n"
            "end PassNim.Large\n")
        shards.append({"module": name, "theorem": theorem, "start": start, "stop": stop})
    put(work/"short10-shards.json", json.dumps(shards, indent=2)+"\n")
    return data, shards


class Base10Build(Build):
    """Keep width-ten data receipts independent of the wide table build."""

    def __init__(self, work, base, wide):
        self.work = work
        self.env = os.environ.copy()
        paths = [str(work), str(base)] + ([str(wide)] if wide is not None else [])
        paths.extend(str(Path(path).resolve()) for path in self.env.get("LEAN_PATH", "").split(os.pathsep) if path)
        self.env["LEAN_PATH"] = os.pathsep.join(dict.fromkeys(paths))
        stamp = hashlib.sha256(subprocess.check_output(["lean", "--version"], env=self.env))
        base_inputs = dependencies(base, ("PassCertificate", "LargeChecks"),
            ("PassGame", "PassCertificate", "PassWords", "LargeWords", "LargeRanking", "LargeChecks"))
        stamp.update(dependency_stamp([
            Path(__file__), SHORT9/"verify_short9.py", SHORT9/"Short9Check.lean", *base_inputs,
        ]).encode("ascii"))
        self.stamp = stamp.hexdigest()


def fingerprints(work, wide, data_stamp):
    table = dependencies(wide, ("WideData",), ("WideData*", "WidePart*"))
    imports = [work/"Short9Check.olean", work/"Short10Check.olean", work/"Short10Data.olean"]
    return dependency_stamp([*imports, *table]) + data_stamp


def finish(parser, build, data, manifest, wide, limit):
    work = build.work
    keep = [shard for shard in manifest if shard["stop"] <= limit]
    if not keep or keep[-1]["stop"] != limit:
        parser.error("final prefix must end on a shard boundary")
    if not (wide/"WideBox.olean").is_file():
        parser.error("the 4096 game-table proof must be built first")
    if not all(build.cached(name) for name in ["Short9Check", *data]):
        parser.error("some input data receipts are missing or stale")
    public = dependency_stamp([work/"Short9Check.olean"])
    data_stamp = dependency_stamp([work/f"{name}.olean" for name in data])
    if not build.cached("Short10Check", public) or not build.cached("Short10Data", data_stamp):
        parser.error("the checker or data receipt is missing or stale")
    checks = fingerprints(work, wide, data_stamp)
    if not all(build.cached(shard["module"], checks) for shard in keep):
        parser.error("some witness receipts are missing or stale")
    put(work/"CubeSemantics.lean", (HERE.parent/"CubeSemantics.lean").read_text())
    print(build.compile("CubeSemantics"), flush=True)
    put(work/"Short10Bound.lean", (HERE/"Short10Bound.lean").read_text())
    proof_inputs = dependency_stamp([work/"CubeSemantics.olean", work/"Short10Check.olean"])
    print(build.compile("Short10Bound", proof_inputs), flush=True)

    name = f"State{limit}"
    imports = "".join(f"import {shard['module']}\n" for shard in keep)
    proof = certify_range([shard["theorem"] for shard in keep])
    put(work/f"{name}.lean", f"""import Short10Bound
import WideBox
{imports}set_option maxHeartbeats 0
set_option maxRecDepth 500000
namespace PassNim.Large
open PassNim
theorem short10Certified : Checked ({CHECK}) 0 {limit} :=
  {proof}
theorem bound{limit} (m : Machine) [Fintype m.State] (correct : Correct m) :
    {limit} ≤ Fintype.card m.State :=
  short10_bound wideComplete wideOrigin short10Certified (by decide) m correct
#print axioms bound{limit}
end PassNim.Large
""")
    linked = [work/"Short10Bound.olean", wide/"WideBox.olean", *[work/f"{s['module']}.olean" for s in keep]]
    report = build.compile(name, dependency_stamp(linked))
    print(report, flush=True)
    if not report.startswith("cached ") and "[propext, Classical.choice, Quot.sound]" not in report:
        parser.error("unexpected final axioms")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("base", type=Path, help="directory containing LargeChecks and its imports")
    parser.add_argument("--wide", type=Path, help="4096-square build directory")
    parser.add_argument("--jobs", type=int, default=4)
    stage = parser.add_mutually_exclusive_group()
    stage.add_argument("--rows", nargs=2, type=int, metavar=("START", "STOP"))
    stage.add_argument("--prepare", action="store_true")
    stage.add_argument("--finish-prefix", type=int)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    start, stop = args.rows or (0, COUNT)
    if not 0 <= start < stop <= COUNT:
        parser.error(f"expected 0 <= START < STOP <= {COUNT}")
    if args.wide is None and not args.prepare:
        parser.error("--wide is required to check witnesses or link the theorem")
    work, base = args.work.resolve(), args.base.resolve()
    wide = args.wide.resolve() if args.wide is not None else None
    work.mkdir(parents=True, exist_ok=True)
    data, manifest = generate(work, read_records(args.records))
    build = Base10Build(work, base, wide)
    if args.finish_prefix is not None:
        finish(parser, build, data, manifest, wide, args.finish_prefix)
        return
    build.compile_all(["Short9Check", *data], args.jobs)
    print(build.compile("Short10Check", dependency_stamp([work/"Short9Check.olean"])), flush=True)
    data_stamp = dependency_stamp([work/f"{name}.olean" for name in data])
    print(build.compile("Short10Data", data_stamp), flush=True)
    if not args.prepare:
        chosen = [shard for shard in manifest if start < shard["stop"] and shard["start"] < stop]
        build.compile_all([shard["module"] for shard in chosen], args.jobs, fingerprints(work, wide, data_stamp))
        records = sum(shard["stop"]-shard["start"] for shard in chosen)
        print(f"verified {records} records in {len(chosen)} shards", flush=True)


if __name__ == "__main__":
    main()
