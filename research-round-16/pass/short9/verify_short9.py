"""Generate, resume, and link Lean kernel shards for the nine-bit witnesses."""

import argparse
from collections import deque
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

from enumerate import COUNT, ROOT, read_records

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verify_cube import dependencies, dependency_stamp, digest, put
from large_certificate import tree
from large_checks import intervals
from make_certificate import certify_range, pack

DATA_ROWS = 2048
PACK_ROWS = 32
RECORD_BITS = 100
SHARD_ROWS = 512
INTERVAL_ROWS = 24
CHECK = f"short9Check wideData short9Entries {COUNT}"


def generate(work, records):
    data = []
    for start in range(0, COUNT, DATA_ROWS):
        name = f"Short9Data{start:06}"
        chunks = []
        window = records[start:start+DATA_ROWS]
        for i in range(0, len(window), PACK_ROWS):
            chunks.append(pack([(key << 27) | code for code, key in window[i:i+PACK_ROWS]], RECORD_BITS))
        put(work/f"{name}.lean", "namespace PassNim.Large\n"
            f"def {name.lower()} (j : Nat) : Nat :=\n{tree(list(map(hex, chunks)), 'j')}\n"
            "end PassNim.Large\n")
        data.append(name)

    address = [f"{name.lower()} (i / {PACK_ROWS} % {DATA_ROWS // PACK_ROWS})" for name in data]
    source = "import PassCertificate\n" + "".join(f"import {name}\n" for name in data)
    source += "namespace PassNim.Large\nopen PassNim\n"
    source += (f"def short9Entries (i : Nat) : Nat :=\n"
               f"  field {RECORD_BITS} ({tree(address, f'i / {DATA_ROWS}')}) (i % {PACK_ROWS})\n")
    put(work/"Short9Data.lean", source + "end PassNim.Large\n")
    put(work/"Short9Check.lean", (HERE/"Short9Check.lean").read_text())
    shards = []
    for start in range(0, COUNT, SHARD_ROWS):
        stop = min(start + SHARD_ROWS, COUNT)
        name = f"Short9Shard{start:06}"
        theorem = f"short9Chunk{start}"
        checks, proof = intervals(CHECK, start, stop, INTERVAL_ROWS, "cells")
        put(work/f"{name}.lean", "import Short9Check\nimport Short9Data\nimport WideData\n"
            "namespace PassNim.Large\nopen PassNim\n"
            "set_option maxHeartbeats 0\nset_option maxRecDepth 500000\n"
            f"{checks}theorem {theorem} : Checked ({CHECK}) {start} {stop} := {proof}\n"
            "end PassNim.Large\n")
        shards.append({"module": name, "theorem": theorem, "start": start, "stop": stop})
    put(work/"short9-shards.json", json.dumps(shards, indent=2)+"\n")
    return data, shards


class Build:
    def __init__(self, work, base, wide):
        self.work = work
        self.env = os.environ.copy()
        paths = [str(work), str(base), str(wide)]
        paths.extend(str(Path(path).resolve()) for path in self.env.get("LEAN_PATH", "").split(os.pathsep) if path)
        self.env["LEAN_PATH"] = os.pathsep.join(dict.fromkeys(paths))
        stamp = hashlib.sha256(subprocess.check_output(["lean", "--version"], env=self.env))
        sources = (Path(__file__), HERE/"enumerate.py", HERE/"Short9Check.lean")
        base_inputs = dependencies(base, ("PassCertificate", "LargeChecks"),
            ("PassGame", "PassCertificate", "PassWords", "LargeWords", "LargeRanking", "LargeChecks"))
        wide_inputs = dependencies(wide, ("WideData",), ("WideData*", "WidePart*"))
        stamp.update(dependency_stamp([*sources, *base_inputs, *wide_inputs]).encode("ascii"))
        self.stamp = stamp.hexdigest()

    def fingerprint(self, name, inputs=""):
        source = self.work/f"{name}.lean"
        return f"{self.stamp} {digest(source)} {inputs}"

    def cached(self, name, inputs=""):
        target = self.work/f"{name}.olean"
        receipt = self.work/f"{name}.short9-receipt"
        return receipt.is_file() and target.is_file() and (
            receipt.read_text().strip() == f"{self.fingerprint(name, inputs)} {digest(target)}"
        )

    def compile(self, name, inputs=""):
        source = self.work/f"{name}.lean"
        target = self.work/f"{name}.olean"
        receipt = self.work/f"{name}.short9-receipt"
        key = self.fingerprint(name, inputs)
        if self.cached(name, inputs):
            return f"cached {name}"
        receipt.unlink(missing_ok=True)
        started = time.monotonic()
        process = subprocess.run(["lean", "-j1", "-M", "3200", "-o", target.name, source.name],
            cwd=self.work, env=self.env, text=True, capture_output=True)
        output = process.stdout + process.stderr
        if process.returncode or "declaration uses 'sorry'" in output or "sorryAx" in output:
            raise RuntimeError(f"{name}: exit {process.returncode}\n{output}")
        put(receipt, f"{key} {digest(target)}\n")
        return f"{name}: Lean exit 0 ({time.monotonic()-started:.1f}s)\n{output}".rstrip()

    def compile_all(self, names, jobs, stamp=""):
        with ThreadPoolExecutor(max_workers=jobs) as threads:
            names = iter(names)
            pending = deque(threads.submit(self.compile, name, stamp)
                            for name in (next(names, None) for _ in range(jobs)) if name is not None)
            while pending:
                print(pending.popleft().result(), flush=True)
                if (name := next(names, None)) is not None:
                    pending.append(threads.submit(self.compile, name, stamp))


def finish(parser, build, data, shards, wide, limit):
    chosen = [shard for shard in shards if shard["stop"] <= limit]
    if not chosen or chosen[-1]["stop"] != limit:
        parser.error("final prefix must end on a shard boundary")
    work = build.work
    inputs = [wide/"WideBox.olean", *[work/f"{shard['module']}.olean" for shard in chosen]]
    if any(not path.is_file() for path in inputs):
        parser.error("the table proof and every selected witness shard must be built first")
    if not all(build.cached(name) for name in ["Short9Check", *data]):
        parser.error("some input data receipts are missing or stale")
    data_stamp = dependency_stamp([work/f"{name}.olean" for name in data])
    if not build.cached("Short9Data", data_stamp):
        parser.error("the input checker data receipt is missing or stale")
    check_stamp = dependency_stamp([work/"Short9Check.olean", work/"Short9Data.olean"]) + data_stamp
    if not all(build.cached(shard["module"], check_stamp) for shard in chosen):
        parser.error("some witness receipts are missing or stale")
    put(work/"CubeSemantics.lean", (HERE.parent/"CubeSemantics.lean").read_text())
    print(build.compile("CubeSemantics"), flush=True)
    put(work/"Short9Bound.lean", (HERE/"Short9Bound.lean").read_text())
    print(build.compile("Short9Bound", dependency_stamp([work/"CubeSemantics.olean", work/"Short9Check.olean"])),
          flush=True)
    name = f"State{limit}"
    imports = "".join(f"import {shard['module']}\n" for shard in chosen)
    proof = certify_range([shard["theorem"] for shard in chosen])
    source = f"""import Short9Bound
import WideBox
{imports}namespace PassNim.Large
open PassNim
theorem short9Certified : Checked ({CHECK}) 0 {limit} :=
  {proof}
theorem bound{limit} (m : Machine) [Fintype m.State] (correct : Correct m) :
    {limit} ≤ Fintype.card m.State :=
  short9_bound wideComplete wideOrigin short9Certified (by decide) m correct
#print axioms bound{limit}
end PassNim.Large
"""
    put(work/f"{name}.lean", source)
    report = build.compile(name, dependency_stamp([work/"Short9Bound.olean", *inputs]))
    print(report, flush=True)
    if not report.startswith("cached ") and "[propext, Classical.choice, Quot.sound]" not in report:
        parser.error("unexpected final axioms")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("base", type=Path, help="directory containing LargeChecks and its imports")
    parser.add_argument("wide", type=Path, help="directory containing WideData and eventually WideBox")
    parser.add_argument("--jobs", type=int, default=3)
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
    work, base, wide = (path.resolve() for path in (args.work, args.base, args.wide))
    work.mkdir(parents=True, exist_ok=True)
    data, manifest = generate(work, read_records(args.records))
    build = Build(work, base, wide)
    if args.finish_prefix is not None:
        finish(parser, build, data, manifest, wide, args.finish_prefix)
        return
    build.compile_all(["Short9Check", *data], args.jobs)
    source_stamp = dependency_stamp([work/f"{name}.olean" for name in data])
    print(build.compile("Short9Data", source_stamp), flush=True)
    if not args.prepare:
        shards = [shard for shard in manifest if start < shard["stop"] and shard["start"] < stop]
        check_stamp = dependency_stamp([work/"Short9Check.olean", work/"Short9Data.olean"])
        check_stamp += source_stamp
        build.compile_all([shard["module"] for shard in shards], args.jobs, check_stamp)
        rows = sum(shard["stop"] - shard["start"] for shard in shards)
        print(f"verified {rows} records in {len(shards)} shards", flush=True)


if __name__ == "__main__":
    main()
