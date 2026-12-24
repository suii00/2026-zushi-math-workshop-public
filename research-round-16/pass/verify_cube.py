"""Generate and resume Lean kernel checks of the 149423-state certificate's witness rows."""

import argparse
from collections import deque
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
from itertools import groupby
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OLD = ROOT / "research-round-4/pass"
WITNESSES = ROOT / "research-round-10/pass/cube-witnesses.tsv.gz"
GROUPS = 1963
COUNT = 14270
ROWS_PER_DATA = 512
ROWS_PER_SHARD = 24
ROWS_PER_INTERVAL = 3
CHECK = f"cubeCheck wideData cubeOwner cubeGroup cubeCode cubeValue {GROUPS} {COUNT}"

sys.path.insert(0, str(OLD))
from large_certificate import tree
from large_checks import intervals


def read_rows(witnesses):
    with gzip.open(witnesses, "rt", encoding="ascii") as source:
        rows = []
        for line in source:
            owner, code, mask = line.split()
            rows.append((int(owner), int(code), int(mask, 16)))
    if len(rows) != COUNT:
        raise ValueError(f"expected {COUNT} rows, got {len(rows)}")
    for owner, code, mask in rows:
        if not 0 <= owner < 137116:
            raise ValueError(f"invalid original owner {owner}")
        if not 0 <= code < 1 << 24 or any(((code >> off) & 255) >= 128 for off in (0, 8, 16)):
            raise ValueError(f"prefix outside the 128 cube: {code}")
        if not 0 <= mask < 1 << 4096:
            raise ValueError(f"mask outside the 4096-bit reply space for prefix {code}")
    if any((a[0], a[2]) >= (b[0], b[2]) for a, b in zip(rows, rows[1:])):
        raise ValueError("witnesses must be sorted strictly by (owner, mask)")
    owners = []
    by_row = []
    spans = {}
    for owner, group in groupby(rows, key=lambda row: row[0]):
        size = sum(1 for _ in group)
        if size < 2:
            raise ValueError(f"owner {owner} is not refined")
        spans[owner] = (len(by_row), len(by_row) + size)
        by_row.extend([len(owners)] * size)
        owners.append(owner)
    if len(owners) != GROUPS:
        raise ValueError(f"expected {GROUPS} old owners, got {len(owners)}")
    return rows, owners, by_row, spans


def put(path, source):
    if not path.is_file() or path.read_text(encoding="utf-8") != source:
        path.write_text(source, encoding="utf-8")


def definition(name, values, start=0):
    return f"def {name} (i : Nat) : Nat :=\n{tree(list(map(hex, values)), 'i', start)}\n"


def data_sources(directory, rows, owners, by_row):
    modules = []
    for start in range(0, COUNT, ROWS_PER_DATA):
        stop = min(start + ROWS_PER_DATA, COUNT)
        tag = f"{start:05}"
        name = "CubeData" + tag
        modules.append(name)
        source = "namespace PassNim.Large\nset_option maxHeartbeats 0\n"
        source += definition("cubeGroup" + tag, by_row[start:stop], start)
        source += definition("cubeCode" + tag, [q for _, q, _ in rows[start:stop]], start)
        source += definition("cubeValue" + tag, [v for _, _, v in rows[start:stop]], start)
        put(directory / f"{name}.lean", source + "end PassNim.Large\n")

    source = "".join(f"import {name}\n" for name in modules) + "namespace PassNim.Large\n"
    source += definition("cubeOldIndex", owners)
    for name in ("cubeGroup", "cubeCode", "cubeValue"):
        leaves = [f"{name}{start:05} i" for start in range(0, COUNT, ROWS_PER_DATA)]
        source += f"def {name} (i : Nat) : Nat :=\n{tree(leaves, f'i / {ROWS_PER_DATA}')}\n"
    source += "def cubeOwner (i : Nat) : Nat := cubeOldIndex (cubeGroup i)\n"
    put(directory / "CubeData.lean", source + "end PassNim.Large\n")
    return modules


def shard_sources(directory):
    shards = []
    for start in range(0, COUNT, ROWS_PER_SHARD):
        stop = min(start + ROWS_PER_SHARD, COUNT)
        name = f"CubeShard{start:05}"
        theorem = f"cubeChunk{start}"
        checks, proof = intervals(CHECK, start, stop, ROWS_PER_INTERVAL, "rows")
        source = (
            "import CubeProfiles\nimport CubeData\nimport WideData\n"
            "namespace PassNim.Large\nopen PassNim\n"
            "set_option maxHeartbeats 0\nset_option maxRecDepth 500000\n"
            "set_option exponentiation.threshold 8192\n"
            f"{checks}theorem {theorem} : Checked ({CHECK}) {start} {stop} := {proof}\n"
            "end PassNim.Large\n"
        )
        put(directory / f"{name}.lean", source)
        shards.append({"module": name, "theorem": theorem, "start": start, "stop": stop})
    put(directory / "cube-shards.json", json.dumps(shards, indent=2) + "\n")
    return shards


def digest(path):
    checksum = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            checksum.update(block)
    return checksum.hexdigest()


def dependencies(directory, required, patterns):
    for name in required:
        path = directory / f"{name}.olean"
        if not path.is_file():
            raise ValueError(f"missing imported module: {path}")
    return sorted({path for pattern in patterns for path in directory.glob(pattern + ".olean*")
                   if path.is_file()})


class Build:
    def __init__(self, directory, base, wide, lean):
        self.directory = directory
        self.lean = lean
        self.env = os.environ.copy()
        inherited = [str(Path(p).resolve()) for p in self.env.get("LEAN_PATH", "").split(os.pathsep) if p]
        local_paths = [str(directory), str(base)]
        if wide is not None:
            local_paths.append(str(wide))
        self.env["LEAN_PATH"] = os.pathsep.join(dict.fromkeys(local_paths + inherited))
        stamp = hashlib.sha256()
        stamp.update(subprocess.check_output([lean, "--version"], env=self.env))
        for source in (Path(__file__), HERE / "CubeProfiles.lean",
                       OLD / "large_certificate.py", OLD / "large_checks.py", OLD / "make_certificate.py"):
            stamp.update(digest(source).encode("ascii"))
        base_inputs = dependencies(
            base, ("LargeChecks", "LargeFamily", "LargeData"),
            ("PassGame", "PassCertificate", "PassWords", "LargeWords", "LargeRanking",
             "LargeChecks", "LargeFamily", "LargeWitnessData*", "LargeData*"),
        )
        stamp.update(dependency_stamp(base_inputs).encode("ascii"))
        self.stamp = stamp.hexdigest()

    def compile(self, name, inputs=""):
        source = self.directory / f"{name}.lean"
        target = self.directory / f"{name}.olean"
        receipt = self.directory / f"{name}.cube-receipt"
        key = f"{self.stamp} {digest(source)} {inputs}"
        if receipt.is_file() and target.is_file() and receipt.read_text().strip() == f"{key} {digest(target)}":
            return f"cached {name}"
        receipt.unlink(missing_ok=True)
        command = [self.lean, "-j1", "-M", "3200", "-o", target.name, source.name]
        started = time.monotonic()
        proc = subprocess.run(command, cwd=self.directory, env=self.env, text=True, capture_output=True)
        output = proc.stdout + proc.stderr
        if proc.returncode or "declaration uses 'sorry'" in output:
            raise RuntimeError(f"{name}: exit {proc.returncode}\n{output}")
        put(receipt, f"{key} {digest(target)}\n")
        return f"{name}: kernel exit 0 ({time.monotonic() - started:.1f}s)\n{output}".rstrip()

    def batch(self, modules, jobs, inputs=""):
        with ThreadPoolExecutor(max_workers=jobs) as executor:
            modules = iter(modules)
            pending = deque(executor.submit(self.compile, name, inputs)
                            for name in (next(modules, None) for _ in range(jobs))
                            if name is not None)
            while pending:
                print(pending.popleft().result(), flush=True)
                name = next(modules, None)
                if name is not None:
                    pending.append(executor.submit(self.compile, name, inputs))


def dependency_stamp(paths):
    checksum = hashlib.sha256()
    for path in paths:
        checksum.update(f"{path.name} {digest(path)}\n".encode("ascii"))
    return checksum.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="persistent working directory for generated Lean modules")
    parser.add_argument("--base", type=Path, help="directory exporting LargeChecks, LargeFamily and LargeData")
    parser.add_argument("--wide", type=Path, help="directory exporting WideData")
    parser.add_argument("--witnesses", type=Path, default=WITNESSES)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--jobs", type=int, default=2)
    stage = parser.add_mutually_exclusive_group()
    stage.add_argument("--generate-only", action="store_true", help="write sources without compiling")
    stage.add_argument("--prepare", action="store_true", help="compile data and checker without WideData")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--owner", type=int, help="check the shards covering this original owner")
    selection.add_argument("--rows", nargs=2, type=int, metavar=("START", "STOP"),
                           help="check the shards intersecting this half-open row interval")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    if not args.generate_only and args.base is None:
        parser.error("--base is required to compile")
    if not (args.generate_only or args.prepare) and args.wide is None:
        parser.error("--wide is required to check witnesses")
    try:
        rows, owners, by_row, spans = read_rows(args.witnesses)
    except ValueError as error:
        parser.error(str(error))
    if args.owner is not None and args.owner not in spans:
        parser.error(f"owner {args.owner} has no witness group")
    first, last = args.rows or spans.get(args.owner, (0, COUNT))
    if not 0 <= first < last <= COUNT:
        parser.error(f"expected 0 <= START < STOP <= {COUNT}")

    directory = args.directory.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    put(directory / "CubeProfiles.lean", (HERE / "CubeProfiles.lean").read_text())
    data_parts = data_sources(directory, rows, owners, by_row)
    manifest = shard_sources(directory)
    shards = [shard for shard in manifest if shard["start"] < last and first < shard["stop"]]
    print(f"{COUNT} rows, {GROUPS} owners, {len(manifest)} shards; selected [{first}, {last})", flush=True)
    if args.generate_only:
        return

    wide = args.wide.resolve() if args.wide is not None else None
    build = Build(directory, args.base.resolve(), wide, args.lean)
    build.batch(["CubeProfiles", *data_parts], args.jobs)
    data_inputs = tuple(directory / f"{name}.olean" for name in data_parts)
    data_stamp = dependency_stamp(data_inputs)
    print(build.compile("CubeData", data_stamp), flush=True)
    if args.prepare:
        return
    wide_inputs = dependencies(wide, ("WideData",), ("WideData*", "WidePart*"))
    check_inputs = dependency_stamp(
        [directory / "CubeProfiles.olean", directory / "CubeData.olean", *data_inputs, *wide_inputs],
    )
    build.batch([shard["module"] for shard in shards], args.jobs, check_inputs)
    covered = sum(shard["stop"] - shard["start"] for shard in shards)
    print(f"verified {covered} witness rows in {len(shards)} shards", flush=True)


if __name__ == "__main__":
    main()
