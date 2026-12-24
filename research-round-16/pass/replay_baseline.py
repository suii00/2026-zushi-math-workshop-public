"""Replay the archived round-4 Lean sources and the round-8 counting lemma."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import fcntl
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[2]
OLD = ROOT / "research-round-4/pass"
sys.path.insert(0, str(OLD))
from verify_large import BASICS, DATA_PARTS, WITNESS_PARTS, GAME_CHECKS, WITNESS_CHECKS

ARCHIVE = OLD / "pass-nim-137116-certificate.zip"
ARCHIVE_HASH = "e84350506f580e05ba93d31341709920b95eef125395a96587a3502e5abb81d3"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path, help="dedicated build directory outside the checkout")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--data-only", action="store_true", help="stop once the old table and family are available")
    args = parser.parse_args()
    work = args.work.resolve()
    if args.jobs < 1 or work == ROOT or ROOT in work.parents:
        parser.error("use at least one job and a build directory outside the checkout")
    if digest(ARCHIVE) != ARCHIVE_HASH:
        parser.error("round-4 archive SHA-256 does not match")
    paths = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    stamp = sha256(ARCHIVE_HASH.encode())
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    stamp.update(version.encode())
    for name in ("Fintype", "Finset"):
        match = next((p / f"Mathlib/Data/{name}/Card.olean" for p in paths
                      if (p / f"Mathlib/Data/{name}/Card.olean").is_file()), None)
        if match is None:
            parser.error("run under lake env in the built Mathlib checkout")
        stamp.update(digest(match).encode())

    work.mkdir(parents=True, exist_ok=True)
    lock = (work / ".baseline.lock").open("a")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        parser.error(f"another archive replay is using {work}")
    with zipfile.ZipFile(ARCHIVE) as archive:
        for member in archive.namelist():
            if member.endswith(".lean"):
                (work / Path(member).name).write_bytes(archive.read(member))
    for name in ("MultiProfiles", "MultiBound"):
        source = ROOT / "research-round-8/pass" / f"{name}.lean"
        stamp.update(digest(source).encode())
        (work / source.name).write_bytes(source.read_bytes())
    version_id = stamp.hexdigest()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *paths])))

    def compile_module(name):
        source, target = work / f"{name}.lean", work / f"{name}.olean"
        receipt = work / f"{name}.baseline-receipt"
        key = version_id + " " + digest(source)
        if target.is_file() and receipt.is_file() and receipt.read_text().strip() == key + " " + digest(target):
            return
        receipt.unlink(missing_ok=True)
        proc = subprocess.run(["lean", "-j1", "-o", target.name, source.name], cwd=work, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if proc.returncode or "declaration uses 'sorry'" in proc.stdout:
            raise RuntimeError(f"{name}: exit {proc.returncode}\n{proc.stdout}")
        receipt.write_text(f"{key} {digest(target)}\n")
        print(name, proc.stdout.strip(), flush=True)

    for name in BASICS:
        compile_module(name)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(compile_module, DATA_PARTS + WITNESS_PARTS))
        list(pool.map(compile_module, ["LargeData", "LargeFamily"]))
        if args.data_only:
            return
        list(pool.map(compile_module, GAME_CHECKS + WITNESS_CHECKS))
        list(pool.map(compile_module, ["LargeBox", "LargeAllWitnesses"]))
    for name in ("LargeBound", "MultiProfiles", "MultiBound"):
        compile_module(name)


if __name__ == "__main__":
    main()
