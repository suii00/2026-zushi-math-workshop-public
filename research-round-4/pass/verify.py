"""Rebuild the 14,286-state theorem. Run with Lean 4.35.0 and Mathlib v4.35.0."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import shutil
import subprocess
from tempfile import TemporaryDirectory

from make_certificate import generate
from make_witnesses import generate_witnesses


HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2, help="number of independent Lean processes")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.35.0," not in version:
        raise SystemExit("This certificate was checked with Lean 4.35.0.")
    with TemporaryDirectory(prefix="zushi-pass-proof-") as directory:
        work = Path(directory)
        for source in HERE.glob("*.lean"):
            shutil.copyfile(source, work/source.name)
        generate(work, 332)
        generate_witnesses(work)
        env = os.environ.copy()
        libs = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([directory] + libs)

        def compile_module(name):
            cmd = ["lean", "-j1", "-o", name+".olean", name+".lean"]
            result = subprocess.run(cmd, cwd=work, env=env, text=True, capture_output=True)
            output = result.stdout + result.stderr
            if result.returncode or "sorry" in output:
                raise RuntimeError(f"{' '.join(cmd)} (exit {result.returncode})\n{output}")
            return f"$ {' '.join(cmd)}\n{output}exit 0"

        def compile_batch(modules):
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                for line in pool.map(compile_module, modules):
                    print(line, flush=True)

        for name in ("PassGame", "PassCertificate"):
            print(compile_module(name), flush=True)
        compile_batch(["PassData", "PassWords"])
        print(compile_module("PassRanking"), flush=True)
        print(compile_module("PassWitnesses"), flush=True)
        game = sorted(p.stem for p in work.glob("GameRows*.lean"))
        witnesses = sorted(p.stem for p in work.glob("WitnessRows*.lean"))
        compile_batch(game + witnesses)
        compile_batch(["GameBox", "PassAllWitnesses"])
        print(compile_module("PassBound"), flush=True)
        print(f"Verified {len(game)} game-table modules and {len(witnesses)} witness modules.")


if __name__ == "__main__":
    main()
