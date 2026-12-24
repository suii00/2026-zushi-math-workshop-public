"""Rebuild the exact sources for Gale.twentythree_states from the OS archive.

Run under "lake env" in an installation of Mathlib v4.35.0.  The only
precompiled imports used are Lean and Mathlib's own dependencies.
"""

import argparse
import hashlib
import os
import subprocess
import tempfile
from pathlib import Path
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "gale-round3-final.zip"
EXPECTED = "df338c771e16b467bf29c35e248ef79860c17f21f0b31e57b3da4d9e7594aff7"
ROOT = "lean/problem02-gale-lower-bound/"
MANIFEST = ROOT + "round3/ZIP-MANIFEST.sha256"


def audit():
    """Check the public ZIP and its payload, excluding the manifest itself."""
    if hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() != EXPECTED:
        raise ValueError("Unexpected archive hash")
    with ZipFile(ARCHIVE) as archive:
        names = archive.namelist()
        if len(set(names)) != len(names) or archive.testzip() is not None:
            raise ValueError("Duplicate entry or CRC failure")
        checked = set()
        for line in archive.read(MANIFEST).decode().splitlines():
            expected, name = line.split("  ", 1)
            if name in checked or hashlib.sha256(archive.read(name)).hexdigest() != expected:
                raise ValueError(f"Invalid manifest entry: {name}")
            checked.add(name)
        if checked != set(names) - {MANIFEST}:
            raise ValueError("Manifest does not cover the ZIP payload")
    print(f"Public ZIP SHA-256 {EXPECTED}", flush=True)
    print(f"All {len(names)} CRCs and {len(checked)} payload hashes match.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-only", action="store_true", help="skip the Lean build")
    args = parser.parse_args()
    audit()
    if args.audit_only:
        return
    modules = ["GaleLowerBound", "GaleThree", "round3/GaleVariableWidth",
               "round3/GaleRowSplit", "round3/SixteenData"]
    modules.extend(f"round3/Tile{n:02d}" for n in range(18))
    modules.extend(["round3/SixteenCertificate", "round3/SixteenNormal",
                    "round3/SixteenDifferent", "round3/GaleSixteenFinal",
                    "round3/twentythree/GaleTwentyThree"])
    subprocess.run(["lean", "--version"], check=True)
    with ZipFile(ARCHIVE) as archive, tempfile.TemporaryDirectory() as directory:
        build = Path(directory)
        env = os.environ.copy()
        # Running outside the Mathlib checkout requires absolute library paths.
        libraries = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([directory] + libraries)
        for module in modules:
            name = Path(module).name
            source = name + ".lean"
            (build / source).write_bytes(archive.read(ROOT + module + ".lean"))
            args = ["lean", "-j1", "-o", name + ".olean", source]
            print("$ " + " ".join(args), flush=True)
            subprocess.run(args, cwd=build, env=env, check=True)
    print(f"exit 0; all {len(modules)} proof modules rebuilt from sources", flush=True)


if __name__ == "__main__":
    main()
