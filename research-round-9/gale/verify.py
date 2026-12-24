"""Rebuild the Gale certificates through the requested round inside lake env."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / "research-round-4/gale/gale-round4.zip"
SHA256 = "4cc7365ed09a54cb1531bb144956c5bf42940db93a595dec36de088e1c63d8c5"
ORIGINAL = (
    "GaleLowerBound", "round3/GaleSort", "round4/RowCertificate",
    "round4/RowArray31", "round4/RowSlice", "round4/RowTile",
)
LOCAL = {
    6: ("FastTile", "Flags31", "FastTileCheck"),
    7: ("PackedFlags",),
    8: ("OriginalTile",),
    9: ("PackedRows", "Codes31", "PositiveTile", "InteriorTile"),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", choices=(7, 8, 9), type=int, default=9)
    args = parser.parse_args()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.35.0," not in version:
        raise SystemExit("Lean 4.35.0 required: " + version)
    if sha256(ARCHIVE.read_bytes()).hexdigest() != SHA256:
        raise SystemExit("Archive SHA-256 differs from " + SHA256)
    if not os.environ.get("LEAN_PATH"):
        raise SystemExit("Run this script inside lake env for Mathlib v4.35.0")
    print(version, flush=True)
    print(f"{ARCHIVE.name} SHA-256 {SHA256}", flush=True)
    deps = [str(Path(path).resolve()) for path in os.environ["LEAN_PATH"].split(os.pathsep) if path]
    with TemporaryDirectory(prefix="gale-clean-") as tmp, ZipFile(ARCHIVE) as archive:
        work = Path(tmp)
        modules = []
        for source in ORIGINAL:
            name = Path(source).name
            modules.append(name)
            (work / (name + ".lean")).write_bytes(
                archive.read(f"lean/problem02-gale-lower-bound/{source}.lean"))
        for number, names in LOCAL.items():
            if number <= args.through:
                for name in names:
                    modules.append(name)
                    shutil.copyfile(ROOT / f"research-round-{number}/gale" / (name + ".lean"),
                                    work / (name + ".lean"))
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *deps]))
        for name in modules:
            cmd = ["lean", "-j1", "-o", name + ".olean", name + ".lean"]
            print("$", " ".join(cmd), flush=True)
            subprocess.run(cmd, env=env, cwd=work, check=True)
        print(f"all {len(modules)} modules rebuilt through round {args.through}", flush=True)


if __name__ == "__main__":
    main()
