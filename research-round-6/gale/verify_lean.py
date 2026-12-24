"""Rebuild the round-six recurrence checks in a Lean 4.35.0 mathlib environment."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from check_flags import ARCHIVE, HERE


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--try-row-identity", action="store_true",
                        help="also attempt the expensive 5,456-entry kernel comparison")
    args = parser.parse_args()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.35.0," in version, version
    assert sha256(ARCHIVE.read_bytes()).hexdigest() == "e1d31333139aa9191cf2519b8207895196b802a2624ca357889d233197f45675"
    base = "lean/problem02-gale-lower-bound/"
    original = ["GaleLowerBound", "round3/GaleSort", "round4/RowCertificate",
                "round4/RowArray31", "round4/RowSlice", "round4/RowTile"]
    local = ["Cell31", "FastTile", "Flags31", "FastTileCheck"]
    if args.try_row_identity:
        local.append("RowFlags31")
    with TemporaryDirectory(prefix="gale-round6-") as tmp, ZipFile(ARCHIVE) as archive:
        work = Path(tmp)
        for module in original:
            (work / (Path(module).name + ".lean")).write_bytes(archive.read(base + module + ".lean"))
        for module in local:
            shutil.copyfile(HERE / (module + ".lean"), work / (module + ".lean"))
        deps = [str(Path(path).resolve()) for path in os.environ.get("LEAN_PATH", "").split(os.pathsep) if path]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp] + deps))
        for name in [Path(module).name for module in original] + local:
            cmd = ["lean", "-j1", "-o", name + ".olean", name + ".lean"]
            print("$", " ".join(cmd), flush=True)
            subprocess.run(cmd, cwd=work, env=env, check=True)


if __name__ == "__main__":
    main()
