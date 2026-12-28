"""Run in the external Lean toolchain on a fresh, built v1.0.0 release."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
LEAN = "f0762daa887268d43a6198ba4c4eed7f8e3ad59b"
MANIFEST = "e486dedf2ed5a488a7a7b17bae4fb5ec5f4b2a7d8b90eb05b26d597e765c8d39"


def verify(project, tmp):
    src = HERE / "Transfer.lean"
    text = src.read_text()
    for file, begin, end in (
        ("Game", "variable {V", "theorem F_le"),
        ("StrictThird", "namespace EdgeLoss.StrictThird", "private theorem jump_size"),
    ):
        source = (REPO / "lean" / "edge-loss" / "EdgeLoss" / (file + ".lean")).read_text()
        part = source[source.index(begin):source.index(end)]
        assert text.count(part) == 1, file
        print("exact fragment", file, len(part))
    os.chdir(project)
    assert hashlib.sha256(Path("SHA256SUMS").read_bytes()).hexdigest() == MANIFEST
    files = Path("SHA256SUMS").read_text().splitlines()
    assert len(files) == 140
    for row in files:
        digest, filename = row.split("  ")
        assert hashlib.sha256(Path(filename).read_bytes()).hexdigest() == digest, filename
    lake = ["lake", "env"]
    assert subprocess.check_output(lake + ["lean", "--githash"], text=True).strip() == LEAN
    lean = lake + ["lean", "-t0", "-DwarningAsError=true"]
    assert subprocess.check_output(lean + ["Final.lean"]) == Path("verification/Final.txt").read_bytes()
    print("release", len(files), "files, Final.lean output matches")
    prove(src, tmp, lake, lean,
          ["Transfer29." + x for x in ("rooted", "rigidity", "charge", "free", "bundle")])
    prove(HERE / "Leaf.lean", tmp, lake, lean, ["Leaf29.half"])


def prove(src, tmp, lake, lean, targets):
    text = src.read_text()
    bridge = tmp / src.name
    shutil.copyfile(src, bridge)
    result = subprocess.check_output(lean + ["-R", tmp, "-o", bridge.with_suffix(".olean"), bridge],
                                     text=True)
    assert result.splitlines() == [
        f"'{t}' depends on axioms: [propext, Classical.choice, Quot.sound]" for t in targets]
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", text)
    print(result.strip())
    lib = subprocess.check_output(lake + ["printenv", "LEAN_PATH"], text=True).strip()
    export = tmp / (src.stem + ".ndjson")
    with export.open("xb") as out:
        subprocess.run(lake + ["env", f"LEAN_PATH={tmp}{os.pathsep}{lib}",
                               "leanexport", src.stem, "--", *targets], stdout=out, check=True)
    for checker in ("leanchecker", "leanchecker-paranoid"):
        status = subprocess.check_output(lake + [checker, "--from-export", export], text=True)
        assert "accepts the solution" in status
        print(checker, status.strip())


if __name__ == "__main__":
    if len(sys.argv) != 2 or not __debug__:
        raise SystemExit("python3.12 -B verify_transfer.py PATH_TO_BUILT_RELEASE")
    with TemporaryDirectory() as scratch:
        verify(Path(sys.argv[1]).resolve(), Path(scratch).resolve())
