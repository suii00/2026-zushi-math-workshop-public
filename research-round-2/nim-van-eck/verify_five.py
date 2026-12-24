"""Build the split kernel certificate from the archived declarations, using Lean 4.35.0.

The default builds the exact missing Boolean identity using only Std. --mathlib
additionally rebuilds the original general game and complete five-state theorem
when the caller's LEAN_PATH contains Mathlib.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / "research-round-1/02-audit/open-math-os"


def declaration(source, name):
    """Copy a whole, blank-line-delimited declaration from the archived file."""
    pattern = rf"^(?:structure|abbrev|def) {name}\b[^\n]*(?:\n(?!\n)[^\n]*)*"
    match = re.search(pattern, source, re.MULTILINE)
    if match is None:
        raise ValueError(f"Missing declaration: {name}")
    return match.group()


def build(mathlib):
    general = (SOURCE / "GaleLowerBound.lean").read_text()
    five = (SOURCE / "GaleFive.lean").read_text()
    split = (HERE / "FiveRows.lean.inc").read_text()
    names = ("Quad", "Pos", "piles", "terminal", "moves", "boxPositions", "validTable")
    copied = [declaration(general, name) for name in names]
    copied += [declaration(five, name) for name in ("flatIndex", "certificateBits", "certificateValue")]
    header = "import Std\nnamespace Gale\nuniverse u\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000"
    standalone = "\n\n".join([header, *copied, split, "#print axioms certificate_valid\nend Gale\n"])
    with TemporaryDirectory(prefix="gale-five-kernel-") as tmp:
        work = Path(tmp)
        version = subprocess.check_output(["lean", "--version"], text=True).strip()
        print(version, flush=True)
        if "version 4.35.0," not in version:
            raise RuntimeError("Use the archived Lean toolchain, 4.35.0")
        (work / "CoreCheck.lean").write_text(standalone)
        subprocess.run(["lean", "-j1", "-M", "2500", "CoreCheck.lean"], cwd=work, check=True)
        if mathlib:
            # Preserve every other declaration and proof, including five_states.
            target = "theorem certificate_valid : validTable certificateValue 11 = true := by\n  native_decide"
            if five.count(target) != 1:
                raise ValueError("The archived certificate proof has changed")
            (work / "GaleFiveKernel.lean").write_text(five.replace(target, split.rstrip()))
            (work / "GaleLowerBound.lean").write_text(general)
            env = os.environ.copy()
            env["LEAN_PATH"] = os.pathsep.join(filter(None, (tmp, env.get("LEAN_PATH"))))
            subprocess.run(["lean", "-j1", "-o", "GaleLowerBound.olean", "GaleLowerBound.lean"],
                           cwd=work, env=env, check=True)
            subprocess.run(["lean", "-j1", "GaleFiveKernel.lean"], cwd=work, env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", action="store_true")
    build(parser.parse_args().mathlib)
