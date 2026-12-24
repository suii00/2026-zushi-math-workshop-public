"""Check the rich-line census and balance witnesses for all 55 enumerated families."""
import argparse
import fcntl
from functools import reduce
from math import gcd, lcm
import os
from pathlib import Path
import subprocess

from one_triple import ROWS, main as enumerate_witnesses


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def homogeneous(values):
    scale = lcm(*(v.denominator for v in values))
    ints = [int(scale * v) for v in values]
    divisor = reduce(gcd, ints)
    if next(v for v in reversed(ints) if v) < 0:
        divisor = -divisor
    return "⟨" + ",".join(str(v // divisor) for v in ints) + "⟩"


def source():
    records = []

    def record(deleted, chosen, points, line):
        d = "⟨" + ",".join(map(str, deleted)) + "⟩"
        ps = "[" + ",".join(homogeneous((x, y, 1)) for x, y in points) + "]"
        ls = "[" + ",".join(homogeneous(ROWS[i][3]) for i in chosen) + "]"
        records.append("  ⟨" + ", ".join((d, ps, ls, homogeneous(line))) + "⟩")

    enumerate_witnesses(record)
    assert len(records) == 55
    return """import AffineWitness15
namespace SixNew.Incidence
def recorded : List Candidate := [
""" + ",\n".join(records) + """]
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem fixed_count : recorded.length = 55 ∧
    recorded.countP (fun r => r.fixedNew.length == 6) = 7 ∧
    recorded.countP (fun r => r.fixedNew.length == 5) = 48 := by decide +kernel

theorem checked : recorded.all candidateOK = true := by decide +kernel

theorem fixed_and_moving (r : Candidate) (hr : r ∈ recorded) (extra : List (ℝ × ℝ))
    (size : extra.length = 6-r.fixedNew.length) : determinedBalanced r extra :=
  real_obstruction r (List.all_eq_true.mp checked r hr) extra size

#print axioms fixed_and_moving
end SixNew.Incidence
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="dedicated scratch directory for the Lean build")
    args = parser.parse_args()
    work = args.directory.resolve()
    if work == ROOT or ROOT in work.parents:
        parser.error("choose a build directory outside the repository")
    work.mkdir(parents=True, exist_ok=True)
    lock = (work / ".affine15.lock").open("a")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        parser.error(f"another affine check is using {work}")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(
        [str(work)] + [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]))
    print(subprocess.check_output(["lean", "--version"], text=True).strip(), flush=True)
    generated = work / "FixedCandidates15.lean"
    generated.write_text(source())
    files = [ROOT / "research-round-6/geometry/OldLines15.lean",
             ROOT / "research-round-9/geometry/PivotCapacity15.lean",
             *(HERE / (n + ".lean") for n in ("DeletionGeometry15", "DeletionTable15", "Incidence15",
                                               "FixedWitness15", "AffineWitness15")), generated]
    for path in files:
        if path != generated:
            (work / path.name).write_bytes(path.read_bytes())
        proc = subprocess.run(["lean", "-j1", "-o", path.stem + ".olean", path.name], cwd=work, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(path.stem, proc.stdout.strip(), flush=True)
        if proc.returncode or "declaration uses 'sorry'" in proc.stdout:
            raise RuntimeError(f"{path.stem}: exit {proc.returncode}")
        if path == generated and "[propext, Classical.choice, Quot.sound]" not in proc.stdout:
            raise RuntimeError("unexpected axioms for the real obstruction theorem")


if __name__ == "__main__":
    main()
