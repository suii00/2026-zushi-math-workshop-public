"""Kernel-check all 1,330 choices of three deletions in resumable batches."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import fcntl
from hashlib import sha256
import os
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def combine(proofs):
    if len(proofs) == 1:
        return proofs[0]
    middle = len(proofs) // 2
    return f"(join {combine(proofs[:middle])} {combine(proofs[middle:])})"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="dedicated Lean build directory")
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    work = args.directory.resolve()
    if args.jobs <= 0 or work == ROOT or ROOT in work.parents:
        parser.error("specify a positive job count and a build directory outside the repository")
    work.mkdir(parents=True, exist_ok=True)
    lock = (work / ".capacity15.lock").open("a")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        parser.error(f"another deletion check is using {work}")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(
        [str(work)] + [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]))
    lean_version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(lean_version, flush=True)
    inputs = sha256(lean_version.encode())
    sources = [ROOT / "research-round-6/geometry/OldLines15.lean",
               ROOT / "research-round-9/geometry/PivotCapacity15.lean",
               HERE / "DeletionGeometry15.lean", HERE / "DeletionTable15.lean"]
    for path in [Path(__file__), *sources]:
        inputs.update(path.read_bytes())

    def compile_module(name, source):
        path, target = work / (name + ".lean"), work / (name + ".olean")
        receipt = work / (name + ".capacity-hash")
        key = inputs.hexdigest() + " " + sha256(source).hexdigest()
        if receipt.exists() and target.exists() and path.exists() and path.read_bytes() == source:
            if receipt.read_text().strip() == key + " " + sha256(target.read_bytes()).hexdigest():
                return
        receipt.unlink(missing_ok=True)
        path.write_bytes(source)
        proc = subprocess.run(["lean", "-j1", "-o", target.name, path.name], cwd=work, env=env,
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode or "declaration uses 'sorry'" in proc.stdout:
            raise RuntimeError(f"{name} failed\n{proc.stdout}")
        if name == "AllDeletions15" and "[propext, Classical.choice, Quot.sound]" not in proc.stdout:
            raise RuntimeError(f"unexpected axioms\n{proc.stdout}")
        receipt.write_text(key + " " + sha256(target.read_bytes()).hexdigest())
        print(name, proc.stdout.strip(), flush=True)

    for path in sources:
        compile_module(path.stem, path.read_bytes())
    header = "namespace SixNew\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0\n"
    chunks, rows = [], []
    for a in range(21):
        row = []
        for start in range(a + 1, 21, 4):
            end = min(start + 4, 21)
            name = f"Del{a:02d}From{start:02d}"
            body = ["import DeletionTable15\n", header]
            leaves = []
            for b in range(start, end):
                leaf = f"tail_{a}_{b}"
                body.append(f"private theorem {leaf} : tailCheck {a} {b} = true := by decide +kernel\n")
                leaves.append("(one " + leaf + ")")
            thm = f"part_{a}_{start}"
            body.append(f"theorem {thm} : Range (fun b => tailCheck {a} b = true) {start} {end} := "
                        + combine(leaves) + "\nend SixNew\n")
            chunks.append((name, "".join(body).encode()))
            row.append(thm)
        rows.append("(one (" + (combine(row) if row else "by intro b h₁ h₂; omega") + "))")
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(lambda pair: compile_module(*pair), chunks))
    imports = "".join("import " + name + "\n" for name, _ in chunks)
    final = imports + header + "theorem tails : AllTails := " + combine(rows) + "\n" + """
theorem deletion_bounds (a b c : Fin 21) (ab : a < b) (bc : b < c) :
    let d : Deletion := ⟨a.val,b.val,c.val⟩
    let active := activeRows coordinateRows d
    let h := hardMask active d
    12 ≤ hardCount h ∧ ∀ line ∈ active,
      capacity h line 2 ≤ 2 ∧ capacity h line 3 ≤ 2 ∧ capacity h line 4 ≤ 3 :=
  bounds_of_checked (all_checked tails a b c ab bc)
#print axioms deletion_bounds
end SixNew
"""
    compile_module("AllDeletions15", final.encode())


if __name__ == "__main__":
    main()
