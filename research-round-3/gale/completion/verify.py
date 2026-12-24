"""Compile the archived game definitions, the sparse checker and a kernel-checked example."""

import argparse
import hashlib
import os
from functools import lru_cache
from itertools import product
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ARCHIVE = HERE.parents[2] / "research-round-1/02-audit/open-math-os/GaleLowerBound.lean"


def game_core(archive):
    # Copy whole consecutive declarations directly from the archived Mathlib source.
    text = archive.read_text()
    positions = text[text.index("/-- A quadruple"):text.index("/-- The value of one little-endian")]
    recurrence = text[text.index("/-- All four piles"):text.index("/-- A DFA decides precisely")]
    return "import Std\nnamespace Gale\nuniverse u v w\n" + positions + recurrence + "\nend Gale\n"


@lru_cache(None)
def losing(heaps):
    if sum(size > 0 for size in heaps) <= 1:
        return True
    return not any(
        losing(heaps[:index] + (smaller,) + heaps[index + 1:])
        for index, size in enumerate(heaps)
        for smaller in range(size)
    )


def sample(bound):
    # One Nat per (a, b) stores all heights of this pair. The sentinel is B+1.
    side = bound + 1
    bits = side.bit_length()
    pairs = {}
    for a, b in product(range(side), repeat=2):
        packed = 0
        for c in range(side):
            triple = (a, b, c)
            outcomes = [losing(triple + (d,)) for d in range(side)]
            height = next((d for d, value in enumerate(outcomes) if value), side)
            if any(value != (not any(triple) or d == height) for d, value in enumerate(outcomes)):
                raise ValueError(f"Cannot encode the outcomes of {triple} in one height")
            packed |= height << (bits * c)
        pairs[a, b] = packed
    cases = []
    for a in range(side):
        cases.append(f"    | {a} => match b with")
        cases.extend(f"      | {b} => {pairs[a, b]}" for b in range(side))
        cases.append("      | _ => 0")
    cases.append("    | _ => 0")
    match_expr = "\n".join(cases)
    return f"""import SparseCompletion
namespace Gale.SparseCompletion.Example
def row (a b c : Nat) : Nat :=
  let packed : Nat := match a with
{match_expr}
  (packed >>> ({bits} * c)) % {2**bits}
def slice (a : Nat) : Bool :=
  let indices := List.range {side}
  indices.all fun b => indices.all fun c => indices.all fun d => cellValid row ⟨a,b,c,d⟩
end Gale.SparseCompletion.Example
"""


def slice_module(a):
    return f"""import ExampleRows
namespace Gale.SparseCompletion.Example
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem checked_{a} : slice {a} = true := by decide
end Gale.SparseCompletion.Example
"""


def all_slices(bound):
    side = bound + 1
    imports = "\n".join(f"import Slice{a}" for a in range(side))
    numbers = ", ".join(str(a) for a in range(side))
    lemmas = ", ".join(f"checked_{a}" for a in range(side))
    return f"""{imports}
namespace Gale.SparseCompletion.Example
theorem good : checkBox {bound} row = true := by
  change ([{numbers}].all slice) = true
  simp only [List.all_cons, List.all_nil, {lemmas}, Bool.true_and]
theorem all_labels (x : Pos) (hx : bounded {bound} x) : marked row x = true ↔ Losing x :=
  checkBox_sound good x hx
-- The (1,1,1) row has height 0; raising its entry to 1 violates this cell.
example : cellValid (fun a b c => if a == 1 && b == 1 && c == 1 then 1 else row a b c)
    ⟨1,1,1,0⟩ = false := by decide
#print axioms good
#print axioms all_labels
end Gale.SparseCompletion.Example
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", action="store_true", help="use the complete source in a Mathlib lake env")
    parser.add_argument("--archive", type=Path, default=ARCHIVE, help="path to the original GaleLowerBound.lean")
    parser.add_argument("--bound", type=int, default=3, help="maximum heap size in the concrete example")
    args = parser.parse_args()
    if args.bound < 1:
        parser.error("the changed-row test requires a bound of at least 1")
    lean = shutil.which("lean")
    if not lean:
        raise SystemExit("Put Lean 4.35.0 on PATH.")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.35.0," not in version:
        raise SystemExit("Use the archived toolchain Lean 4.35.0.")
    expected_hash = hashlib.sha256(ARCHIVE.read_bytes()).hexdigest()
    source_hash = hashlib.sha256(args.archive.read_bytes()).hexdigest()
    if source_hash != expected_hash:
        raise SystemExit("The supplied source differs from the repository archive.")
    print("archive SHA-256", source_hash, flush=True)
    print("source mode:", "unchanged full Mathlib module" if args.mathlib else "archived game declarations + Std",
          flush=True)
    with TemporaryDirectory(prefix="gale-sparse-completion-") as temporary:
        work = Path(temporary)
        if args.mathlib:
            shutil.copyfile(args.archive, work / "GaleLowerBound.lean")
        else:
            (work / "GaleLowerBound.lean").write_text(game_core(args.archive))
        shutil.copyfile(HERE / "SparseCompletion.lean", work / "SparseCompletion.lean")
        (work / "ExampleRows.lean").write_text(sample(args.bound))
        modules = ["GaleLowerBound", "SparseCompletion", "ExampleRows"]
        for a in range(args.bound + 1):
            module = f"Slice{a}"
            (work / (module + ".lean")).write_text(slice_module(a))
            modules.append(module)
        (work / "Example.lean").write_text(all_slices(args.bound))
        modules.append("Example")
        existing = os.environ.get("LEAN_PATH") if args.mathlib else None
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, (str(work), existing))))
        for module in modules:
            command = [lean, "-j1", "-o", module + ".olean", module + ".lean"]
            print("lean", *command[1:], flush=True)
            subprocess.run(command, cwd=work, env=env, check=True)
    side = args.bound + 1
    print(f"B={args.bound}: {side**3} completion rows certify {side**4} labelled positions; altered row rejected.")


if __name__ == "__main__":
    main()
