"""Generate the 2,048 by 2,048 completion table and verify it in Lean's kernel."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import subprocess
import sys

BASE = Path(__file__).resolve().parents[2] / "research-round-4/pass"
sys.path.insert(0, str(BASE))
from large_certificate import tree
from large_checks import intervals
from make_certificate import balanced, certify_range, pack, pass_table

SIDE = 2048
ROWS = 16
STRIDE = 8
PACK = 8


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def anchors(row, width):
    used = 0
    values = [0]
    for i, completion in enumerate(row, 1):
        used |= 1 << completion
        if i % STRIDE == 0:
            values.append(used)
    return [pack(values[i:i + PACK], width) for i in range(0, len(values), PACK)]


def parts(work, side):
    table = pass_table(side)
    width = max(max(map(max, table)), side - 1) + 1
    bits = (width - 1).bit_length()
    starts = list(range(0, side, ROWS))
    for start in starts:
        src = ["import PassCertificate", "namespace PassNim", "set_option maxRecDepth 500000"]
        values, masks, plain = [], [], []
        for a in range(start, start + ROWS):
            values.append(pack(table[a], bits))
            packed = balanced(anchors(table[a], width), "g")
            src.append(f"def widePassRow{a} (g : Nat) : Nat := {packed}")
            masks.append(f"widePassRow{a} g")
            # For b divisible by 8, the set {a xor j | j < b} depends only
            # on a / 8: the low three bits permute each full block of eight.
            if a % STRIDE == 0:
                packed = balanced(anchors([a ^ j for j in range(side)], width), "g")
                src.append(f"def widePlainRow{a} (g : Nat) : Nat := {packed}")
                plain.append(f"widePlainRow{a} g")
        src.extend([
            f'def wideRow{start} (a : Nat) : Nat := {balanced(values, "a", start)}',
            f'def widePassPart{start} (a g : Nat) : Nat := {tree(masks, "a", start)}',
            f'def widePlainPart{start} (a g : Nat) : Nat := {tree(plain, "a/8", start//8)}',
            "end PassNim",
        ])
        (work / f"WidePart{start:04}.lean").write_text("\n".join(src) + "\n")
    src = [f"import WidePart{i:04}" for i in starts]
    src += ["namespace PassNim"]
    rows = tree([f"wideRow{i} a" for i in starts], "a/16")
    src += [f"def wideValue (p : Bool) (a b : Nat) : Nat :=\n  if p then field {bits} ({rows}) b else a ^^^ b"]
    for label in ("Plain", "Pass"):
        root = tree([f"wide{label}Part{i} a g" for i in starts], "a/16")
        src.append(f"def wide{label}Anchor (a g : Nat) : Nat := {root}")
    src += [
        "def wideData : Certificate := ⟨wideValue, fun p a b =>",
        "  let q := b / 8",
        "  let block := if p then widePassAnchor a (q/8) else widePlainAnchor a (q/8)",
        f"  advance (wideValue p a) (8*q) (field {width} block (q%8)) (b%8)⟩",
        "theorem wideOrigin : wideData.value false 0 0 = 0 := by decide",
        "end PassNim",
    ]
    (work / "WideData.lean").write_text("\n".join(src) + "\n")


def game_checks(work, side):
    names = []
    for start in range(0, side, 4):
        src = ["import WideData", "import LargeChecks", "namespace PassNim", "open Large",
               "set_option maxHeartbeats 0", "set_option maxRecDepth 500000",
               "set_option exponentiation.threshold 8192"]
        rows = []
        for a in range(start, start + 4):
            code, proof = intervals(f"both wideData {a}", 0, side, 16, f"cell{a}")
            src.append(code)
            rows.append(f"(Checked.single {a} (row_of_intervals wideData {a} {side} {proof}))")
        name = f"wideRows{start}"
        src.append(f"theorem {name} : Checked (rowCheck wideData {side}) {start} {start+4} := {certify_range(rows)}")
        src.append("end PassNim")
        (work / f"WideGame{start:04}.lean").write_text("\n".join(src) + "\n")
        names.append(name)
    src = [f"import WideGame{i:04}" for i in range(0, side, 4)]
    src += ["namespace PassNim",
            f"theorem wideComplete : Valid wideData {side} := valid_of_checked {certify_range(names)}",
            "#print axioms wideComplete", "end PassNim"]
    (work / "WideBox.lean").write_text("\n".join(src) + "\n")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path, help="separate persistent directory for each table/build")
    p.add_argument("--side", type=int, default=SIDE, help="multiple of 16; use 32 for a smoke test")
    p.add_argument("--stage", choices=("generate", "data", "checks", "aggregate", "all"), default="all")
    p.add_argument("--rows", nargs=2, type=int, metavar=("START", "STOP"), help="check a half-open range, multiples of four")
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--memory", type=int, help="per-module Lean memory threshold in MiB")
    args = p.parse_args()
    work, side = args.work.resolve(), args.side
    memory = args.memory if args.memory is not None else (8000 if side >= 4096 else 3000)
    if memory < 1:
        p.error("--memory must be positive")
    if side <= 0 or side % ROWS or args.jobs < 1:
        p.error("side must be a positive multiple of 16 and jobs positive")
    lo, hi = args.rows or (0, side)
    if (not 0 <= lo < hi <= side or lo % 4 or hi % 4
            or (args.rows and args.stage != "checks")):
        p.error("--rows requires --stage checks and valid four-row boundaries")
    work.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    paths = [Path(s).resolve() for s in env.get("LEAN_PATH", "").split(os.pathsep) if s]
    env["LEAN_PATH"] = os.pathsep.join(map(str, [work] + paths))
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    deps = [Path(__file__), *(BASE / x for x in ("large_certificate.py", "large_checks.py", "make_certificate.py"))]
    for name in ("PassGame", "PassCertificate", "PassWords", "LargeWords", "LargeRanking", "LargeChecks"):
        dep = next((d / (name + ".olean") for d in paths if (d / (name + ".olean")).is_file()), None)
        if not dep:
            p.error(f"{name}.olean missing from LEAN_PATH")
        deps.append(dep)
    stamp = "\n".join([version, str(side)] + [digest(file) for file in deps])
    identity = work / "wide.inputs"
    if identity.exists() and identity.read_text() != stamp:
        p.error("inputs changed; choose a fresh work directory")
    if not identity.exists():
        if args.stage not in ("generate", "all"):
            p.error("generate the sources first")
        parts(work, side)
        game_checks(work, side)
        identity.write_text(stamp)
    print(f"{version}; table side {side}; build {work}", flush=True)

    def compile_module(name):
        src, out = work / (name + ".lean"), work / (name + ".olean")
        receipt = work / (name + ".sha256")
        if receipt.exists() and out.exists() and receipt.read_text() == digest(src) + " " + digest(out):
            return
        r = subprocess.run(["lean", "-j1", "-M", str(memory), "-o", out.name, src.name],
                           cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if r.returncode or "sorry" in r.stdout:
            raise RuntimeError(f"{name} failed ({r.returncode}):\n{r.stdout}")
        print(name, r.stdout.strip(), flush=True)
        receipt.write_text(digest(src) + " " + digest(out))

    def batch(names):
        with ThreadPoolExecutor(args.jobs) as pool:
            for _ in pool.map(compile_module, names):
                pass
    if args.stage in ("data", "all"):
        batch([f"WidePart{i:04}" for i in range(0, side, ROWS)])
        compile_module("WideData")
    if args.stage in ("checks", "all"):
        batch([f"WideGame{i:04}" for i in range(lo, hi, 4)])
    if args.stage in ("aggregate", "all"):
        compile_module("WideBox")


if __name__ == "__main__":
    main()
