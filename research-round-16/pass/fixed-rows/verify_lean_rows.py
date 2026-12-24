"""Generate finite kernel proofs for unbounded fixed rows of three-heap pass-Nim."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import reduce
from hashlib import sha256
from math import gcd
from pathlib import Path
import os
import struct
import subprocess

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[2] / "research-round-4" / "pass"
TOP = 27


def archive(path):
    data = path.read_bytes()
    assert data[:8] == b"PASSRBIN"
    at = 8
    rows = []
    for a in range(TOP + 1):
        i, start, period = struct.unpack_from("<III", data, at)
        assert a == i and 0 < period
        at += 12
        offsets = struct.unpack_from(f"<{start + period}h", data, at)
        at += 2 * len(offsets)
        assert all(abs(x) <= a + 1 for x in offsets)
        word = 0
        for delta in reversed(offsets):
            word = (word << 6) | (32 + delta)
        rows.append((start, period, word))
    assert at == len(data)
    return rows


def combine(names):
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return f"(Checked.combine {combine(names[:mid])} {combine(names[mid:])})"


def minimality_artifacts(work, rows, maximum):
    lines = ["import PassRowData", "import PeriodMinimality", "namespace PassNim.FixedRows",
             "set_option maxRecDepth 100000", "set_option maxHeartbeats 0"]
    for a, (start, period, word) in enumerate(rows[:maximum + 1]):
        width = max(1, (period - 1).bit_length())
        # Read just one rotation of the period, starting safely past the bias.
        symbols = [(word >> (6 * (start + (max(32, start) + j - start) % period))) & 63
                   for j in range(period)]
        witnesses = 0
        for shift in range(1, period):
            j = next(j for j in range(period) if symbols[j] != symbols[(j + shift) % period])
            witnesses |= j << (width * (shift - 1))
        lines += [f"theorem minimum{a:02d} : LeastRow (row {a}) :=",
                  f"  least_of_test _ {width} 0x{witnesses:x} (by decide +kernel)"]
    lines.append("end PassNim.FixedRows")
    (work / "PassRowMinimumData.lean").write_text("\n".join(lines) + "\n")
    for cap in {min(10, maximum), maximum}:
        lines = ["import PassRowMinimumData", f"import PassRows{cap}", "namespace PassNim.FixedRows",
                 f"theorem least_game_rows{cap} (a : Nat) (ha : a ≤ {cap}) :",
                 "    LeastGamePeriod a (row a).start (row a).period := by",
                 f"  apply least_game_period _ (fun b c => losing_iff_value{cap} a b c ha)"]
        for a in range(cap + 1):
            lines += [f"  by_cases h{a} : a={a}", f"  · subst a; exact minimum{a:02d}"]
        lines += ["  omega", f"#print axioms least_game_rows{cap}"]
        for a in ({9, 10, 27} & set(range(cap + 1))):
            if cap > 10 and a < 27:
                continue
            start, period, _ = rows[a]
            lines += [f"theorem least_game_row{a:02d} : LeastGamePeriod {a} {start} {period} :=",
                      f"  least_game_rows{cap} _ (by decide)"]
        lines.append("end PassNim.FixedRows")
        (work / f"PassRowPeriods{cap}.lean").write_text("\n".join(lines) + "\n")


def generate(work, rows, maximum, batch):
    defs = [f"def row{i:02d} : Row := ⟨{s}, {p}, 0x{w:x}⟩"
            for i, (s, p, w) in enumerate(rows)]
    # Adjacent subtrees differ in depth by at most one, independent of row index.
    def lookup(lo, hi):
        if hi == lo + 1:
            return f"row{lo:02d}"
        mid = (lo + hi) // 2
        return f"(if i < {mid} then {lookup(lo, mid)} else {lookup(mid, hi)})"
    defs += [f"def row (i : Nat) : Row := {lookup(0, len(rows))}",
             "def value (a b : Nat) : Nat := (row a).atHeap b"]
    (work / "PassRowData.lean").write_text("import PeriodicRows\nnamespace PassNim.FixedRows\n" +
                                         "\n".join(defs) + "\nend PassNim.FixedRows\n")
    modules = []
    for a in range(maximum + 1):
        width = a.bit_length()
        phase = reduce(lambda x, y: x * y // gcd(x, y),
                       (row[1] for row in rows[:a + 1]), 1 << width)
        cut = max(32, max(row[0] for row in rows[:a + 1]))
        radius = a + 1
        end = cut + radius + phase
        module = f"PassRowProof{a:02d}"
        names = []
        lines = ["import PassRowData", "namespace PassNim.FixedRows",
                 "set_option maxHeartbeats 0", "set_option maxRecDepth 100000"]
        for i in range(0, end, batch):
            stop = min(end, i + batch)
            name = f"part{i}"
            names.append(name)
            lines.extend([f"private theorem {name} : Checked (test value {a} {radius}) {i} {stop} :=",
                          f"  checked_chunk {i} {stop - i} (by decide +kernel)"])
        lines.extend([f"theorem law{a:02d} : Law value {a} :=",
                      f"  law_of_checks (cut := {cut}) (p := {phase}) (r := {radius}) (by decide) (by decide)",
                      f"    (shifts_of_rows (rows := row) (by decide) (by decide +kernel))",
                      f"    (xor_shift (h := {width}) (by decide) (by decide)) {combine(names)}",
                      "end PassNim.FixedRows"])
        (work / (module + ".lean")).write_text("\n".join(lines) + "\n")
        modules.append(module)
    for cap in {min(10, maximum), maximum}:
        imports = [f"import {name}" for name in modules[:cap + 1]]
        lines = imports + ["namespace PassNim.FixedRows",
                           f"theorem losing_iff_value{cap} (a b c : Nat) (ha : a ≤ {cap}) :",
                           "    Losing true a b c ↔ value a b = c := by",
                           f"  apply losing_iff_value (top := {cap}) _ a b c ha",
                           "  intro i hi"]
        for i in range(cap + 1):
            lines += [f"  by_cases h{i} : i = {i}", f"  · subst i; exact law{i:02d}"]
        lines += ["  omega", f"#print axioms losing_iff_value{cap}", "end PassNim.FixedRows"]
        (work / f"PassRows{cap}.lean").write_text("\n".join(lines) + "\n")
    minimality_artifacts(work, rows, maximum)
    return modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--maximum", type=int, default=TOP, choices=range(TOP + 1))
    parser.add_argument("--batch", type=int, default=64)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--generate-only", action="store_true")
    args = parser.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    work = args.work.resolve()
    assert args.batch > 0 and args.jobs > 0
    subprocess.run(["c++", "-O3", "-std=c++17", str(HERE / "pass_rows.cpp"),
                    "-o", str(work / "make_rows")], check=True)
    with (work / "generator.log").open("w") as out:
        subprocess.run([str(work / "make_rows"), str(TOP), "16000", str(work / "rows27.bin")],
                       stdout=out, check=True)
    subprocess.run(["c++", "-O3", "-std=c++17", str(HERE / "audit_pass_rows.cpp"),
                    "-o", str(work / "audit_rows")], check=True)
    with (work / "legal-audit.log").open("w") as out:
        subprocess.run([str(work / "audit_rows"), str(work / "rows27.bin"), str(TOP)],
                       stdout=out, check=True)
    print("PASSRBIN through row 27 SHA-256:", sha256((work / "rows27.bin").read_bytes()).hexdigest(),
          flush=True)
    modules = generate(work, archive(work / "rows27.bin"), args.maximum, args.batch)
    if args.generate_only:
        return
    env = os.environ.copy()
    env["LEAN_PATH"] = str(work) + os.pathsep + env.get("LEAN_PATH", "")

    def build(source):
        source = Path(source)
        dest = work / (source.stem + ".olean")
        result = subprocess.run(["lean", "-o", str(dest), str(source)], cwd=work,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env)
        if result.stdout:
            print(result.stdout, end="", flush=True)
        result.check_returncode()
        print(f"verified {source.stem}", flush=True)

    for source in [BASE / "PassGame.lean", BASE / "PassCertificate.lean",
                   HERE.parent / "PlainNim.lean", HERE / "PeriodicRows.lean", HERE / "PeriodMinimality.lean",
                   work / "PassRowData.lean", work / "PassRowMinimumData.lean"]:
        # Lean locates source modules in the working directory.
        local = work / source.name
        if source != local:
            local.write_bytes(source.read_bytes())
        build(local)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(build, [work / (s + ".lean") for s in modules]))
    for cap in sorted({min(10, args.maximum), args.maximum}):
        build(work / f"PassRows{cap}.lean")
        build(work / f"PassRowPeriods{cap}.lean")
    queries = []
    if args.maximum >= 10:
        queries.append("SmallRowQueries")
    if args.maximum == TOP:
        queries.append("PassRowQueries")
    for module in queries:
        local = work / (module + ".lean")
        local.write_bytes((HERE / local.name).read_bytes())
        build(local)


if __name__ == "__main__":
    main()
