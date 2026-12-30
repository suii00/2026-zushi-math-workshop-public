"""第33巡の主要表と依存公理を照合する。範囲と省いた計算は Verify.md 参照。"""
import argparse
import difflib
from pathlib import Path
import re
import subprocess
import sys

BASE = Path(__file__).resolve().parent
# 固定したプログラムのみを実行し、本文からは期待出力だけを読む。
# 部分照合のスライスは Center の閉性、Short の小盤と母関数。
REPORTS = {
    "board": [
        ("pairs/Center", "center", slice(4)),
        ("branches/Triple", "triple", slice(None)),
        ("branches/Transport", "transport", slice(None)),
        ("branches/ShortPorts", "port_cycles", slice(None)),
        ("counter/Short", "short_small", slice(12)),
    ],
    "price": [
        ("counts/Gap", "gap", slice(None)),
        ("pairs/Network", "network", slice(None)),
        ("counts/PriceCut", "price_cut", slice(None)),
        ("pairs/Hub", "hub", slice(None)),
    ],
    "grammar": [
        ("grammar/Blocks", "blocks", slice(None)),
        ("counts/General", "general", slice(None)),
        ("counts/PrimeCycle", "prime_cycle", slice(None)),
        ("counts/Ratio", "ratio", slice(None)),
        ("counts/Joint", "joint", slice(None)),
        ("counts/Factor", "factor", slice(None)),
        ("counts/Delta", "delta", slice(None)),
        ("counts/Alphabet", "alphabet", slice(None)),
    ],
}
LEAN = {"Barrier": "surplus bound", "Near": "gap ratios", "Center": "gap_sum scores bound"}


def run(command, cwd):
    return subprocess.run(command, cwd=cwd, text=True, check=True,
                          stdout=subprocess.PIPE).stdout.splitlines()


def match(name, expected, actual):
    if not expected or expected != actual:
        diff = difflib.unified_diff(expected, actual, name, "stdout", lineterm="")
        raise ValueError("\n".join(diff) or f"no rows in {name}")
    print(name, len(expected), "lines", flush=True)


def partitions(rows):
    # 大きい盤の探索を再実行せず、剰余ごとの分担と根付き木数・集計を照合。
    rooted = list(map(int, rows[11].split()[1:]))
    assert len(rooted) == 21
    totals = {19: (5911556, 19298150549), 21: (36503832, 67798689491)}
    lines = iter(rows[12:])
    for n in [*range(2, 8), 17, 18, 19, 21]:
        parts = 8 if n in totals else 1
        trees = intervals = states = 0
        for k in range(parts):
            size, part, *counts = next(lines).split()
            total, used, visited, depth, tries, seen = map(int, counts)
            assert (size, part) == (str(n), f"{k}/{parts}")
            assert total == rooted[n - 1] and used == len(range(k, total, parts))
            assert visited >= used and 0 <= depth <= n * (n - 1) // 2
            assert tries > 0 and seen > 0
            trees += used
            intervals += visited
            states += seen
        assert trees == rooted[n - 1]
        if n in totals:
            assert (intervals, states) == totals[n]
            print("recorded", n, trees, intervals, states)
    assert next(lines, None) is None


def tables(group):
    for title, name, section in REPORTS[group]:
        doc = BASE / (title + ".md")
        text = doc.read_text(encoding="utf-8")
        block, = re.findall(r"^~~~text\n(.*?)^~~~$", text, re.M | re.S)
        rows = block.splitlines()
        actual = run([sys.executable, "-B", doc.parent / f"check_{name}.py"], BASE.parent)
        match(title, rows[section], actual)
        if title == "counter/Short":
            partitions(rows)


def lean():
    cwd = BASE.parent / "lean/edge-loss"
    cmd = ["lake", "env", "lean"]
    version = run([*cmd, "--version"], cwd)
    assert "version 4.37.0-rc1" in version[0], version
    for stem, names in LEAN.items():
        source = BASE / "pairs" / (stem + ".lean")
        actual = run([*cmd, "-DwarningAsError=true", source], cwd)
        expected = [f"'{stem}.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    for name in names.split()]
        match(source.name, expected, actual)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("groups", nargs="*", help="board price grammar lean")
    args = parser.parse_args()
    if not __debug__ or sys.version_info[:2] != (3, 12):
        parser.error("Python 3.12 with assertions required")
    allowed = [*REPORTS, "lean"]
    groups = list(dict.fromkeys(args.groups)) or allowed
    if any(group not in allowed for group in groups):
        parser.error("unknown group")
    for group in groups:
        if group == "lean":
            lean()
        else:
            tables(group)
    print("OK", *groups)


if __name__ == "__main__":
    main()
