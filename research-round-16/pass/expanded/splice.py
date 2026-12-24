"""Combine audited finite suffix counts with periodic-strip counts in the same fibers."""
import argparse
import csv
from pathlib import Path
from struct import Struct


def records(path, fmt):
    record = Struct(fmt)
    with path.open("rb") as data:
        while chunk := data.read(65536 * record.size):
            yield from record.iter_unpack(chunk)


def combine(table, base, deep):
    with table.open() as src:
        rows = list(csv.DictReader(src, delimiter="\t"))
    targets = {(int(r["lo64"]), int(r["hi9"])): int(r["count"]) for r in rows}
    assert len(targets) == len(rows) and all(0 < count for count in targets.values())
    assert all(0 <= lo < 1 << 64 and 0 <= hi < 512 for lo,hi in targets)
    finite = {key: [0] * 6 for key in targets}
    totals = [0] * 6
    for lo, packed in records(base, "<QQ"):
        key = lo, packed >> 48
        totals[0] += 1
        if key in finite:
            assert finite[key][0] == 0
            finite[key][0] = 1
    for depth in range(3, 8):
        for lo, hi, increment in records(deep / f"d{depth}" / "base-increments.bin", "<QQQ"):
            assert increment > 0 and hi < 512
            totals[depth - 2] += increment
            key = lo, hi
            if key in finite:
                assert finite[key][depth - 2] == 0
                finite[key][depth - 2] = increment
    # Each audited prefix at greater depth lies in the width-2 census domain.
    assert all(v[0] or not any(v) for v in finite.values())
    print("finite contributions by depth", *totals, "total", sum(totals))
    print("lo64 hi9 depths_2_to_7 periodic_bound net_gain")
    gain = 0
    for key, count in sorted(targets.items()):
        improvement = max(0, count - sum(finite[key]))
        print(*key, *finite[key], count, improvement)
        gain += improvement
    print("short keys", len(targets), "finite counts in those fibers",
          sum(sum(v) for v in finite.values()), "sum of periodic bounds", sum(targets.values()))
    print("net gain", gain, "combined lower bound", sum(totals) + gain)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("table", "base", "deep"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    combine(args.table, args.base, args.deep)
