"""Phase 1A: 3-arm symmetric 4-column extension inside the 1024 Pass-Nim table."""
from collections import defaultdict
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-7/pass"))
from groups import pass_table, representatives


def rect_arms_1024(table):
    """Return 4-column profile masks for all (a,b,c) < 128 with at least two coords < 64."""
    result = {}
    # Arm 0: a, b < 64, c < 128 -> 16a+u < 1024, 16b+v < 1024
    for a16 in range(1024):
        a = a16 >> 4
        u = a16 & 15
        row = table[a16]
        for b16 in range(1024):
            c16 = row[b16]
            if c16 >= 2048:
                continue
            b = b16 >> 4
            v = b16 & 15
            c = c16 >> 4
            k = c16 & 15
            q = (a * 256 + b) * 256 + c
            pos = ((15 - u) * 16 + (15 - v)) * 16 + k
            result[q] = result.get(q, 0) | (1 << pos)

    # Arm 1: a < 64, b in [64, 128), c < 64 -> 16a+u < 1024, 16c+k < 1024
    for a16 in range(1024):
        a = a16 >> 4
        u = a16 & 15
        row = table[a16]
        for c16 in range(1024):
            b16 = row[c16]
            if b16 < 1024 or b16 >= 2048:
                continue
            b = b16 >> 4
            v = b16 & 15
            c = c16 >> 4
            k = c16 & 15
            q = (a * 256 + b) * 256 + c
            pos = ((15 - u) * 16 + (15 - v)) * 16 + k
            result[q] = result.get(q, 0) | (1 << pos)

    # Arm 2: a in [64, 128), b < 64, c < 64 -> 16b+v < 1024, 16c+k < 1024
    for b16 in range(1024):
        b = b16 >> 4
        v = b16 & 15
        row = table[b16]
        for c16 in range(1024):
            a16 = row[c16]
            if a16 < 1024 or a16 >= 2048:
                continue
            a = a16 >> 4
            u = a16 & 15
            c = c16 >> 4
            k = c16 & 15
            q = (a * 256 + b) * 256 + c
            pos = ((15 - u) * 16 + (15 - v)) * 16 + k
            result[q] = result.get(q, 0) | (1 << pos)

    return result


def short_sigs(table, r):
    result = {}
    cap = 128 * r
    for a in range(cap):
        row = table[a]
        for b in range(cap):
            c = row[b]
            if c >= cap:
                continue
            q = ((a // r) * 256 + (b // r)) * 256 + (c // r)
            pos = (r * r - 1 - (a % r) * r - (b % r)) * r + (c % r)
            result[q] = result.get(q, 0) | (1 << pos)
    return result


def main():
    table = pass_table(1024)
    # Sanity check symmetry on small box first: (a,b,c) < 32
    for a in range(32):
        for b in range(32):
            for c in range(32):
                assert (table[a][b] == c) == (table[a][c] == b) == (table[b][c] == a)

    old, split = representatives(table)
    lookup = {(s, t): i for i, (s, t, _) in enumerate(old)}
    split = set(split)

    sig = [short_sigs(table, 1 << d) for d in range(4)]
    sig4 = rect_arms_1024(table)

    # First verify arm 0 alone reproduces 140213
    v_arm0 = defaultdict(dict)
    v_all = defaultdict(dict)
    for a in range(128):
        for b in range(128):
            for c in range(128):
                if (a >= 64) + (b >= 64) + (c >= 64) > 1:
                    continue
                q = (a * 256 + b) * 256 + c
                short = sig[0].get(q, 0) + 2 * sig[1].get(q, 0) + 512 * sig[2].get(q, 0)
                l3 = sig[3].get(q, 0) if short in split else 0
                key = lookup[short, l3]
                val4 = sig4.get(q, 0)
                v_all[key].setdefault(val4, q)
                if a < 64 and b < 64:
                    v_arm0[key].setdefault(val4, q)

    d0 = sum(len(xs) - 1 for xs in v_arm0.values())
    dall = sum(len(xs) - 1 for xs in v_all.values())
    print(f"arm0: split={sum(len(xs)>1 for xs in v_arm0.values())} add={d0} bound={len(old)+d0}")
    print(f"3-arm: split={sum(len(xs)>1 for xs in v_all.values())} add={dall} bound={len(old)+dall}")

    out = Path(__file__).with_name("three_arms_1024.tsv")
    with out.open("w") as f:
        for k, vs in sorted(v_all.items()):
            if len(vs) > 1:
                for val4, q in sorted(vs.items()):
                    print(k, q, sep="\t", file=f)


if __name__ == "__main__":
    main()
