"""Resolve the fixed points and real moving carriers from three_anchor_scan15.cpp."""

import argparse
from collections import Counter
from pathlib import Path

from audit_low_usefulness import BASE, LINES, OLD, OLD_SET, OLD_SIGNS, ON
from collinear_insert15 import imbalance, insert
from four_triples import cross, dot, sign
from mixed_axis_sweep15 import may_pass
from two_carrier_insert15 import two_carriers


def decode(words, points):
    if words[0] == "S":
        # Older paired-hub cross-check encodes a common line by a pair of indices.
        d, e, a, b, c, u, v, count, *tail = map(int, words[1:])
        line = cross(points[u], points[v])
        fixed = tuple(tuple(tail[i : i + 3]) for i in range(0, 3 * (2 - count), 3))
        return (d, e), (a, b, c), fixed, (line,) * count
    d, e, a, b, c, first, x, y, z, second, u, v, w = map(int, words)
    options = ((first, (x, y, z)), (second, (u, v, w)))
    return (
        (d, e),
        (a, b, c),
        tuple(p for moving, p in options if not moving),
        tuple(p for moving, p in options if moving),
    )


def replay(files, points):
    counts = Counter()
    profiles = {}

    def signs(p):
        if p not in profiles:
            profiles[p] = tuple(sign(dot(l, p)) for l in LINES)
        return profiles[p]

    for path in files:
        for row in path.read_text().splitlines():
            dead, anchors, fixed, carriers = decode(row.split(), points)
            if dead == (-1, -1):
                dead = ()
            extra = tuple(points[v] for v in anchors) + fixed
            n = len(carriers)
            counts["all", n] += 1
            if len(set(extra)) != len(extra) or OLD_SET.intersection(extra):
                continue
            extra_signs = tuple(signs(p) for p in extra)
            if any(
                abs(
                    BASE[i]
                    - sum(OLD_SIGNS[d][i] for d in dead)
                    + sum(s[i] for s in extra_signs)
                )
                + n
                < 2
                for i in range(len(LINES))
                if len(ON[i]) - sum(d in ON[i] for d in dead) >= 2
            ):
                continue
            counts["retained lines", n] += 1
            base = tuple(p for i, p in enumerate(OLD) if i not in dead) + extra
            if n == 0:
                witness = () if imbalance(base) >= 2 else None
            elif n == 1 or carriers[0] == carriers[1]:
                witness = insert(base, carriers[0], n, 2)
            elif not may_pass(base, carriers[0], 0, *carriers, minimum=2):
                continue
            else:
                counts["exact distinct carriers", n] += 1
                witness = two_carriers(base, *carriers, 2)
            if witness is not None:
                assert (
                    len(set(base + witness)) == 26 - len(dead)
                    and imbalance(base + witness) >= 2
                )
                print("feasible", dead, anchors, base + witness, flush=True)
                counts["feasible", n] += 1
    for (stage, n), count in sorted(counts.items()):
        print(stage, "free points", n, "templates", count)
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("points", type=Path)
    parser.add_argument("templates", nargs="+", type=Path)
    args = parser.parse_args()
    pts = [
        tuple(map(int, line.split())) for line in args.points.read_text().splitlines()
    ]
    assert tuple(pts[:21]) == OLD
    replay(args.templates, pts)
