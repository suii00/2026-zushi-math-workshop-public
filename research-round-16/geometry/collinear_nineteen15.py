"""Five collinear additions with nineteen retained Table 3 points."""

import argparse
from collections import Counter
from itertools import combinations

from audit_low_usefulness import (BASE, LINES, OLD, OLD_SET, OLD_SIGNS, ON, RICH,
                                  bits, cross, meet, population, side)
from collinear_insert15 import insert
from rotating_extension import rotate


def deletion_orbits():
    turn = tuple(OLD.index(rotate(p)) for p in OLD)
    for dead in combinations(range(len(OLD)), 2):
        second = tuple(sorted(turn[i] for i in dead))
        third = tuple(sorted(turn[i] for i in second))
        if dead == min(dead, second, third):
            yield dead


def smallest_off(score, new):
    outside = 5-new
    return min((abs(score+2*i-outside) for i in range(outside+1)
                if abs(score+2*i-outside) >= 2), default=24)


def pivot_profile(dead):
    hard = ((1 << len(OLD))-1) ^ bits(dead)
    rows = {}
    for i in RICH:
        order = tuple(p for p in ON[i] if p not in dead)
        score = BASE[i] - sum(OLD_SIGNS[j][i] for j in dead)
        rows[i] = order, score
        bound = smallest_off(score, 0)
        hard &= ~bits(p for j, p in enumerate(order) if abs(2*j+1-len(order)) > bound)

    eligible = set()
    for i, (order, score) in rows.items():
        bound = smallest_off(score, 1)
        for rank in range(len(order)+1):
            old = sum(hard & (1 << p) != 0 and abs(2*(j+(j >= rank))-len(order)) > bound
                      for j, p in enumerate(order))
            fresh = abs(2*rank-len(order)) > bound
            assert old <= 2-int(fresh)
            if old or fresh:
                eligible.add(i)
    return hard, eligible


def needed_rich(axis, old, hard):
    axial = tuple(i for i, p in enumerate(OLD) if p in old and not side(axis, p))
    assert len(axial) <= 1
    score = abs(sum(side(axis, p) for p in old))
    if score < 2:
        return 24
    number = 5+len(axial)
    tails = {i for i in range(number) if abs(2*i+1-number) > score}
    if not axial:
        return (population(hard)+5-len(tails)+1)//2
    minimum = 24
    for rank in range(number):
        old_pivot = (rank in tails) and bool(hard & (1 << axial[0]))
        fresh = len(tails) - (rank in tails)
        minimum = min(minimum, (population(hard)-old_pivot+5-fresh+1)//2)
    return minimum


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-original", action="store_true", help="retain all 21 original points")
    args = parser.parse_args()
    hubs = {p for i, j in combinations(RICH, 2) if (p := meet(LINES[i], LINES[j])) is not None}
    assert Counter(sum(not side(LINES[i], p) for i in RICH) for p in hubs) == {2: 75, 3: 1}
    hub_axes = {cross(p, q) for p, q in combinations(sorted(hubs), 2)}
    one_old_axes = tuple({cross(p, q) for q in hubs} for p in OLD)
    counters = Counter()
    for dead in ([()] if args.all_original else deletion_orbits()):
        old = tuple(p for i, p in enumerate(OLD) if i not in dead)
        hard, rich = pivot_profile(dead)
        counters["deletions", population(hard)] += 1
        axes = {axis: 2 for i, axis in enumerate(LINES) if sum(j not in dead for j in ON[i]) >= 2}
        for source, s in ((hub_axes, 0), (set().union(*(one_old_axes[i] for i in range(len(OLD)) if i not in dead)), 1)):
            for axis in source:
                if sum(not side(axis, p) for p in old) != s:
                    continue
                need = needed_rich(axis, old, hard)
                assert need >= (8 if s == 0 else 6)
                hits = Counter(p for i in rich if (p := meet(axis, LINES[i])) is not None)
                if sum(sorted(hits.values(), reverse=True)[:5]) >= need:
                    axes[axis] = s
        for axis, support in axes.items():
            counters["carrier candidates", support] += 1
            extra = insert(old, axis, 5, 2)
            if extra is not None:
                print("candidate insertion", dead, axis, extra, "original collisions", set(extra) & OLD_SET,
                      flush=True)
                raise AssertionError("potential witness")
    assert sum(v for (kind, _), v in counters.items() if kind == "deletions") == (1 if args.all_original else 70)
    print(sorted(counters.items()))
    print("successful insertions 0")


if __name__ == "__main__":
    main()
