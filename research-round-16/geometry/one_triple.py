"""Exclude a cover of all hard old pivots by pair lines and at most one triple line."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-15/geometry"))
from generic15 import (POINTS, ROWS, crossing, feasible_shapes, old_lines_can_survive,
                       pivot_ranks, profiles)
from extend15 import line_scores


@lru_cache(None)
def five_pair_shapes(pair_lines, triple_line):
    """Record every feasible subset of occupied intersections of the six supports.

    Points outside these intersections can each supply at most one incidence.
    A subset passing that necessary test is returned even if the remaining
    free points could not actually complete the configuration.
    """
    lines = pair_lines + (triple_line,)
    crossings = {}
    for i, j in combinations(range(6), 2):
        point = crossing(lines[i], lines[j])
        if point is not None and point not in POINTS:
            crossings.setdefault(point, set()).update((i, j))
    nodes = sorted(crossings.items(), key=lambda node: -len(node[1]))
    candidates = []

    def visit(start, placed, missing):
        slots = 6 - len(placed)
        need = sum(missing)
        if need <= slots:
            candidates.append(placed)
        # Count one incidence per available slot, then the maximum extra
        # incidences from its possible placement at a remaining intersection.
        extra = sum(len(lines_here) - 1 for _, lines_here in nodes[start:start + slots])
        if not slots or slots + extra < need:
            return
        for ix in range(start, len(nodes)):
            point, lines_here = nodes[ix]
            if all(missing[j] > 0 for j in lines_here):
                deficit = tuple(d - (j in lines_here) for j, d in enumerate(missing))
                visit(ix + 1, placed + (point,), deficit)

    visit(0, (), (2, 2, 2, 2, 2, 3))
    return candidates


def triple_capacities(deleted, hard, active):
    result = {}
    for line, score in active:
        kept = [p for p in ROWS[line][0] if p not in deleted]
        pivots = hard & {kept[r] for r in pivot_ranks(len(kept), score, 3)}
        assert len(pivots) <= 2
        if pivots:
            result[line] = pivots
    return result


def main(record_witness=None):
    deletions = Counter()
    supports = Counter()
    placements = Counter()
    after_old_lines = Counter()
    fixed_obstructions = Counter()
    for deleted in combinations(range(21), 3):
        hard, pairs, active = profiles(deleted)
        h = len(hard)
        deletions[h] += 1
        assert h >= 12 and all(len(group) <= 2 for _, group in pairs)
        triples = triple_capacities(deleted, hard, active)
        if h > 14:
            continue
        # Six useful pair lines. A single triple can cover at most all the
        # hard pivots missed by these pairs. It may also be unnecessary.
        for selected in combinations([(i, s) for i, s in pairs if s], 6):
            chosen = tuple(i for i, _ in selected)
            left = hard - set().union(*(group for _, group in selected))
            if left and not any(left <= group and i not in chosen for i, group in triples.items()):
                continue
            supports[h, 6] += 1
            for fixed, moving_line in feasible_shapes(chosen):
                placements[h, 6] += 1
                if old_lines_can_survive(fixed, moving_line, active):
                    free = int(moving_line is not None)
                    after_old_lines[h, 6, free] += 1
                    fixed_set = [point for i, point in enumerate(POINTS) if i not in deleted] + list(fixed)
                    scores = line_scores(fixed_set)
                    witness = min(scores, key=lambda line: abs(scores[line]))
                    upper = abs(scores[witness]) + free
                    fixed_obstructions[free, upper] += 1
                    assert upper <= 2
                    if record_witness is not None:
                        record_witness(deleted, chosen, fixed, witness)
        # Five useful pair lines force five disjoint pairs of hard pivots, and
        # the two missing pivots determine the sixth support (three new points).
        if h != 12:
            continue
        for selected in combinations([(i, s) for i, s in pairs if len(s) == 2], 5):
            chosen = tuple(i for i, _ in selected)
            left = hard - set().union(*(group for _, group in selected))
            if len(left) != 2:
                continue
            for i, group in triples.items():
                if group != left or i in chosen:
                    continue
                supports[h, 5] += 1
                for fixed in five_pair_shapes(chosen, i):
                    placements[h, 5] += 1
                    assert len(fixed) == 6
                    assert not old_lines_can_survive(fixed, None, active)
    print("three deletions, by hard-pivot count:", sorted(deletions.items()))
    print("(hard pivots, useful pair lines), support choices:", sorted(supports.items()))
    print("(hard pivots, useful pair lines), fixed or parameterized placements:", sorted(placements.items()))
    print("(hard pivots, useful pair lines, moving points), after old lines:", sorted(after_old_lines.items()))
    print("(moving points, upper bound from the best fixed line):", sorted(fixed_obstructions.items()))
    assert sum(deletions.values()) == 1330
    assert supports == {(12, 5): 3765, (12, 6): 55403, (14, 6): 306}
    assert placements == {(12, 5): 477, (12, 6): 71341, (14, 6): 384}
    assert after_old_lines == {(12, 6, 0): 7, (12, 6, 1): 48}
    print("surviving configurations covered with at most one useful triple line: 0")


if __name__ == "__main__":
    main()
