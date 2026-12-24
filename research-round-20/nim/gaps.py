"""Finish the four Gale Nim tails left open in round 19."""
from math import lcm
from pathlib import Path
from sys import path

path.insert(0, str(Path(__file__).resolve().parents[2] / 'research-round-19' / 'gale'))
from short_gaps import bounded_slice, fixed_row


def replay(a, b, row):
    """Check the predicted infinite word by ordinary mex without a moving band."""
    parents = [fixed_row(i, b) for i in range(a)]
    parents.extend(fixed_row(min(a, j), max(a, j)) for j in range(b))
    family = parents + [row]
    step = lcm(*(len(r.cycle) for r in family))
    start = max(len(r.prefix) for r in family)
    used = set()
    first = 0
    for c in range(start + 2 * step + 1):
        if c == start + step:
            snapshot = first - c, {d - c for d in used if d >= first}
        if c == start + 2 * step:
            assert snapshot == (first - c, {d - c for d in used if d >= first})
            return c
        forbidden = {r.value(c) for r in parents}
        d = first
        while d in used or d in forbidden:
            d += 1
        assert row.value(c) == d
        used.add(d)
        while first in used:
            first += 1


def check(a, k, bound):
    rows = [fixed_row(min(a,b), max(a,b)) for b in range(bound+1)]
    answer, density = bounded_slice(rows, k)
    assert density == 1
    maximum, prefix, cycle, witness = answer
    assert maximum == bound
    start, period = len(prefix), len(cycle)
    assert start > 0 and prefix[-1] != cycle[-1]
    for step in range(1, period):
        if period % step == 0:
            assert cycle[step:] + cycle[:step] != cycle
    attained = [(i + start) % period for i,v in enumerate(cycle) if v == bound]
    assert witness % period in attained
    before = [b for b, row in enumerate(rows) if row.value(start-1) == start-1+k]
    print(f'a={a} k={k}: M={bound} start={start} period={period}')
    print(f'  residues attaining M: {sorted(attained)}')
    print(f'  at c={start-1}: {before[0] if before else ">" + str(bound)}'
          f' vs cyclic extension {cycle[-1]}')


if __name__ == '__main__':
    cells = 0
    for b in range(1, 37):
        for a in range(1, min(7,b)+1):
            cells += replay(a,b,fixed_row(a,b))
    print('ordinary mex checks with translated unused-set snapshots:', cells)
    for item in [(3,6,34), (4,6,36), (6,6,34), (7,3,32)]:
        check(*item)
