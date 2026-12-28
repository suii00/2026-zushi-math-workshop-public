"""Verify the two-square example without cutting into arms. Python 3.12."""

from heapq import heappop, heappush

N = 14
FULL = (1 << N) - 1
EDGES = [(0, 1), (1, 2), (2, 3)]
for i in (4, 9):
    EDGES += [(3, i), (i, i+1), (i+1, i+2), (i+2, i+3),
              (i+3, i+4), (i+4, i+1)]

ADJ = [set() for _ in range(N)]
for a, b in EDGES:
    ADJ[a].add(b)
    ADJ[b].add(a)
JUMPS = [(1 << a | 1 << b, 1 << c)
         for b in range(N) for a in ADJ[b] for c in ADJ[b] - {a}]


def moves(s):
    for before, after in JUMPS:
        if s & before == before and not s & after:
            yield s ^ before ^ after, 'O'
    if s & 1:
        yield s ^ 1, 'D'
        yield s ^ 3, 'U' if s & 2 else 'L'
    else:
        yield s ^ 1, 'C'
    if s & 2:
        yield s ^ 2, 'E'


ARCS = [list(moves(s)) for s in range(FULL + 1)]
GOALS = {s for s in range(FULL + 1)
         if all(not (s >> a & s >> b & 1) for a, b in EDGES)}


def restricted():
    # Each allowed step strictly decreases the number of pegs.
    cost, pegs = {}, {}
    for s in sorted(range(FULL + 1), key=int.bit_count):
        if s in GOALS:
            cost[s], pegs[s] = 0, s.bit_count()
        else:
            step = [z for z, k in ARCS[s] if k in "ODUE"]
            cost[s] = 1 + min(cost[z] for z in step)
            pegs[s] = max(pegs[z] for z in step)
    return cost[FULL], N - pegs[FULL]


def shortest(i, j, denominator):
    # Edge lengths i*(O+2U) + j*(O+2D+2L).
    fee = dict(O=i+j, C=0, D=2*j, L=2*j, U=2*i)
    d = [10**9] * (FULL + 1)
    d[FULL] = 0
    queue = [(0, FULL)]
    while queue:
        cost, s = heappop(queue)
        if cost != d[s]:
            continue
        for z, k in ARCS[s]:
            if k != 'E' and cost + fee[k] < d[z]:
                d[z] = cost + fee[k]
                heappush(queue, (d[z], z))
    return min(d[s] + (denominator - i - j) * (N - s.bit_count())
               for s in GOALS)


def lost(word):
    # Acyclic after adding the position in the prescribed root word.
    todo, seen, best = [(FULL, 0)], set(), 0
    while todo:
        s, r = todo.pop()
        if (s, r) in seen:
            continue
        seen.add((s, r))
        if s in GOALS and r == len(word):
            best = max(best, s.bit_count())
        for z, k in ARCS[s]:
            if k == 'O':
                todo.append((z, r))
            elif word.startswith(k, r):
                todo.append((z, r+1))
    return N - best


if __name__ == '__main__':
    alpha = max(s.bit_count() for s in GOALS)
    assert alpha == 8
    assert restricted() == (8, 9)
    assert shortest(1, 1, 2) == 16  # twice m
    assert shortest(2, 1, 6) == shortest(3, 1, 6) == 52
    words = {w: lost(w) for w in ('U', 'D', 'DLC', 'UCC', 'E')}
    assert words == dict(U=9, D=9, DLC=8, UCC=8, E=9)
    print('states', FULL+1, 'alpha', alpha, 'm = m0 = 8, lambda0 = 9')
    print('6 lambda = 52, losses', words)
