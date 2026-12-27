"""Read the certified profiles from check_branch_relay.cpp. See BranchRelay.md."""
from collections import deque
from functools import cache
from itertools import permutations
import sys


INF = 10**7


def graph(k, first):
    """Path 0..k ending at p. Include q only for an opening U off this path."""
    n = k + 1 + int(first == 'other')
    adj = [[] for _ in range(n)]
    for i in range(1, n):
        j = i - 1 if i <= k else 0
        adj[i].append(j)
        adj[j].append(i)
    return adj


def local_moves(adj):
    """All operations on the path alone, independent of the attached tree."""
    for state in range(1 << len(adj)):
        row = [(state ^ 1, state & 1)]
        if state & 1:
            row.extend((state ^ 1 ^ (1 << i), 1) for i in adj[0])
        for b, row_b in enumerate(adj):
            if state & (1 << b):
                for a, c in permutations(row_b, 2):
                    if state & (1 << a) and not state & (1 << c):
                        row.append((state ^ (1 << a) ^ (1 << b) ^ (1 << c), 1))
        yield row


def distances(moves, start):
    todo = deque([start])
    values = [INF] * len(moves)
    values[start] = 0
    while todo:
        s = todo.popleft()
        for t, c in moves[s]:
            if values[t] > values[s] + c:
                values[t] = values[s] + c
                (todo.append if c else todo.appendleft)(t)
    assert max(values) < INF
    return values


def cross(adj, k, s, letter):
    """The attached tree controls y. p=k is joined to y by one edge."""
    p = 1 << k
    if letter == 'U' and not s & p:
        yield s | p
    if letter == 'L' and s & p:
        yield s ^ p
    if letter in 'CD' and s & p:
        if k == 0:  # L or U at the designated root, using y
            yield s ^ p
        for j in adj[k]:
            if bool(s & (1 << j)) == (letter == 'C'):
                yield s ^ p ^ (1 << j)


def share_cuts(w, j, a, b):
    """Insert the old play. Return the index of the first remaining letter."""
    if a == b:
        # Probe BEFORE or AFTER the intervening internal tree jumps.
        after = (j == 0 or w[j-1] == 'C')
        if a == after or (j < len(w) and a == (w[j] != 'C')):
            yield j
    elif j < len(w) and w[j] == ('C' if b else 'D'):
        yield j + 1


def payments(k, first, words, shared):
    adj = graph(k, first)
    full = (1 << len(adj)) - 1
    occupied = [s for s in range(full+1)
                if all(not (s >> u & s >> v & 1)
                       for u, row in enumerate(adj) for v in row)]
    local = list(local_moves(adj))
    close = [distances(local, i) for i in range(full+1)]
    cross_edges = {c: [(s, t) for s in range(full+1) for t in cross(adj, k, s, c)]
                   for c in 'CDUL'}

    @cache
    def route(start, w):
        if not w:
            return close[start]
        before = route(start, w[:-1])
        out = [INF] * (full+1)
        for s, t in cross_edges[w[-1]]:
            if before[s] < INF:
                for v, cost in enumerate(close[t]):
                    out[v] = min(out[v], before[s] + 1 + cost)
        return out

    after, a = full ^ 1, 1
    if first == 'other':
        after ^= 1 << (len(adj)-1)
    if first == 'path':
        if k:
            after ^= 2
        else:
            assert shared
            a = 0
    for s in occupied:
        for b in ((0, 1) if shared and not s & (1 << k) else (0,)):
            ends = [t for t in occupied if t & ~s == 0]

            def price(w, empty):
                # An occupied y is allowed only when it cannot conflict.
                # If shared and b=0, append D just in the occupied case.
                targets = [t for t in ends if shared or empty or not t & (1 << k)]
                options = [w, w+'D'] if shared and not b and not empty else [w]
                bound = -INF
                for variant in options:
                    best = INF
                    for j in range(len(variant)+1):
                        for start, initial_y, delta in [(full, 1, 0), (after, a, -1)]:
                            pre = route(full, variant[:j])[start]
                            rest = (share_cuts(variant, j, initial_y, b) if shared else [j])
                            for cut in rest:
                                tail = route(s, variant[cut:])
                                post = min(tail[t] for t in targets)
                                if pre < INF and post < INF:
                                    best = min(best, pre + post + delta)
                    bound = max(bound, best)
                if bound == INF:
                    return None
                return bound + w.count('C') - w.count('D') - 2*w.count('U')

            yield b, [price(w, e) for w in words for e in (False, True)]


def worst(profiles, charges, slots, missing):
    usable = [(i, c) for i, c in enumerate(charges) if c is not None]
    pairs = [(len(charges)+i, charges[u]+charges[v]) for i, (u, v) in enumerate(slots)
             if charges[u] is not None and charges[v] is not None]
    result = [INF, INF]
    for t, row in profiles:
        one = max((row[i]-c for i, c in usable if row[i] != missing), default=-INF)
        two = max(((row[i]-c+1)//2 for i, c in pairs if row[i] != missing), default=-INF)
        result[t] = min(result[t], max(one, two))
    assert all(-INF < a < INF for a in result)
    return tuple(result)


def run(stream):
    size, peg, missing, width, count = map(int, stream.readline().split())
    assert (size, peg, width, count) in [(1, 5, 16, 270), (6, 31, 19, 1048)]
    words = stream.readline().replace('-', '').split()
    words = [''] + words
    assert len(words) == width and max(map(len, words)) == 4
    line = list(map(int, stream.readline().split()))
    slots = list(zip(line[::2], line[1::2], strict=True))
    assert len(slots) == 6 and all(0 <= i < 2*width for i in line)
    profiles = []
    for raw in stream:
        t, *row = map(int, raw.split())
        assert t in [0, 1] and len(row) == 2*width + 6
        profiles.append((t, row))
    assert len(profiles) == count
    print('weights', size, peg, 'profiles', count)
    for shared in (False, True):
        for k in range(6):
            values, conditional = [], []
            for first in ['D', 'other'] + (['path'] if k or shared else []):
                for b, prices in payments(k, first, words, shared):
                    charges = [None if c is None else peg*c + (size+peg)*shared
                               for c in prices]
                    pair = worst(profiles, charges, slots, missing)
                    values.append(pair)
                    if shared and k == 0 and (first == 'D' or not b):
                        conditional.append(pair)
            lo = tuple(map(min, zip(*values)))
            print('shared' if shared else 'edge', k+int(shared), *lo)
            if conditional:
                good = tuple(map(min, zip(*conditional)))
                print('shared 1 D-or-vacant', *good)
                if peg == 5:
                    assert lo == (-6, -8) and good == (-4, -8)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    run(sys.stdin)
