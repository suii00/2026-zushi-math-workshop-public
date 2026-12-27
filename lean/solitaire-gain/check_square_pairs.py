"""Independent list of required graphs; replay a jump certificate on each."""
from itertools import combinations, permutations
import sys


def edge(x, y):
    return tuple(sorted((x, y)))


def required(k, a, b):
    x, y = k, k+1
    fixed = {edge(x, a), edge(a, b), edge(b, y), edge(x, y)}
    inside = set(range(2, k))
    u, v = k+3, k+4

    def links(p, targets, z):
        for i in targets:
            yield {edge(i, p)}
            if i < k:
                yield {edge(i, z), edge(p, z)}

    if b == 1:  # both square vertices are outside D
        for i in (0, 1):
            for extra in links(i, inside, u):
                yield fixed | extra
        for j in (x, y):
            for i in inside:
                yield fixed | {edge(i, j)}
    elif a == 0:
        for extra in links(1, inside | {x, y, 0}, u):
            yield fixed | extra
    else:
        for i, j in permutations((0, 1)):
            for e1 in links(i, inside | {x, y}, u):
                touched = len(e1) == 2
                used = {u} if touched else set()
                for e2 in links(j, inside | {x, y, i} | used, v if touched else u):
                    yield fixed | e1 | e2


def replay(k, start, edges, moves, extra):
    assert k <= start <= k+1 and len(moves) == k-1
    s = set(range(k)) | {start}
    pool = list(range(k+5, k+5+extra))
    s.update(pool)
    inside = set(range(2, k)) | set(pool)
    occupied = None
    special = k+2
    records = {}
    extended = False

    def jump(i, j, t):
        nonlocal occupied, extended
        if j == special or i == special:
            assert occupied in s
            if i == special:
                extended = True
                i = occupied
            else:
                j = occupied
            occupied = None
        if t == special:
            assert occupied is None
            t = occupied = -1-len(records)
            records[t] = set()
        assert len({i, j, t}) == 3 and {i, j} <= s and t not in s
        for r, w in (edge(i, j), edge(j, t)):
            if r < 0:
                assert w in inside
                records[r].add(w)
            else:
                assert (r, w) in edges
        s.remove(i)
        s.remove(j)
        s.add(t)

    for i, j, t in moves:
        if i == special:
            while pool:
                jump(i, pool.pop(), i)
        jump(i, j, t)
    if occupied is not None:
        while pool:
            jump(special, pool.pop(), special)
    assert len(s) == 2
    p, q = sorted(s)
    if p < 0:
        assert q in inside
        records[p].add(q)
        extended = True
    else:
        assert (p, q) in edges
    assert all(1 <= len(contacts) <= 2 for contacts in records.values())
    assert k < 9 or extended


def verify():
    found = set()
    count = checked = missing = 0
    for line in sys.stdin:
        if not line.startswith("path "):
            continue
        k, a, b, start, *row = map(int, line.split()[1:])
        vertices = sorted(set(range(k+5))-{k+2})
        edges = set()
        for i, v in zip(vertices, row):
            for j in vertices:
                if v >> j & 1:
                    edges.add(edge(i, j))
        jumps = row[k+4:]
        assert len(jumps) == 3*(k-1)
        moves = list(zip(jumps[::3], jumps[1::3], jumps[2::3]))
        for extra in ((0, 1, 2, 21) if k == 9 else (0,)):
            replay(k, start, edges, moves, extra)
            checked += 1
        found.add((k, a, b, frozenset(edges)))
        count += 1
    wanted = 0
    for k in range(6, 10):
        for a, b in ((2, 3), (0, 2), (0, 1)):
            for graph in required(k, a, b):
                wanted += 1
                if (k, a, b, frozenset(graph)) in found:
                    continue
                missing += 1
                assert (a, b) == (2, 3)
                for e in combinations(range(k), 2):
                    if e != (a, b):
                        assert (k, a, b, frozenset(graph | {e})) in found
    print('printed, distinct, replays', count, len(found), checked)
    print('required, needing an edge', wanted, missing)


if __name__ == '__main__':
    verify()
