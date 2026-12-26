"""Independently check the rank-four cut/loop core representatives on stdin.

Input rows: core ID, order, root vertex, then the unordered edges as 10*i+j.
Loops count twice on the diagonal. No imports from the generator.
"""
from collections import Counter, defaultdict
from itertools import permutations, product
import sys


def matrices(n):
    """Assign every upper-triangular multiplicity, including loops."""
    A = [[0] * n for _ in range(n)]
    cells = [(i, j) for i in range(n) for j in range(i, n)]

    def fill(t, left):
        if t == len(cells):
            if not left:
                yield A
            return
        i, j = cells[t]
        if sum(max(0, 3 - sum(row)) for row in A[i:]) > 2 * left:
            return
        for m in range(left + 1):
            A[i][j] = A[j][i] = 2*m if i == j else m
            if j != n-1 or sum(A[i]) >= 3:
                yield from fill(t+1, left-m)
        A[i][j] = A[j][i] = 0

    yield from fill(0, n+3)


def connected(A, omit=None):
    vertices = set(range(len(A))) - {omit}
    reached = {min(vertices)}
    while True:
        new = reached | {j for i in reached for j in vertices if A[i][j]}
        if new == reached:
            return reached == vertices
        reached = new


def key(A, root=None):
    """Order by invariant colors, then minimize over permutations within colors."""
    groups = defaultdict(list)
    for i, row in enumerate(A):
        groups[i == root, row[i], tuple(sorted(row))].append(i)
    orders = product(*(permutations(groups[c]) for c in sorted(groups)))
    # For a rooted graph the last vertex always carries the mark.
    def encode(order):
        p = sum(order, ())
        return bytes(A[i][j] for i in p for j in p)

    return min(map(encode, orders))


def placements(A):
    n = len(A)
    for i in range(n):
        yield key(A, i), 'vertex'
        for j in range(i, n):
            if not A[i][j]:
                continue
            B = [row + [0] for row in A] + [[0] * (n+1)]
            B[i][j] -= 1
            B[j][i] -= 1
            for v in (i, j):
                B[n][v] += 1
                B[v][n] += 1
            yield key(B, n), 'loop' if i == j else 'edge'


def catalogue():
    cores, old, expected = set(), set(), {}
    for n in range(1, 7):
        for A in matrices(n):
            if not connected(A):
                continue
            core = key(A)
            if core in cores or core in old:
                continue
            if all(not A[i][i] for i in range(n)) and all(
                    connected(A, i) for i in range(n)):
                old.add(core)
                continue
            cores.add(core)
            for k, kind in placements(A):
                record = (core, kind)
                assert expected.setdefault(k, record) == record
    assert (len(old), len(cores)) == (17, 94)
    return expected


def audit(lines):
    expected = catalogue()
    labels, counts = {}, defaultdict(Counter)
    for line_no, line in enumerate(lines, 1):
        number, v, r, *edges = map(int, line.split())
        assert 1 <= number <= 94 and 1 <= v <= 7 and 0 <= r < v, line_no
        assert len(edges) == v+3, line_no
        A = [[0] * v for _ in range(v)]
        for e in edges:
            i, j = divmod(e, 10)
            assert 0 <= i < v and j < v, line_no
            A[i][j] += 1
            A[j][i] += 1
        k = key(A, r)
        assert k in expected, ('unexpected or duplicate root', line_no)
        core, kind = expected.pop(k)
        assert labels.setdefault(number, core) == core, ('mixed cores', line_no)
        n = v - (kind != 'vertex')
        counts[n][kind] += 1
        counts[n]['patterns'] += 1 << len(edges)
    assert not expected, ('missing roots', len(expected))
    assert len(labels) == len(set(labels.values())) == 94
    sizes = Counter(len(k) for k in labels.values())
    print('order cores vertex edge loop roots patterns')
    for n, c in sorted(counts.items()):
        print(n, sizes[n*n], c['vertex'], c['edge'], c['loop'],
              c['vertex']+c['edge']+c['loop'], c['patterns'])
    total = sum(counts.values(), Counter())
    roots = total['vertex'] + total['edge'] + total['loop']
    assert (roots, total['patterns']) == (685, 226416)
    print('total', len(labels), total['vertex'], total['edge'], total['loop'],
          roots, total['patterns'])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    audit(sys.stdin)
