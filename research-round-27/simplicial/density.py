"""Auxiliary Nim, missing witnesses, dyadic exceptions. Python 3.12."""
from itertools import product
from pathlib import Path
import runpy


def auxiliary(n):
    rows = [0]*n
    table = []
    for x in range(n):
        col = 0
        line = []
        for y in range(n):
            nim = 1 << (x ^ y)
            bad = col | rows[y] | nim
            bit = (bad+1) & ~bad
            col |= nim | bit
            rows[y] |= nim | bit
            line.append(bit.bit_length()-1)
        table.append(line)
    return table


def residue_test(g):
    tests = lifts = positive = 0
    for k in range(1, 8):
        m = 1 << k
        for x in range(m):
            for y in range(m):
                z = g[x+m][y+m]
                if g[x][y] < m:
                    assert z == g[x][y]
                else:
                    assert z >= 2*m
                lifts += 1
        for d in range(1, m):
            e = d.bit_length()-1
            possible = set(range(d))
            exact = set(range(d))
            for j in range(e, k):
                p = 1 << j
                for a in range(d//2, min(d, p)):
                    v = m-p+a
                    assert v not in possible
                    possible.add(v)
                    if g[p+a-d][p+a] >= 2*p:
                        exact.add(v)
            assert len(possible) == (1 << e)+(k-e)*((d+1)//2)
            if d % 2:
                assert len(exact) >= d+k-e
            for h in range(2*m):
                v = h+d
                assert (g[h][v] >= m) == (v % m in exact)
                tests += 1
            if d+1 < m:
                for h in (m, 2*m):
                    assert g[h][h+d] == d+1
                    assert g[d][h-1] == h+d
                    assert g[d][h-d-1] == h
                    positive += 1
            if k == 7 and d in (1, 4, 9, 17, 31):
                print('M', m, 'gap', d, 'exact', len(exact), 'envelope', len(possible))
    print('dyadic tests', tests, 'common bit lifts', lifts, 'positive rows', positive)


def paths(g):
    # Independent six-heap recurrence from round 26. If t is outside the
    # cutoff, its value cannot be inferred by this check.
    old = Path(__file__).resolve().parents[2] / 'research-round-26/simplicial/tail.py'
    code = runpy.run_path(str(old))
    complete, swap, width = code['complete'], code['SWAP'], code['W']
    state = [code['EMPTY']] * (width+2)
    exact = cert = path_count = yes = 0
    for h in range(128):
        left = [state[1][m] for m in swap]
        for d in range(width+1):
            up = state[d+1]
            q = complete(up, left)
            if 1 <= d <= 64:
                v = h+d
                for m in (5, 6):
                    if q[m]:
                        assert q[m].bit_length()-1 < g[h][v]
                        path_count += 1
                if h and h % (1 << ((d+1).bit_length())) == 0:
                    assert not q[5] and not q[6]
                    yes += 1
                if 2*h+d <= code['CAP']:
                    assert q[5] | q[6] | q[7]
                    exact += 1
                if q[5] | q[6] | q[7]:
                    t, f = code['observation'](q)
                    if f == -1:
                        assert t < g[h][v]
                        cert += 1
            left = [x | y for x, y in zip(left, q)]
            state[d] = [x | y for x, y in zip(up, q)]
    print('full triangles', exact, 'absence certificates', cert,
          'five-heap witnesses', path_count, 'no-path rows', yes)


def roots():
    total = 0
    for m in range(1, 5):
        for a in (1, 2, 4, -1):
            for other in product((-1, 0, 1), repeat=m):
                nu = (abs(a) & -abs(a)).bit_length()-1
                for k in range(nu+1, 8):
                    ell = (k-nu+m-1)//m
                    seen = [set() for _ in range(1 << k)]
                    for n in range(1 << k):
                        y = a
                        for b in other:
                            y = y*n+b
                        seen[y % (1 << k)].add(n % (1 << ell))
                    assert max(map(len, seen)) <= m
                    total += 1
    print('polynomial tests', total)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    table = auxiliary(384)
    residue_test(table)
    paths(table)
    roots()
