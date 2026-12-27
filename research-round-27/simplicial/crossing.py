"""Auxiliary Nim at (u,1,P+y) with u adapted to P. Python 3.12."""
from critical import C as phase_start, T, solve
from density import auxiliary


def shift(u, y):
    upper = u+y+1
    if u % 2 or y % 2 or not u & y:
        return upper
    l = y & -y
    return upper-2-(0 if (u-2) & y else l)


def certificate(table):
    q = 128
    cases = 0
    for r in range(0, T, 256):
        for y in range(64):
            used = {y + table[u][r+y] for u in range(q)}
            assert len(used) == q
            missing = set(range(q+1)) - used
            assert len(missing) == y + (y == 0 or y % 2)
            cases += 1
            if y == 17:
                before = {y + table[u][r+y] for u in range(q//2)}
                print('phase', r, 'y', y, 'holes at 64 and 128',
                      len(set(range(q//2+1))-before), len(missing))
    print('certified normalized columns', cases, 'start', phase_start)


def direct(g):
    # No periodicity hypothesis. Apply the finite criterion whenever true.
    cases = checks = 0
    for r in range(3, 10):
        width = 1 << r
        for p in range(width, 1025, width):
            for k in range(1, r-1):
                c = 1 << k
                good = []
                for y in range(c):
                    seen = {g[u][p+y]-p for u in range(c)}
                    good.append(len(set(range(c+1))-seen) == y+(y == 0 or y % 2))
                    if good[y] and (y == 0 or y % 2 or good[y-1]):
                        cases += 1
                        for u in range(2*c, width):
                            assert g[u][p+y] == p+shift(u, y)
                            checks += 1
    print('finite certificates', cases, 'formula checks', checks)


def edge():
    pairs = 0
    p = 65536
    for y in range(64):
        for x in range(y+1):
            u = p-1-x
            ok = shift(u, y) >= p
            assert ok == (y != x+1 or y % 2 != 0)
            pairs += 1
    print('threshold pairs', pairs)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    certificate(solve())
    direct(auxiliary(1152))
    edge()
