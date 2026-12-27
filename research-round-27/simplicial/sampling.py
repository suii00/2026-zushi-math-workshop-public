"""CN(6,2) residue classes and polynomial examples. Python 3.12."""
from pathlib import Path
import runpy

from density import auxiliary


def progression(g):
    old = Path(__file__).resolve().parents[2] / 'research-round-26/simplicial/tail.py'
    code = runpy.run_path(str(old))
    complete, swap, width = code['complete'], code['SWAP'], code['W']
    state = [code['EMPTY']]*(width+2)
    first = second = binary = 0
    for h in range(512):
        left = [state[1][m] for m in swap]
        for d in range(width+1):
            up = state[d+1]
            q = complete(up, left)
            if 1 <= d <= 60:
                v = h+d
                if h % (1 << (d+3).bit_length()) == 1:
                    assert not (q[5] or q[6])
                    assert g[h][v] == d+3
                    if h > 1:
                        assert g[d][h-1] == g[d+1][h-2] == v
                    first += 1
                if h > 2 and (h-2) % (1 << (d+5).bit_length()) == 0:
                    assert not (q[5] or q[6])
                    assert g[h][v] == (d+1 if d % 4 == 0 else d+5)
                    second += 1
                r = h & -h
                if (r >= 2 and d % (2*r) <= r-2 and
                        (h-r) % (1 << (d+r+1).bit_length()) == 0):
                    i = d-r-1 if d % (2*r) == 0 else d+r-1
                    assert not (q[5] or q[6])
                    assert g[h][v] == d+1
                    assert g[d][h-1] == v
                    assert g[h-r+i][h] == d
                    binary += 1
            left = [x | y for x, y in zip(left, q)]
            state[d] = [x | y for x, y in zip(up, q)]
    print('classes 1, 2 and binary', first, second, binary)


def powers():
    total = 0
    for r in range(2, 11):
        m = 1 << (r+2)
        for n in range(m):
            assert pow(n, 1 << r, m) == n % 2
            total += 1
    print('perfect powers', total)


def sample_tails(g):
    # For d=1 the singular centers are -1 and -1-2^j.
    # At p(n)=n^m-1, m even, count via residues first, then via divisibility.
    tested = 0
    for k in range(1, 10):
        q = 1 << k
        bad = {q-1} | {q-1-(1 << j) for j in range(k)}
        assert bad == {h for h in range(q) if g[h][h+1] >= q}
        for m in (2, 4, 6):
            for n in range(q):
                h = (pow(n, m, q)-1) % q
                valuation = k if n == 0 else (n & -n).bit_length()-1
                assert (h in bad) == (m * valuation >= k-1)
                tested += 1
    print('power tails', tested)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    table = auxiliary(576)
    progression(table)
    powers()
    sample_tails(table)
