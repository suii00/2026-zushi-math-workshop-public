"""Auxiliary Nim near a binary boundary and CN(6,2) holes. Python 3.12."""
from pathlib import Path
import runpy

from density import auxiliary


def stern(n):
    if n < 2:
        return n
    return stern(n//2) + (stern(n//2+1) if n % 2 else 0)


def envelope(d, k):
    e = d.bit_length()-1
    beta = (d+1)//2-(d % 4 == 0)
    return (d+(k-e)*stern(d)-stern(d-(1 << e)), (1 << e)+(k-e)*beta)


def centers(d, k):
    # h modulo 2^k rather than v. Do not filter using any computed g.
    m = 1 << k
    allowed = set(range(m-d, m))
    for j in range(d.bit_length()-1, k):
        p = 1 << j
        for y in range(d//2+(d % 4 == 0), min(d, p)):
            h = m-p+y-d
            assert 0 <= h < m and h not in allowed
            allowed.add(h)
    assert len(allowed) == envelope(d, k)[1]
    if k >= d >= 2:
        allowed = {h for h in allowed if (h+1) % (1 << d)}
        assert len(allowed) == envelope(d, k)[1]-(k-d+1)
    return allowed


def boundaries(g):
    assert g[6][12] == 17
    central = counts = anti = 0
    for j in range(9):
        p = 1 << j
        n = [0]*(2*p)
        for x in range(p):
            a = p-1-x
            for y in range(p):
                b = p+y
                # Directly generate every option removing the middle heap.
                good = ({a ^ i for i in range(b+1)} |
                        {b ^ i for i in range(a+1)}) == set(range(2*p))
                assert good == (x & y == x)
                if good:
                    assert g[a][b] >= 2*p
                    n[x+y+1] += 1
                if y % 2 == 0 and y == x+1:
                    assert g[a][b] < 2*p
                central += 1
        assert n == [stern(i)-stern(max(i-p, 0)) for i in range(2*p)]
        for x in range(1, p):
            for y in range(1, p+1-x):
                r = x+y
                assert g[p-1-x][p-1-y] <= 2*p-1-r-j+(r-1).bit_length()
                anti += 1
        m = 2*p
        for d in range(1, m):
            low, high = envelope(d, j+1)
            actual = sum(g[h][h+d] >= m for h in range(m))
            assert low <= actual <= high
            centers(d, j+1)
            counts += 1
            if m == 512 and d in (1, 3, 4, 5, 8, 11, 17, 31):
                print('gap', d, 'lower/actual/upper', low, actual, high)
    print('central XOR tests', central, 'dyadic counts', counts, 'diagonal tests', anti)


def six():
    old = Path(__file__).resolve().parents[2] / 'research-round-26/simplicial/tail.py'
    code = runpy.run_path(str(old))
    complete, swap, width = code['complete'], code['SWAP'], code['W']
    state = [code['EMPTY']]*(width+2)
    tests = 0
    for h in range(256):
        left = [state[1][m] for m in swap]
        for d in range(width+1):
            up = state[d+1]
            q = complete(up, left)
            if 1 <= d <= 64 and q[5] | q[6] | q[7]:
                t, f = code['observation'](q)
                if f == -1:
                    for k in range(d.bit_length(), (t+1).bit_length()):
                        assert h % (1 << k) in centers(d, k)
                        tests += 1
            left = [x | y for x, y in zip(left, q)]
            state[d] = [x | y for x, y in zip(up, q)]
    print('six-heap nontrivial inclusions', tests)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    boundaries(auxiliary(1024))
    six()
