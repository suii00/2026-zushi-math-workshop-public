"""Check two forbidden congruence classes for each odd height >= 5."""
from functools import cache
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]
                       / "research-round-26" / "simplicial"))
import tail
from residues import grundy


def check_three():
    n = 1024
    g = grundy(n)
    embedded = low = 0
    # The small numeric check uses the minimal local hypotheses on the
    # smaller odd rows instead of any uniform transient estimate.
    for p in (4, 8, 16, 32, 64, 128, 256, 512):
        for a in range(0, n, p):
            x = a+p-2
            for b in range(0, n, p):
                if a & b:
                    continue
                good = True
                for r in range(p):
                    value = g[x][b+r]
                    if value < a+b+p:
                        assert r % 2 == 0 and value == a+b+p-1-r
                        low += 1
                    if r % 2:
                        good &= all(g[i][b+r] == b+r+i+1
                                    for i in range(a+p-r, x, 2))
                        if good:
                            assert value == x+b+r+1
                            embedded += 1
    print("below next block", low, "odd maxima", embedded)
    for r in (2, 4, 6):
        example = next(((c, e, g[e-1][c-r-e]) for c in range(8, n+1, 8)
                        for e in range(1, min(c-r+1, 8), 2)
                        if g[e-1][c-r-e] != c-r), None)
        print("offset", r, "first failure for odd e below 8", example)


def check_paths():
    cap = tail.CAP = 63
    m = cap+1
    first, last = 8192, 10240
    paths = forbidden = 0
    wrong = None
    state = [tail.EMPTY]*(cap+6)
    for h in range(last+cap):
        left = tuple(state[1][j] for j in tail.SWAP)
        for d in range(cap+4):
            up = state[d+1]
            q = tail.complete(up, left)
            left = tuple(a | b for a, b in zip(q, left))
            state[d] = tuple(a | b for a, b in zip(q, up))
            v = h+d
            if d > cap or h < first-cap:
                continue
            actual = q[3].bit_length()-1
            if first <= h < last and (h+4) % m == 0:
                expected = d if d == 0 or (d >= 5 and d % 2) else -1
                assert actual == expected
                paths += 1
            if d and first <= v < last and (v+4) % m == 0:
                assert actual < 0
                paths += 1
            if d and first <= v < last and (v+6) % m == 0 and actual >= 0:
                if wrong is None:
                    wrong = v, d, actual
            for end in (h, v):
                if first <= end < last:
                    for r in (2, 4):
                        x = (end+r) % m
                        if x >= 5 and x % 2 and x >= d:
                            assert not (q[7] >> x & 1)
                            forbidden += 1
    assert wrong is not None
    print("path checks", paths, "endpoint exclusions", forbidden)
    print("offset 6 permits incoming (end, gap, center)", wrong)


def periods():
    for n in range(2, 65537):
        total = 0
        for k in range(2, n.bit_length()):
            two = (n >> k)+((n-2) >> k)
            assert (two+1)//2 == n >> k
            total += (1 << k)*(n >> k)
        assert total == sum((j-1) << j for j in range(2, n.bit_length())
                            if n >> j & 1)
    print("threshold identities", n-1)
    for m in (4, 6, 8, 10, 12):
        n = 1 << m
        print("D", n+1, "sum lower bound", n+1+3*(n//4)+(m-1)*n)


def optimum(period, gap, k):
    full = sum(1 << i for i in range(period) if i % k not in (0, 2))

    @cache
    def best(free):
        if not free:
            return 0
        bit = free & -free
        u = bit.bit_length()-1
        rest = free ^ bit
        score = best(rest)
        for v in {(u-gap) % period, (u+gap) % period}:
            if rest >> v & 1:
                score = max(score, 1 + best(rest ^ (1 << v)))
        return score

    return best(full)


def matchings():
    tests = 0
    for period in range(1, 29):
        for d in range(1, period+1):
            for j in range(2, (period & -period).bit_length()):
                k = 1 << j
                if d % k == 0:
                    q = period//gcd(period, d)
                    expected = (period-2*period//k)//q * (q//2)
                elif d % 4 == 2:
                    expected = period//2-period//k
                else:
                    expected = period//2-2*period//k
                assert optimum(period, d, k) == expected
                tests += 1
    print("matching tests", tests)


if __name__ == "__main__":
    check_three()
    check_paths()
    periods()
    matchings()
