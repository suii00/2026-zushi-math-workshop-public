"""Check terminal blocks and the arithmetic of the simultaneous period bounds."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]
                       / "research-round-26" / "simplicial"))
import tail
from residues import grundy


def powers(n):
    return (1 << k for k in range(n.bit_length()))


def rows():
    n = 1024
    g = grundy(n)
    count = cutoff = 0
    early = None
    values = [set(line) for line in g]
    for m in powers(n//4):
        if m == 1:
            continue
        for c in range(2*m, n, m):
            for r in powers(m):
                y = c-r
                for i in range(m):
                    # A missing inverse may occur in the transient part.
                    if y not in values[i]:
                        if early is None:
                            early = m, c, r, i, g[i][y-i-1]
                        break
                    assert g[i][y-i-1] == y
                    count += 1
                if c >= 3*m and c % (2*m) == m and r < m:
                    assert g[m][y-m-1] == y-2*m
                    cutoff += 1
    print("row tests and cutoff tests", count, cutoff)
    print("transient m c r i actual", early)


def boards():
    cap = tail.CAP = 63
    m = 64
    start, end = 8192, 10240
    tested = absent = present = 0
    seen = set()
    state = [tail.EMPTY]*(cap+6)
    for h in range(end+2*m):
        left = [state[1][j] for j in tail.SWAP]
        for d in range(cap+4):
            up = state[d+1]
            q = tail.complete(up, left)
            left = [a | b for a, b in zip(q, left)]
            state[d] = [a | b for a, b in zip(q, up)]
            if h < start-2*m or d > cap:
                continue
            v = h+d
            for y, e in (((h, d), (v, -d)) if d else ((h, 0),)):
                r = m-y % m
                if start <= y+r < end and r & (r-1) == 0:
                    expected = e if e == 0 or r >= 2 and e > r and e % 2 else -1
                    assert q[3].bit_length()-1 == expected
                    tested += 1
            x = q[7].bit_length()-1
            if x >= 3 and x & 1:
                for y in (h, v):
                    if y+1 in range(start, end, m):
                        assert (y, x) not in seen
                        seen.add((y, x))
                        present += 1
            for y in (h, v):
                for r in (2, 4, 8, 16, 32):
                    x = (y+r) % m
                    if x & 1 and x > r and start <= y+r-x < end:
                        assert not (q[7] >> x & 1)
                        absent += 1
    assert len(seen) == (end-start)//m * (cap//2)
    print("path, required and prohibited vertex tests", tested, present, absent)


def number(d, k):
    return sum(max(0, (d+1-(1 << j)) >> k) for j in range(1, k+1))


def arithmetic():
    limit = 1 << 14
    reached = [0] * (limit.bit_length()+1)
    for d in range(3, limit+1):
        if d & 1:
            required = max((d+1-r) & -(d+1-r) for r in powers(d-1) if r > 1)
            m = d+1
            remainder = m & (m-1)
            assert required == (remainder & -remainder if remainder else m//2)
            for k in range(1, required.bit_length()):
                reached[k] += 1
        for k in range(1, d.bit_length()):
            assert number(d, k) == reached[k]
        if d & (d+1) == 0 and d >= 15:
            n = [(x+1)//2 for x in reached]
            bound = d+3*n[1]+sum((1 << k)*n[k] for k in range(2, len(n)))
            print("D, sum lower bound", d, bound)


if __name__ == "__main__":
    rows()
    boards()
    arithmetic()
