"""Direct five-heap checks at small widths and sums over height residues."""
from negative_powers import powers, tail


def paths():
    cap = tail.CAP = 63
    m = cap+1
    start, stop = 8192, 10240
    state = [tail.EMPTY]*(cap+6)
    exceptions = set()
    passed = 0
    for h in range(stop+m):
        left = [state[1][j] for j in tail.SWAP]
        for x in range(cap+4):
            up = state[x+1]
            q = tail.complete(up, left)
            left = [a | b for a, b in zip(q, left)]
            state[x] = [a | b for a, b in zip(q, up)]
            r = m-h % m
            if h+r not in range(start, stop, m):
                continue
            if x > cap or x % 2 == 0 or r % 2 or r >= x:
                continue
            if q[3] >> x & 1:
                passed += 1
            else:
                exceptions.add((x, r))
    assert {x for x, _ in exceptions} == {13, 49}
    assert (13, 6) in exceptions
    print("small paths, exceptional pairs", passed, len(exceptions))


def count(d, k):
    q = 1 << k
    if q <= 1024:
        n = max(0, (d+1-q)//2)
        return n-int(k in (3, 5, 7, 9) and d >= 3*(q//2)+1)
    return sum(max(0, (d+1-r)//q) for r in (
        *range(2, 1025, 2), *(1 << j for j in range(11, k+1))))


def arithmetic():
    size = 1 << 16
    reached = [0] * (size.bit_length()+1)
    for d in range(3, size):
        if d % 2:
            shifts = {r for r in powers(d-1) if r > 1}
            if d not in (13, 49, 193, 769):
                shifts.update(range(2, min(d, 1025), 2))
            q = max((d+1-r) & -(d+1-r) for r in shifts)
            if d < 2048 and d not in (13, 49, 193, 769):
                assert q == 1 << (d.bit_length()-1)
            for k in range(1, q.bit_length()):
                reached[k] += 1
        if d <= 2048 or d % 257 == 0 or d & (d+1) == 0:
            for k in range(1, d.bit_length()+1):
                assert count(d, k) == reached[k]
        if d & (d+1) == 0 and d >= 255:
            n = [(x+1)//2 for x in reached]
            bound = d+3*n[1]+sum((1 << k)*n[k] for k in range(2, len(n)))
            print("D, N10, sum", d, n[10], bound)


if __name__ == "__main__":
    paths()
    arithmetic()
