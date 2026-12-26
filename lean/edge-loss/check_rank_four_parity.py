"""Parity test for the nine remaining rank-four kernels with a deletion.

Supply the output of check_rank_four_kernels.py on stdin.
Bits refer to the numbered edges, before quotienting by kernel symmetries.
"""
from functools import cache
import sys


def mandatory(n, edges, pattern):
    # A set of branching vertices may be illegal for an actual one-edge path.
    # The soft penalty is exact for the optimum and its mandatory vertices.
    scores = []
    for chosen in range(1 << n):
        score = chosen.bit_count()
        for i, (a, b) in enumerate(edges):
            k = (chosen >> a & 1) + (chosen >> b & 1)
            score -= k + (pattern >> i & 1) >= 2
        scores.append(score)
    alpha = max(scores)
    common = (1 << n) - 1
    for mask, value in enumerate(scores):
        if value == alpha:
            common &= mask
    return alpha, common


def direct(n, edges, pattern, short):
    # Make one actual simple graph and solve by include/exclude.
    adj = [0]*n

    def add(a, b):
        assert a != b and not adj[a] & (1 << b)
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    offset = 0
    for i, (a, b) in enumerate(edges):
        inner = 1 if pattern >> i & 1 else 2
        if short and inner == 2 and not adj[a] & (1 << b):
            inner = 0
        offset += (inner+1)//2
        for _ in range(inner):
            h = len(adj)
            adj.append(0)
            add(a, h)
            a = h
        add(a, b)

    @cache
    def best(mask):
        if not mask:
            return 0, 0
        s = mask & -mask
        skip, absent = best(mask-s)
        value, present = best((mask-s) & ~adj[s.bit_length()-1])
        take = 1 + value
        present |= s
        if skip > take:
            return skip, absent
        if skip < take:
            return take, present
        return take, absent & present

    size, common = best((1 << len(adj))-1)
    best.cache_clear()
    return size - offset, common & ((1 << n)-1)


def main():
    checked = {}
    total = 0
    for i, line in enumerate(sys.stdin, 1):
        if i > 17:
            break
        degrees, code, good, paths = line.strip().split(" | ")
        if "5" in degrees or paths != "-" or good == "-":
            continue
        vertices = sum(1 << int(c) for c in good)
        edges = [tuple(map(int, e)) for e in code.split()]
        n = len(degrees)
        exceptions = []
        for pattern in range(1 << len(edges)):
            expected = mandatory(n, edges, pattern)
            for short in (False, True):
                assert expected == direct(n, edges, pattern, short), (i, pattern, short)
            if expected[1] & vertices == vertices:
                exceptions.append("".join(str(pattern >> j & 1) for j in range(len(edges))))
            total += 1
        checked[i] = len(exceptions)
        print(i, 1 << len(edges), len(exceptions), *exceptions)
    assert checked == {3: 0, 5: 0, 6: 0, 8: 0, 9: 5, 10: 0, 11: 0, 15: 6, 17: 9}
    print("patterns", total, "direct", 2*total, "remaining", sum(checked.values()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    main()
