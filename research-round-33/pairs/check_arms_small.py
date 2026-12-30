"""Ordinary jumps only. Small examples in Arms.md."""
from itertools import product

from check_reserve_small import board


def cycle(start, n):
    if n == 1:
        return []
    return [(start+i, start+(i+1) % n) for i in range(n)]


def check():
    # A vertex 0 is paired with a singleton or a cycle. The other
    # component is a cycle. Attach two exterior two-leaf stars.
    count = [0, 0]
    tight = [0, 0]
    for a, b in product((1, 3, 5), (3, 5)):
        k = a+b+1
        if k > 9:
            continue
        for arm in range(1, 1+a):
            for plain in range(1+a, k):
                edges = [(0, 1), (0, 1+a)] + cycle(1, a) + cycle(1+a, b)
                for center, v in ((k, arm), (k+3, plain)):
                    edges.extend([(v, center), (center, center+1), (center, center+2)])
                _, score, _ = board(k+6, edges)
                for x in range(k+6):
                    reverse = (1 <= x <= a or k <= x < k+3)
                    # s=2, Delta=2, one unassigned cycle with m_Q >= 1.
                    tests = [7 + int(not reverse), 7 + int(a > 1)]
                    got = score(x)
                    for j, val in enumerate(tests):
                        count[j] += 1
                        tight[j] += got == val
                        assert got >= val
    print("arms", *count, *tight)
    for k in range(1, 5):
        # k cliques of size four sharing no vertex, their distinguished
        # vertices form a path. There is no exterior star here.
        edges = [(i, i+4) for i in range(0, 4*(k-1), 4)]
        edges += [(4*l+i, 4*l+j) for l in range(k) for i in range(4) for j in range(i)]
        _, score, _ = board(4*k, edges)
        val = min(score(x) for x in range(4*k))
        assert val >= k-1
        print("chain", k, val)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
