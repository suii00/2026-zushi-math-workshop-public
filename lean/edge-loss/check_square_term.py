"""Fixed heads for the signed term in the overlap count."""
from short_price import ZERO, ONE, price, tree


def fork(r):
    return tree(tuple(u for i in range(r) for u in (0, 2*i+1)))


def square(r):
    # root t_1=0, centre o=1, arm i at 2i,2i+1 (one-based).
    edges = [(0, 1), (0, 3)]
    for i in range(1, r+1):
        edges.extend([(1, 2*i), (2*i, 2*i+1)])
    return 2*r + 2, edges


def check(g, p, q):
    values = tuple(price(g, s, a)[0] for s in range(2) for a in range(2))
    assert values == (p, ZERO, q, ZERO), (g, values)
    print(g[0], values)


def main():
    check(fork(2), (-1, 1), ZERO)
    check(fork(3), (-2, 2), ZERO)
    n, edges = square(3)
    check((n, edges), ZERO, ONE)
    for e in [(1, 2), (2, 3)]:
        check((n, [f for f in edges if f != e]), ZERO, ZERO)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    main()
