"""Check the switch at the last shortcut with actual games."""
from itertools import combinations, product
from check_double import solve
from check_multiplicity import fib


def game(j, m, keep, *, links=True):
    length = j-2
    x = 3+length
    p, q = x+1, x+2
    n = p+1+m
    edges = [(0, 1), (1, 4), (4, 2), (2, 3)]
    edges.extend((i, i+1) for i in range(4, x))
    if "p" in keep:
        edges.append((x, p))
    if "q" in keep:
        edges.append((x, q))
    if j == 5:
        independent = range(q+1, q+4)
        rest = range(q+4, n)
        edges.extend(combinations(rest, 2))
        edges.extend(product(independent, [p, q, *rest]))
        edges.append((p, q))
        if links:
            edges.extend(zip((p, q), rest))
    else:
        edges.extend(combinations(range(q, n), 2))
        edges.extend([(p, q), (p, q+1)])
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return solve(adj)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    total = 0
    for j, w in [(5, 3), (6, 1)]:
        boundary = fib(j-1) + 1 - j % 2 + w
        for m in (boundary-1, boundary):
            result = []
            for keep in ("pq", "p", "q"):
                best, count, _ = game(j, m, keep)
                result.append(best)
                total += count
            print(j, m, result)
            target = 3+(j-2)//2+w
            assert result == [target-int(m < boundary), target-1, target-j%2]
    print("positions:", total)
    value, count, _ = game(5, 6, "pq", links=False)
    assert value == 6
    print("without the two links:", value, "positions:", count)
