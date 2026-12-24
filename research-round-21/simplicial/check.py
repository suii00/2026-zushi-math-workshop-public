"""Replay the halving examples and the finite premises of the two row inductions."""
from itertools import product


def options(x, edges):
    for i, a in enumerate(x):
        for h in range(a):
            yield x[:i] + (h,) + x[i + 1:]
    for i, j in edges:
        for h, k in product(range(x[i]), range(x[j])):
            y = list(x)
            y[i], y[j] = h, k
            yield tuple(y)


def box(upper):
    return product(*(range(h + 1) for h in upper))


def witness(name, x, edges):
    # Every move decreases the tuple lexicographically. No symmetry reduction.
    top = tuple(2 * a for a in x)
    losing = set()
    count = 0
    for y in box(top):
        count += 1
        if losing.isdisjoint(options(y, edges)):
            losing.add(y)
    wins = sorted(losing.intersection(options(x, edges)))
    assert x not in losing and wins and top in losing
    print(f"{name}: {count} states, {len(losing)} P, x -> {wins[0]}, 2x P")


def path_rows():
    # Independent of the P/N table. Compute the full mex without truncation.
    g = {}
    for x in box((12, 2, 37)):
        seen = {g[y] for y in options(x, [(0, 1), (1, 2)])}
        g[x] = next(t for t in range(sum(x) + 1) if t not in seen)
    h = [g[6, 1, c] - c for c in range(23)]
    assert h[:15] == [7, 7, 3, 7, -1, 6, -5, 7, 7, 7, 3, 7, 5, 6, -5]
    assert h[15:] == [7, 7, 7, 3, 7, 5, 7, 5]
    assert all(g[a, b, c + 8] == g[a, b, c] + 8
               for a, b, c in box((6, 1, 26)) if c >= 15)
    assert all(g[12, 2, c] == c + 14 for c in range(14, 38))
    assert all(g[12, 2, 2*c] == 2*g[6, 1, c] for c in range(7))
    print(f"path: {len(g)} nimbers, both induction bases verified")


def small_cycles():
    # Base 15, coordinate 0 least significant. Mark predecessors of each P.
    r = 15
    step = [r**i for i in range(6)]
    winning = bytearray(r**6)
    count = 0
    witnesses = set()
    for t in range(r**6):
        if winning[t]:
            continue
        count += 1
        x = [(t // s) % r for s in step]
        if all(h > 0 and h % 2 == 0 for h in x):
            if winning[t // 2]:
                witnesses.add(tuple(h // 2 for h in x))
        for i, si in enumerate(step):
            j = (i + 1) % 6
            for a in range(r - x[i]):
                for b in range(r - x[j]):
                    if a or b:
                        winning[t + a*si + b*step[j]] = 1
    w = (7, 2, 7, 1, 5, 1)
    assert count == 40395
    assert witnesses == {w[i:] + w[:i] for i in range(6)}
    print(f"six-cycle: {r**6} states, {count} P, {len(witnesses)} positive witnesses up to 7")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks.")
    triangle = [(0, 1), (0, 2), (1, 2)]
    witness("triangle + point", (4, 4, 5, 2), triangle)
    witness("path + point", (6, 1, 10, 17), [(0, 1), (1, 2)])
    witness("triangle + leaves", (2, 4, 4, 1, 1), triangle + [(0, 3), (0, 4)])
    witness("six vertices", (1,) * 6, [(0, 3), (1, 3), (0, 4), (1, 4),
                                        (2, 4), (0, 5), (1, 5), (3, 5)])
    witness("six-cycle", (7, 2, 7, 1, 5, 1), [(i, (i + 1) % 6) for i in range(6)])
    path_rows()
    small_cycles()
