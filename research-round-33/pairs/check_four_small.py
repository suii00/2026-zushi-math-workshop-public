"""Direct ordinary moves on a component with a star attached at each of four sites."""
from functools import cache
from itertools import combinations


def bits(mask):
    while mask:
        v = mask & -mask
        yield v
        mask -= v


def run(size, edges):
    n = size + 12
    full = (1 << n) - 1
    adj = {v: 0 for v in bits(full)}

    def add(u, v):
        adj[1 << u] |= 1 << v
        adj[1 << v] |= 1 << u

    for i, j in edges:
        add(i, j)
    for i in range(4):
        j = size + 3*i
        add(i, j)
        add(j, j+1)
        add(j, j+2)

    @cache
    def alpha(p):
        if not p:
            return 0
        v = p & -p
        return max(alpha(p-v), 1 + alpha((p-v) & ~adj[v]))

    @cache
    def play(p):
        best = -1
        for mid in bits(p):
            for start in bits(adj[mid] & p):
                for end in bits(adj[mid] & ~p):
                    best = max(best, play(p-start-mid+end))
        if best < 0:
            assert all(not (p & adj[x]) for x in bits(p))
            return p.bit_count()
        return best

    bound = alpha(full) + 4 - 1
    margins = []
    for x in bits(full):
        u = max(play(full-x-y) for y in bits(adj[x]))
        margins.append(play(full-x) + u - bound)
    assert min(margins) >= 0
    play.cache_clear()
    alpha.cache_clear()
    return len(margins), min(margins), margins.count(0)


def main():
    pairs = list(combinations(range(4), 2))
    results = []
    for n in range(3, 7):
        for edges in combinations(pairs, n):
            if any(not set(e).intersection(f) for e, f in combinations(edges, 2)):
                # Disjoint edges and a third edge on four vertices imply connectivity.
                results.append(run(4, edges))
    print("order 4", len(results), sum(t[0] for t in results),
          min(t[1] for t in results), sum(t[2] for t in results))
    # The four selected contacts induce a claw. Two extra leaves complete a matching.
    print("order 6", *run(6, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5)]))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    main()
