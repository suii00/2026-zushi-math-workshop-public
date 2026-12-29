"""Problem 13. Direct maximization after one D or one U on the 13- and 22-vertex examples."""
from itertools import product


def check(groups):
    # group[g] is the contact 1 or 3 used by connector g on the central square.
    h = 1 + 2*len(groups)
    n = 4*h + len(groups)
    adj = [set() for _ in range(n)]
    forbidden = 0

    def link(a, b):
        adj[a].add(b)
        adj[b].add(a)

    for i in range(h):
        for j in range(4):
            link(4*i+j, 4*i+(j+1)%4)
        forbidden |= 10 << (4*i)
    for g, contact in enumerate(groups):
        for b in (contact, 8*g+5, 8*g+9):
            link(4*h+g, b)

    jumps = []
    for b, neighbors in enumerate(adj):
        for a, c in product(neighbors, repeat=2):
            if a != c:
                jumps.append(((1 << a) | (1 << b), 1 << c))
    cache = bytearray([255]) * (1 << n)

    def solve(mask):
        if cache[mask] != 255:
            return cache[mask]
        if not mask & forbidden:
            result = 1+mask.bit_count()
        else:
            result = 0
            for take, fill in jumps:
                if mask & take == take and not mask & fill:
                    result = max(result, solve(mask ^ take ^ fill))
        cache[mask] = result
        return result

    def score(mask):
        raw = solve(mask)
        assert raw  # a terminal subset exists
        return n-5*(n-2*h+1-raw)

    D, U = [], []
    for x in range(n):
        start = (1 << n)-1-(1 << x)
        D.append(score(start))
        U.append(max(score(start-(1 << y)) for y in adj[x]))
    print(groups, "D", D)
    print(groups, "U", U)
    if len(groups) == 1:
        assert D[3] == -2 and U[3] == 3
    else:
        assert min(D) == min(U) == 2
        assert D[:4] == ([7, 7, 7, 2] if groups == (1, 1) else [2, 7, 2, 7])
        assert U[:4] == ([7, 2, 7, 7] if groups == (1, 1) else [2, 2, 2, 2])
        assert D[20:] == [2, 2] and U[20:] == [7, 7]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    check((1,))
    check((1, 1))
    check((1, 3))
