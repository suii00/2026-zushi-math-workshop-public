"""Direct search for the designated-hole chains of HoleChain.md. Python 3.12."""
from functools import cache
from itertools import combinations, permutations, product


def graph(b, edges, leaves):
    # The old attachment is 0.  The new path starts with c_1=b, m_1=b+1.
    last = b + 2 * len(leaves)
    adj = [0] * (last + 1 + sum(leaves))

    def add(u, v):
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    for u, v in edges:
        add(u, v)
    add(0, b)
    for u in range(b, last):
        add(u, u + 1)
    w = last + 1
    for i, r in enumerate(leaves):
        for _ in range(r):
            add(b + 2 * i, w)
            w += 1
    return adj


def independent(adj, s):
    return all(not (s & m) for v, m in enumerate(adj) if s >> v & 1)


def alpha(adj):
    @cache
    def solve(s):
        if not s:
            return 0
        v = s.bit_length() - 1
        t = s ^ (1 << v)
        return max(solve(t), 1 + solve(t & ~adj[v]))

    return solve((1 << len(adj)) - 1)


def play(adj, start):
    # Every legal triple is tried, even after a maximum has been found.
    moves = []
    for v, m in enumerate(adj):
        for u, w in permutations([i for i in range(len(adj)) if m >> i & 1], 2):
            pair = (1 << u) | (1 << v)
            moves.append((pair, pair | (1 << w)))
    layer = {start}
    best = total = 0
    while layer:
        total += len(layer)
        nxt = set()
        for s in layer:
            terminal = True
            for pair, triple in moves:
                if s & triple == pair:
                    nxt.add(s ^ triple)
                    terminal = False
            if terminal:
                assert independent(adj, s)
                best = max(best, s.bit_count())
        layer = nxt
    assert best > 0
    return best, total


def old_boards(b):
    pairs = list(combinations(range(b), 2))
    for mask in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
        adj = [0] * b
        for u, v in edges:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        seen = 1
        for _ in range(b):
            for i in range(b):
                if seen >> i & 1:
                    seen |= adj[i]
        if seen == (1 << b) - 1:
            yield edges, adj


def local():
    cases = [0, 0, 0]
    total = 0
    for b in range(2, 5):
        for edges, old in old_boards(b):
            for k in range(1, 4):
                for r in product((1, 2), repeat=k):
                    adj = graph(b, edges, r)
                    assert alpha(adj) == alpha(old) + k + sum(r)
                    for pegs in range(1 << b):
                        if not independent(old, pegs):
                            continue
                        start = (1 << len(adj)) - (1 << b) + pegs
                        best, size = play(adj, start)
                        total += size
                        moves = start.bit_count() - best
                        if pegs & 1:
                            extra = int(not any(m & pegs == 1 for m in old))
                            assert moves == 2 * k + 1 + extra
                            cases[1 + extra] += 1
                        else:
                            assert moves <= k + 2
                            cases[0] += 1
    print("local", *cases, "states", total)


def extended():
    for k in range(2, 6):
        adj = graph(3, [(0, 1), (1, 2)], [1] * k)
        tip = 3 + 2*k
        adj[tip] |= 1 << len(adj)
        adj.append(1 << tip)
        n = len(adj)
        z, a = [play(adj, (1 << n)-1-(1 << hole))[0] for hole in (1, 0)]
        assert n == 3*k+5 and z <= k+2 and a >= 2*k+1
        print("extended", n, z, a)


def designated():
    for b, first, k in [(2, 1, 8), (3, 1, 5), (3, 0, 5)]:
        adj = graph(b, [(i, i + 1) for i in range(b - 1)], [first] + [1] * (k - 1))
        n, a = len(adj), alpha(adj)
        answers = []
        for hole in (1, 0, b):
            answers.append(play(adj, (1 << n) - 1 - (1 << hole)))
        h, near, free = [x for x, _ in answers]
        assert free == a == n - k - 2 and near >= a - 1
        assert a - h == k + b - 2 and 6 * (a - h) - 4 * (n - a) == 8
        print("n", n, "alpha", a, "answers", *answers)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    designated()
    extended()
    local()
