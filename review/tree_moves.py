"""Check the simultaneous tree bounds and the correction about adding a vertex."""
from functools import cache
from itertools import permutations


def adjacent(n, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    return adj


def tree_key(adj):
    # Minimum parenthesis word among all root choices. Children are unordered.
    def rooted(v, p):
        return "(" + "".join(sorted(rooted(w, v) for w in adj[v] if w != p)) + ")"
    return min(rooted(v, None) for v in range(len(adj)))


def check_tree(n, edges):
    adj = adjacent(n, edges)
    full = (1 << n) - 1
    moves = [(1 << x | 1 << y, 1 << z)
             for y in range(n) for x, z in permutations(adj[y], 2)]

    @cache
    def score(pegs):
        return max((score(pegs ^ pair ^ hole) for pair, hole in moves
                    if pegs & pair == pair and not pegs & hole),
                   default=pegs.bit_count())

    alpha = max(s.bit_count() for s in range(full + 1)
                if not any(s >> x & s >> y & 1 for x, y in edges))
    single = [score(full ^ 1 << x) for x in range(n)]
    assert 2 * max(single) >= alpha + 1
    for v in range(n):
        assert 2 * single[v] >= alpha - 1
        assert max(single[v] + single[w] for w in adj[v]) >= alpha + 1
        for u in adj[v]:
            double = score(full ^ 1 << u ^ 1 << v)
            assert single[u] + single[v] >= alpha
            assert 2 * double >= alpha - 1
            assert single[v] + double >= alpha
    score.cache_clear()


def cycle_check():
    adj = adjacent(4, [(i, (i + 1) % 4) for i in range(4)])
    for start, path, result in [(0, [(2, 1, 0), (0, 3, 2)], 2),
                                (1, [(3, 0, 1), (2, 1, 0)], 0)]:
        pegs = set(range(4)) - {start}
        for x, y, z in path:
            assert {x, z} <= adj[y] and {x, y} <= pegs and z not in pegs
            pegs = pegs - {x, y} | {z}
        assert pegs == {result} and result in (0, 2)
        # A new peg at 4 joined to 0 and 2 can jump over this last peg.
        assert adj[result] - pegs


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    cycle_check()
    trees = {"()": []}
    total = 0
    for n, expected in enumerate([1, 1, 2, 3, 6, 11, 23, 47, 106, 235], 2):
        nxt = {}
        for edges in trees.values():
            for u in range(n - 1):
                enlarged = edges + [(u, n - 1)]
                nxt[tree_key(adjacent(n, enlarged))] = enlarged
        trees = nxt
        assert len(trees) == expected
        for edges in trees.values():
            check_tree(n, edges)
        total += len(trees)
    print(f"orders 2..11, {total} tree classes, all five inequalities and C4 check passed")
