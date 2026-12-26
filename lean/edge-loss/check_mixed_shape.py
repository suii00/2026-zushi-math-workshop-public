"""Two deletions of one board. Run with Python 3.12, assertions enabled."""
from functools import cache
from itertools import combinations


def fork(arms, length):
    edges = {(0, 2*i-1) for i in range(1, arms+1)}
    edges.update((2*i-1, 2*i) for i in range(1, arms+1))
    first = 2*arms+1
    edges.add((0, first))
    edges.update((i, i+1) for i in range(first, first+length-1))
    return edges


def rooted_tree(edges, n):
    """The root is vertex n-1, the fixed tip of the low-degree side."""
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    seen = set()

    def tree(v):
        seen.add(v)
        return tuple(sorted(tree(w) for w in adj[v] if w not in seen))

    form = tree(n-1)
    if len(seen) == n:
        assert len(edges) == n-1
        return form
    return None


def structural():
    checked = changes = 0
    for length in range(2, 21):
        n = length+7
        three = fork(3, length)
        target = rooted_tree(fork(2, length+2), n)
        orig = rooted_tree(three, n)
        assert target and orig and target != orig
        found = []
        for edge in combinations(range(n), 2):
            if edge in three:
                continue
            options = []
            for cut in three:
                result = rooted_tree(three - {cut} | {edge}, n)
                checked += 1
                if result in (target, orig):
                    options.append((cut, result))
            if any(form == target for _, form in options):
                assert options == [((0, 7), target)]
                found.append(edge)
                changes += 1
        assert found == [(2, 7), (4, 7), (6, 7)]
    print("ordered changes", checked, "triple to double", changes)


def score(n, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    reached = {0}
    work = [0]
    while work:
        for v in adj[work.pop()]:
            if v not in reached:
                reached.add(v)
                work.append(v)
    if len(reached) != n:
        return None
    steps = [(2**a+2**b, 2**a+2**b+2**c)
             for b in range(n) for a in adj[b] for c in adj[b] if a != c]

    @cache
    def visit(s):
        best = 0
        for two, three in steps:
            if s & three == two:
                best = max(best, visit(s ^ three))
        return best or s.bit_count()

    best = max(visit(2**n-1-2**i) for i in range(n))
    size = visit.cache_info().currsize
    visit.cache_clear()
    return best, size


def board():
    edges = fork(3, 2) | {(2, 7), (8, 9), (8, 10)} | set(combinations(range(9, 15), 2))
    orig, states = score(15, edges)
    assert orig == 6
    losses = {}
    bridges = 0
    for cut in sorted(edges):
        result = score(15, edges - {cut})
        if result is None:
            bridges += 1
            continue
        value, count = result
        states += count
        if value < orig:
            losses[cut] = value
    print("F", orig, "losses", losses, "bridges", bridges, "states", states)
    assert bridges == 5 and losses == {(0, 7): 5, (2, 7): 5}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    structural()
    board()
