"""Check a path on actual boards and try the connected and hub alternatives."""
from functools import cache
from itertools import combinations, permutations


def test(kind, flags):
    c = 12
    n = 13 if kind == "isolated" else 15
    adj = [0]*n

    def add(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    for t in range(3):
        x = 4*t
        for i, j in combinations(range(x, x+4), 2):
            add(i, j)
    add(c, 0)
    add(c, 4)
    add(5, 8)
    for t, e in enumerate([(5, 10), (6, 8), (6, 10)]):
        if flags >> t & 1:
            add(*e)
    if n == 15:
        add(c, 13)
        add(13 if kind == "target" else c, 14)

    @cache
    def inv(m):
        if not m:
            return 0, 0
        p = m & -m
        r = m-p
        neighbours = adj[p.bit_length()-1] & r
        alpha, matching = inv(r)
        alpha = max(alpha, 1+inv(r-neighbours)[0])
        while neighbours:
            q = neighbours & -neighbours
            matching = max(matching, 1+inv(r-q)[1])
            neighbours -= q
        return alpha, matching

    def connected(mask):
        seen = queue = mask & -mask
        while queue:
            p = queue & -queue
            queue -= p
            extra = adj[p.bit_length()-1] & (mask-seen)
            queue |= extra
            seen |= extra
        return seen == mask

    full = (1 << n)-1
    alpha, matching = inv(full)
    h = full-sum(1 << i for i in [0, 1, 4, 5, 8, 9])
    assert n-alpha-matching == 3 and inv(h) == (alpha, n-6-alpha)
    assert (inv(h-(1 << c))[0] == alpha) == (kind == "cover")
    if kind == "cover":
        assert 1+inv((h-(1 << c)) & ~adj[c])[0] < alpha

    # Exhibit all hypotheses of SevenPath, including the marked neighbours.
    path = (1, 0, c, 4, 5, 8, 9)
    assert all(adj[i] >> j & 1 for i, j in zip(path, path[1:]))
    vertices = {i for i in range(n) if h >> i & 1}
    marks = (2, 6, 11)
    independent = set(marks)
    pairs = [(3, 2), (7, 6), (10, 11)]
    if kind == "cover":
        independent.update([13, 14])
        pairs.append((c, 13))
        j = 13
    else:
        independent.add(c)
        j = c
        if kind == "target":
            independent.add(14)
            pairs.append((13, c))
        else:
            assert not adj[c] & h
    cover = vertices - independent
    assert len(independent) == alpha and independent <= vertices
    assert all(not (adj[i] >> k & 1) for i, k in combinations(independent, 2))
    assert {p for p, _ in pairs} == cover
    assert {q for _, q in pairs} <= independent
    assert len({q for _, q in pairs}) == len(pairs) == inv(h)[1]
    assert all(adj[p] >> q & 1 for p, q in pairs)
    assert not adj[c] & h or any(c in edge and edge[1] == j for edge in pairs)
    w = {p for p in cover if sum(adj[p] >> q & 1 for q in independent) == 1}
    assert all(not (adj[i] >> k & 1) for i, k in combinations(w, 2))
    assert len(set(marks)) == 3 and set(marks) <= independent - {j}
    assert all(adj[p] >> q & 1 for p, q in zip((path[0], path[4], path[6]), marks))
    if kind == "isolated":
        assert any(q == marks[0] for _, q in pairs)

    def hub(m, a):
        if not m:
            return True
        if 2*(a & m).bit_count() < m.bit_count():
            return False
        p = m & -m
        r = m-p
        neighbours = adj[p.bit_length()-1] & r
        if not p & a:
            neighbours &= a
        while neighbours:
            q = neighbours & -neighbours
            if hub(r-q, a):
                return True
            neighbours -= q
        return False

    reducible = False
    for d in combinations(range(n), 6):
        mask = sum(1 << i for i in d)
        if inv(mask)[1] != 3 or inv(full-mask) != inv(h):
            continue
        if connected(mask):
            reducible = True
            break
        if any(hub(mask, a) for i, a in enumerate(adj) if i not in d):
            reducible = True
            break

    steps = [(1 << i | 1 << j, 1 << k)
             for i, j, k in permutations(range(n), 3)
             if (adj[j] >> i & 1) and (adj[j] >> k & 1)]

    @cache
    def best(m):
        return max((best(m ^ e ^ t) for e, t in steps if m & (e | t) == e),
                   default=m.bit_count())

    f = max(best(full-(1 << i)) for i in range(n))
    assert 2*f >= alpha
    return reducible, f


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    for category in ("isolated", "target", "cover"):
        data = [test(category, k) for k in range(8)]
        print(category, len(data), "neither earlier case",
              sum(not r for r, f in data), "maxima", sorted({f for r, f in data}))
