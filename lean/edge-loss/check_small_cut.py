"""Problem 13. Finite checks for §§2–4 of SmallCut.md, Python 3.12."""

from itertools import combinations


def graphs(n):
    pairs = tuple(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        adj = [0] * n
        for bit, (u, v) in enumerate(pairs):
            if mask & (1 << bit):
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        yield adj


def subsets(mask):
    a = mask
    while True:
        yield a
        if not a:
            return
        a = (a - 1) & mask


def layers(adj, high, inside):
    """Distances to high in the graph induced on high | inside."""
    previous = high
    unseen = inside
    result = []
    while unseen:
        next_set = sum(1 << i for i, row in enumerate(adj)
                       if row & previous and unseen & (1 << i))
        if not next_set:
            return None
        result.append(next_set)
        previous = next_set
        unseen ^= next_set
    return result


def shallow():
    # Contract all of Q_0 to vertex zero. All vertices except w on
    # the low side are the old shallow vertices. w must be the last
    # singleton and no earlier singleton at depth >= 2 is allowed.
    total = tight = 0
    for n in range(3, 6):
        w = 1 << (n - 1)
        low = (1 << n) - 2
        for adj in graphs(n):
            old = layers(adj, 1, low)
            if old is None or old[-1] != w or len(old) < 2:
                continue
            if any(a.bit_count() == 1 for a in old[1:-1]):
                continue
            if low.bit_count() - len(old) > 1:
                continue
            assert len(old) <= 3 and old[0].bit_count() <= 2
            for added in subsets(old[0]):
                high = 1 | added
                left = low ^ added
                outside = layers(adj, high, left ^ w)
                assert outside is not None and len(outside) <= 2
                new = layers(adj, high, left)
                assert new and new[0].bit_count() <= 4
                distance = next(i for i, part in enumerate(new, 1) if part & w)
                if distance == left.bit_count():
                    assert new[0].bit_count() == 1
                    assert sum((row & left).bit_count() for i, row in enumerate(adj)
                               if left & (1 << i)) == 2 * (distance - 1)
                    tight += 1
                total += 1
    return total, tight


def bad_cuts():
    # A and B may overlap. With A fixed, the largest possible B is
    # the complement of its open neighbourhood.
    n = 6
    full = (1 << n) - 1
    total = tight = edge_tight = 0
    for adj in graphs(n):
        non = [full] * (1 << n)
        for a in range(1, 1 << n):
            v = a.bit_length() - 1
            non[a] = non[a ^ (1 << v)] & ~adj[v]
        level = max(min(a.bit_count(), b.bit_count()) for a, b in enumerate(non))
        for keep in range(1, full):
            new = max(min(a.bit_count(), (non[a] & keep).bit_count())
                      for a in subsets(keep))
            diff = level - new
            assert 0 <= diff <= n - keep.bit_count()
            tight += diff == n - keep.bit_count()
            total += 1
        for u, v in combinations(range(n), 2):
            if not (adj[u] & (1 << v)):
                continue
            best = 0
            for a, b in enumerate(non):
                if (a & adj[u]) == (1 << v):
                    b |= 1 << u
                if (a & adj[v]) == (1 << u):
                    b |= 1 << v
                best = max(best, min(a.bit_count(), b.bit_count()))
            assert 0 <= best - level <= 1
            edge_tight += best == level + 1
    return total, tight, edge_tight


if __name__ == "__main__":
    print("shallow", shallow())
    print("cuts", bad_cuts())
