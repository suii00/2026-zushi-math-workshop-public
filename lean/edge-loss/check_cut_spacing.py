"""Finite checks of the extension, of a rooted-tree cut, and of the layer bound."""

from functools import cache
from itertools import combinations, product


def bits(s):
    while s:
        x = s & -s
        yield x
        s -= x


def graph(n, edges):
    adj = {1 << i: 0 for i in range(n)}
    for i, j in edges:
        adj[1 << i] |= 1 << j
        adj[1 << j] |= 1 << i
    full = (1 << n) - 1

    @cache
    def neighbours(s):
        r = 0
        for x in bits(s):
            r |= adj[x]
        return r

    def components(s):
        while s:
            part = s & -s
            while (new := part | (neighbours(part) & s)) != part:
                part = new
            yield part
            s ^= part

    @cache
    def alpha(s):
        if s == 0:
            return 0
        x = s & -s
        return max(alpha(s ^ x), 1 + alpha(s & ~(x | adj[x])))

    @cache
    def best(area, occupied):
        moves = []
        for b in bits(occupied):
            for a in bits(adj[b] & occupied):
                for c in bits(adj[b] & area & ~occupied):
                    moves.append(best(area, occupied ^ a ^ b ^ c))
        if not moves:
            assert not (neighbours(occupied) & occupied)
            return occupied.bit_count(), occupied
        return max(moves)

    if len(list(components(full))) != 1:
        return (0,) * 4
    cuts = examples = multiple = added = 0
    for old in range(1, full):
        if old.bit_count() < 2 or len(list(components(old))) != 1:
            continue
        cuts += 1
        new = full ^ old
        m = new.bit_count()
        boundary = neighbours(new) & old
        b = boundary.bit_count()
        u = alpha(new)
        assert alpha(full) <= alpha(old) + u
        for initial in range(1, old + 1):
            if (initial & ~old) or (neighbours(initial) & initial):
                continue
            examples += 1
            old_count = initial.bit_count()
            c = (boundary & initial).bit_count()
            occupied = initial | new
            groups = {}
            for part in components(occupied):
                if not (part & new):
                    continue
                candidates = neighbours(part) & ~occupied
                hole = next(bits((candidates & boundary) or candidates))
                groups[hole] = groups.get(hole, 0) | part
            h = len(groups)
            multiple += h > 1
            assert h <= b
            holes = sum(groups)
            remainder = initial & ~boundary
            assert sum(groups.values()) == (occupied ^ remainder)
            forest = all(sum((adj[i] & part).bit_count() for i in bits(part))
                         == 2 * (part.bit_count() - 1)
                         and sum((adj[i] & old).bit_count() for i in bits(part)) == 1
                         for part in components(new))
            added += forest
            end = remainder
            L = 0
            for hole, pegs in groups.items():
                area = hole | pegs
                assert len(list(components(area))) == 1
                count, local = best(area, pegs)
                assert count >= max(1, 2 * alpha(area) - area.bit_count())
                assert 3 * count >= alpha(area)
                if forest:
                    assert sum((adj[i] & area).bit_count() for i in bits(area)) == 2 * (area.bit_count()-1)
                    assert 2 * count >= alpha(area) - 1
                L += count
                end |= local
            A, E = end & ~holes, end & holes
            assert not (neighbours(A) & A)
            protected = A.bit_count() - 2 * E.bit_count()
            assert best(full, end)[0] >= protected >= old_count - c + L - 3*h
            assert 3*L >= u and L >= 2*u - m - c - h
            diff = alpha(full) - alpha(old) + old_count - best(full, occupied)[0]
            assert 5*diff <= 2*m + 7*c + 17*h <= 2*m + 24*b
            if forest:
                assert 2*L >= u - h
                assert 3*diff <= m + 4*c + 11*h <= m + 15*b
    return cuts, examples, multiple, added


def all_graphs():
    results = [0] * 4
    for n in range(3, 6):
        pairs = list(combinations(range(n), 2))
        for flags in product((0, 1), repeat=len(pairs)):
            counts = graph(n, (e for e, f in zip(pairs, flags) if f))
            for i, count in enumerate(counts):
                results[i] += count
    print("cuts, positions, multiple holes, forest cases", *results)


def tree_check():
    # Every rooted tree admits a numbering in which each parent precedes its children.
    checks = 0
    for n in range(2, 10):
        for parents in product(*(range(i) for i in range(1, n))):
            below = [{i} for i in range(n)]
            children = [[] for _ in range(n)]
            for child in range(n - 1, 0, -1):
                parent = parents[child - 1]
                below[parent].update(below[child])
                children[parent].append(child)

            def take(root, size):
                v = max(x for x in below[root] if len(below[x]) > size)
                removed = set()
                for y in sorted(children[v], key=lambda x: -len(below[x])):
                    left = size - len(removed)
                    if not left:
                        break
                    if len(below[y]) > left:
                        assert 2 * left < size
                        removed.update(take(y, left))
                        break
                    removed.update(below[y])
                return removed

            for m in range(1, n):
                removed = take(0, m)
                assert len(removed) == m and 0 not in removed
                assert all(below[v] <= removed for v in removed)
                boundary = {parents[v - 1] for v in removed} - removed
                assert len(boundary) <= m.bit_length()
                checks += 1
    print("rooted tree cuts", checks)


def layer_check():
    checks = 0
    for K in range(4, 17):
        for mask in range(1 << (K - 2)):
            start = [0] + [1 + i for i in range(K - 1) if i == 0 or (mask >> (i-1)) & 1]
            end = start[1:] + [K]
            for k in range(2, 2*K // 5 + 1):
                threshold = (5*k+1)//2
                i = next((j for j, (p, q) in enumerate(zip(start, end))
                          if K - q + 12 * (q - p) < threshold), len(start))
                t = 1
                while 12 ** (t - 1) < threshold * 11 ** (t - 1):
                    t += 1
                assert K - i >= threshold - t
                checks += 1
    # Maximal integer deficit sequence, including the range with a nontrivial bound.
    for k in range(2, 10001):
        deficit = (5*k+1)//2
        steps = 0
        while deficit > 0:
            deficit -= (deficit + 11) // 12
            steps += 1
        assert 12 ** (steps - 1) <= (5*k+1)//2 * 11 ** (steps - 1)
    print("layer patterns, integer deficit sequences", checks, 9999)


if __name__ == "__main__":
    all_graphs()
    tree_check()
    layer_check()
