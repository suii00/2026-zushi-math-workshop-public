"""Check fixed black pairs by direct enumeration, without alternating paths."""

from functools import cache
from itertools import combinations, permutations


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


@cache
def catalogue(n):
    edges = tuple(combinations(range(n), 2))
    bit = {(a, b): 1 << i for i, (a, b) in enumerate(edges)}
    bit.update({(b, a): m for (a, b), m in tuple(bit.items())})
    full = (1 << n) - 1
    internal = [
        sum(bit[e] for e in combinations(vertices(x), 2)) for x in range(full + 1)
    ]
    return edges, bit, full, internal


@cache
def matchings(n, mask):
    """All matchings, allowing vertices to be missed."""
    if not mask:
        return ((0, 0),)
    _, bit, _, _ = catalogue(n)
    a = next(vertices(mask))
    tail = mask ^ (1 << a)
    answer = list(matchings(n, tail))
    for b in vertices(tail):
        for edges, covered in matchings(n, tail ^ (1 << b)):
            answer.append((edges | bit[a, b], covered | (1 << a) | (1 << b)))
    return tuple(answer)


@cache
def factors(n, mask):
    """All partitions into edges and simple odd cycles, including their edges."""
    if not mask:
        return ((0, ()),)
    _, bit, _, _ = catalogue(n)
    a = next(vertices(mask))
    tail = mask ^ (1 << a)
    answer = []
    for size in (1, *range(2, tail.bit_count() + 1, 2)):
        for seq in permutations(vertices(tail), size):
            if size > 1 and seq[0] > seq[-1]:
                continue
            block = (a,) + seq
            left = tail ^ sum(1 << b for b in seq)
            use = bit[a, seq[0]]
            if size > 1:
                use = sum(bit[b, c] for b, c in zip(block, seq + (a,)))
            for rest, parts in factors(n, left):
                answer.append((use | rest, (block,) + parts))
    return tuple(answer)


def check(n, graph):
    edges, bit, full, internal = catalogue(n)
    stable = [x for x in range(full + 1) if not graph & internal[x]]
    alpha = max(x.bit_count() for x in stable)
    sets = [x for x in stable if x.bit_count() == alpha]
    matches = [(m, c) for m, c in matchings(n, full) if m & graph == m]
    nu = max(m.bit_count() for m, _ in matches)
    r = n - 2 * nu
    pairs = checked = 0
    ordinary = {}
    covered_sets = set()
    for white in sets:
        for m, covered in matches:
            if m.bit_count() != nu or white & covered != white:
                continue
            pairs += 1
            covered_sets.add(white)
            black_pairs = m & internal[full ^ white]
            assert black_pairs.bit_count() == nu - alpha
            deleted = 0
            for i in vertices(black_pairs):
                a, b = edges[i]
                deleted |= (1 << a) | (1 << b)
            ordinary.setdefault(deleted, 0)
            keep = full ^ deleted
            assert max(x.bit_count() for x in stable if x & deleted == 0) == alpha
            assert max(h.bit_count() for h, c in matches if c & deleted == 0) == alpha
            found = False
            for use, blocks in factors(n, keep):
                if use & graph != use:
                    continue
                found = True
                checked += 1
                assert sum(len(p) > 2 for p in blocks) == r
                for p in blocks:
                    if len(p) == 2:
                        ordinary[deleted] |= (1 << p[0]) | (1 << p[1])
                    assert sum((white >> v) & 1 for v in p) == len(p) // 2
            assert found
    has_factor = any(use & graph == use for use, _ in factors(n, full))
    assert covered_sets == (set(sets) if has_factor else set())
    for deleted, eligible in ordinary.items():
        options = [x for x in sets if not x & deleted]
        for star in options:
            best = min((x & star).bit_count() for x in options)
            for white in options:
                if (white & star).bit_count() != best:
                    continue
                for b in vertices(eligible & ~white):
                    if sum(bool(bit[b, v] & graph) for v in vertices(white)) == 1:
                        assert (star >> b) & 1
    return pairs, checked, int(bool(pairs) and r > 0 and nu > alpha)


def cliques(sizes):
    n = sum(sizes)
    _, _, _, internal = catalogue(n)
    used = graph = 0
    for k in sizes:
        graph |= internal[((1 << k) - 1) << used]
        used += k
    return n, graph


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    for n in range(7):
        graph_count = 1 << len(catalogue(n)[0])
        counts = [0, 0, 0]
        for graph in range(graph_count):
            for j, value in enumerate(check(n, graph)):
                counts[j] += value
        print(n, graph_count, *counts)
    n, graph = cliques((5, 3))
    print("K5 + K3", *check(n, graph))


if __name__ == "__main__":
    main()
