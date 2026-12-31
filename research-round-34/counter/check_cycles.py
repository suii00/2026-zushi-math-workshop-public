"""Construct the markings after removing cycles with triangle contacts."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check_third import graph, vertices


STAT = Counter()


def routes(selected, white, old, outside):
    """The first white on a route is the hole assigned to the current mark."""
    area = sum(selected)
    paths = {}
    assert not (old & outside) and not (area & (old | outside))
    assert all(not (white[w] & outside) for w in vertices(old))

    def validate():
        used = area | old
        ends = old
        for g, path in paths.items():
            assert g in selected and g >> path[0] & 1
            for w, v in zip(path, path[1:]):
                assert outside >> v & 1 and not (used >> v & 1) and white[w] >> v & 1
                used |= 1 << v
            ends |= 1 << path[-1]
        assert ends.bit_count() == old.bit_count() + len(paths)
        free = outside & ~used
        assert all(not (white[w] & free) for w in vertices(ends))
        return ends, free

    def counts():
        ends, _ = validate()
        return {v: sum(white[w] >> v & 1 for w in vertices(ends))
                for v in vertices(area)}

    def add(g, y):
        before, free = validate()
        assert g not in paths
        path = [y]
        while white[path[-1]] & free:
            v = next(vertices(white[path[-1]] & free))
            path.append(v)
            free ^= 1 << v
        paths[g] = path
        after, remaining = validate()
        assert after & before == before and remaining == free

    def remove(g):
        before, free = validate()
        path = paths.pop(g)
        for j in range(1, len(path)):
            entry = next((p for p in paths.values()
                          if white[p[-1]] >> path[j] & 1), None)
            if entry is not None:
                entry.extend(path[j:])
                STAT["suffix"] += 1
                if white[entry[-1]] & free:
                    assert not (white[entry[-1]] & area)
                    STAT["back"] += 1
                while white[entry[-1]] & free:
                    v = next(vertices(white[entry[-1]] & free))
                    entry.append(v)
                    free ^= 1 << v
                break
            free |= 1 << path[j]
        after, _ = validate()
        assert sum(bool(white[w] & area) for w in vertices(before & ~after)) <= 1
        STAT["drops"] += 1

    def potential(h):
        return sum(h[paths[g][0]] if g in paths else max(h[v] for v in vertices(g))
                   for g in selected)

    def restore():
        h = counts()
        for g in selected:
            if g not in paths:
                add(g, max(vertices(g), key=h.get))

    # Begin with arbitrary marks so that an improvement is actually exercised.
    for g in selected:
        add(g, next(vertices(g)))
    while True:
        h = counts()
        base = potential(h)
        debt = sum(min(h[v] for v in vertices(g ^ (1 << paths[g][0])))
                   for g in selected)
        if debt <= base:
            assert 3 * debt <= len(selected) + old.bit_count()
            ends, free = validate()
            return paths, ends, free
        while True:
            available = [g for g in paths if all(h[v] > h[paths[g][0]]
                         for v in vertices(g ^ (1 << paths[g][0])))]
            assert available
            remove(available[0])
            h = counts()
            assert potential(h) >= base
            if potential(h) > base:
                break
            STAT["neutral"] += 1
        restore()
        assert potential(counts()) > base
        STAT["gains"] += 1


def cycle(hood, active, outside):
    # Breadth first search from an outside vertex whose white has a label.
    for x in vertices(outside):
        if not (hood[x] & active):
            continue
        seen = 1 << x
        queue = [[x]]
        for path in queue:
            if len(path) >= 2 and hood[path[-1]] >> x & 1:
                return path[1:] + [x]
            for y in vertices(hood[path[-1]] & outside & ~seen):
                seen |= 1 << y
                queue.append(path + [y])
    return None


def play(q, x, r, hood):
    t = 3 * q
    n = t + x
    u = q + r
    area = (1 << t) - 1
    full = (1 << n) - 1
    outside = full ^ area
    groups = [7 << (3 * i) for i in range(q)]
    assert len(hood) == n + r
    for w, neighbors in enumerate(hood):
        assert 0 <= neighbors <= full and (neighbors & area).bit_count() <= 1
        assert neighbors >> w & 1 if w < n else neighbors <= area
    black = graph(n, (e for g in groups for e in combinations(vertices(g), 2)))
    row = list(black) + hood
    for w, neighbors in enumerate(hood):
        for v in vertices(neighbors):
            row[v] |= 1 << (w + n)
    initial = ((1 << r) - 1) << n
    old = initial
    marked = {}
    paths = {}
    selected = groups[:]
    exits = 0
    while (part := cycle(hood, sum(selected), outside)) is not None:
        v = part[-1]
        y = next(vertices(hood[v] & area))
        g = next(g for g in selected if g >> y & 1)
        selected.remove(g)
        marked[g] = y
        assert len(part) >= 2 and len(set(part)) == len(part)
        path = [v] + part
        outside ^= sum(1 << z for z in part)
        if hood[v] & outside:
            exits += 1
        while hood[path[-1]] & outside:
            w = next(vertices(hood[path[-1]] & outside))
            outside ^= 1 << w
            path.append(w)
        old |= 1 << path[-1]
        paths[g] = path
    STAT["cycles"] += len(marked)
    STAT["exits"] += exits
    assert 3 * exits <= x
    normal, whites, outside = routes(selected, hood, old, outside)
    paths.update(normal)
    marked.update({g: p[0] for g, p in normal.items()})
    assert len(paths) == q and whites.bit_count() == u

    def hits(v):
        return (row[v] & (whites << n)).bit_count()

    state = full | (initial << n)

    def jump(i, j, k):
        nonlocal state
        assert len({i, j, k}) == 3 and row[i] >> j & 1 and row[j] >> k & 1
        assert state >> i & 1 and state >> j & 1 and not (state >> k & 1)
        state ^= (1 << i) | (1 << j) | (1 << k)
        STAT["moves"] += 1

    keep = 0
    n_hits = both = 0
    for g, path in paths.items():
        y = marked[g]
        a, b = sorted(vertices(g ^ (1 << y)), key=hits)
        n_hits += hits(a) + hits(b)
        both += int(hits(a) > 0)
        jump(b, y, path[0] + n)
        for w, v in zip(path, path[1:]):
            jump(w + n, v, v + n)
        keep |= 1 << a
    assert state == (whites << n) | outside | keep
    assert n_hits + both <= u + exits
    STAT["boards"] += 1


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    # Each triangle white can meet an arbitrary subset of the three outsiders.
    # The outside labels 3 and 4 form a directed 2-cycle with an optional exit.
    for a in (0, 1):
        STAT.clear()
        for mask in product(range(8), repeat=3):
            for label in product((0, 1, 2, 4), repeat=3):
                h = [(1 << v) | (mask[v] << 3) for v in range(3)]
                h += [label[0] | 24 | (a << 5), label[1] | 24, label[2] | 32]
                play(1, 3, 0, h)
        print("all", a, STAT["boards"], STAT["moves"], STAT["cycles"], STAT["exits"])
    STAT.clear()
    # One removal is neutral and one is profitable.
    h = [1 << i for i in range(7)] + [1 << j for j in (1, 2, 4, 5)]
    h[0] |= 1 << 6
    h[3] |= 1 << 6
    play(2, 1, 4, h)
    assert STAT["neutral"] and STAT["suffix"] and STAT["gains"]
    # The end of a deleted route sees its own prefix. It has no triangle label.
    h = [1 << i for i in range(9)] + [1 << j for j in (1, 2, 4, 5)]
    for i, v in [(0, 6), (3, 7), (6, 7), (7, 8), (8, 6)]:
        h[i] |= 1 << v
    play(2, 3, 4, h)
    assert STAT["back"]
    rng = Random(31009)
    for q in range(1, 8):
        for _ in range(300):
            r, x = rng.randrange(4 * q + 1), rng.randrange(12)
            t = 3 * q
            h = [(1 << i) | (rng.randrange(1 << x) << t) for i in range(t)]
            h.extend((1 << (t + i)) | (rng.randrange(1 << x) << t)
                     | (1 << rng.randrange(t)) for i in range(x))
            h.extend(1 << rng.randrange(t) for i in range(r))
            play(q, x, r, h)
    keys = ["boards", "moves", "cycles", "exits", "drops", "suffix", "back",
            "neutral", "gains"]
    assert all(STAT[k] for k in keys)
    print("sample", *(STAT[k] for k in keys))


if __name__ == "__main__":
    main()
