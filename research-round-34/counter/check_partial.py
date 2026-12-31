"""Reroute white jumps when only some of the triangles are marked."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check_third import graph, vertices


STAT = Counter()


def play(r, x, hood):
    t, n = 3 * r, 3 * r + x
    area, full = (1 << t) - 1, (1 << n) - 1
    outside = full ^ area
    groups = [7 << (3 * i) for i in range(r)]
    assert len(hood) == n
    for w, row in enumerate(hood):
        assert 0 <= row <= full and row >> w & 1
        assert (row & area).bit_count() <= 1
    paths = {}  # group -> (mark, list of whites starting with the source)

    def check():
        free, ends = outside, 0
        counts = [0] * t
        for g, (y, path) in paths.items():
            assert g in groups and g >> y & 1 and hood[path[0]] >> y & 1
            assert path[0] == y or path[0] in path[2:]
            for w, v in zip(path, path[1:]):
                assert free >> v & 1 and w != v and hood[w] >> v & 1
                free ^= 1 << v
            ends |= 1 << path[-1]
        assert ends.bit_count() == len(paths)
        for w in vertices(ends):
            assert not (hood[w] & free)
            for v in vertices(hood[w] & area):
                counts[v] += 1
        return free, ends, counts

    def score(h):
        p = ell = 0
        for g in groups:
            if g in paths:
                p += h[paths[g][0]] > 0
            else:
                a = sum(h[v] for v in vertices(g))
                p += a > 0
                ell += a >= 2
        return p, ell, len(paths)

    def extend(path, free):
        while hood[path[-1]] & free:
            v = next(vertices(hood[path[-1]] & free))
            path.append(v)
            free ^= 1 << v

    def add(g):
        free, old, h = check()
        assert g not in paths
        y = max(vertices(g), key=h.__getitem__)
        path = [y]
        extend(path, free)
        paths[g] = y, path
        assert old & check()[1] == old
        STAT["add"] += 1

    def release(g):
        free, ends, h = check()
        _, orphan = paths.pop(g)
        changed = set()
        while True:
            w = orphan[-1]
            assert ends >> w & 1
            j = next((j for j in range(1, len(orphan))
                      if any(hood[p[-1]] >> orphan[j] & 1 for _, p in paths.values())), None)
            if j is None:
                STAT["discard"] += 1
                break
            target = next(p for _, p in paths.values() if hood[p[-1]] >> orphan[j] & 1)
            i = next((i for i in range(1, j) if hood[w] >> orphan[i] & 1), None)
            if i is None:
                target.extend(orphan[j:])
                STAT["suffix"] += 1
                break
            label = hood[w] & area
            owner = next((g for g in groups if label & g), None)
            if owner is not None:
                y = label.bit_length() - 1
                cycle = [w] + orphan[i:]
                assert len(cycle) >= 3 and cycle[0] == cycle[-1]
                if owner not in paths:
                    paths[owner] = y, cycle
                    STAT["inactive"] += 1
                    break
                if paths[owner][0] == y and h[y] == 1:
                    assert owner not in changed
                    changed.add(owner)
                    free |= sum(1 << v for v in orphan[1:i])
                    _, orphan = paths[owner]
                    paths[owner] = y, cycle
                    STAT["redirect"] += 1
                    continue
            target.extend(orphan[j:])
            free |= sum(1 << v for v in orphan[1:j])
            assert hood[target[-1]] & free
            extend(target, free)
            STAT["back"] += 1
            break
        assert (ends & ~check()[1]).bit_count() <= 2

    while True:
        _, _, h = check()
        before = score(h)
        weak = next((g for g in groups if g not in paths
                     and sum(h[v] for v in vertices(g)) < 2), None)
        crowded = next((g for g in groups if g in paths and h[paths[g][0]] == 0
                        and sum(h[v] for v in vertices(g)) >= 2), None)
        if weak is not None:
            add(weak)
        elif crowded is not None:
            release(crowded)
            STAT["drop"] += 1
        else:
            break
        now = score(check()[2])
        assert now > before
        if now[0] == before[0] and now[1] > before[1]:
            STAT["neutral"] += 1
    p, ell, active = before
    assert ell == r - active and ell <= p
    for g in groups:
        if g not in paths:
            add(g)
    free, ends, h = check()
    d = sum(all(h[v] for v in vertices(g ^ (1 << y))) for g, (y, _) in paths.items())
    assert score(h)[0] >= p and d <= p + ell and p + 2 * d <= r
    assert 5 * (d - p) <= r
    STAT["positive"] += d > p

    # Rebuild undirected adjacency; physically execute only the final routes.
    black = graph(n, (e for g in groups for e in combinations(vertices(g), 2)))
    row = list(black) + hood
    for w, adjacent in enumerate(hood):
        for v in vertices(adjacent):
            row[v] |= 1 << (w + n)
    state = full

    def jump(a, b, c):
        nonlocal state
        assert len({a, b, c}) == 3 and row[a] >> b & 1 and row[b] >> c & 1
        assert state >> a & 1 and state >> b & 1 and not (state >> c & 1)
        state ^= (1 << a) | (1 << b) | (1 << c)
        STAT["moves"] += 1

    keep = 0
    for g, (y, path) in paths.items():
        a, b = sorted(vertices(g ^ (1 << y)), key=h.__getitem__)
        jump(b, y, path[0] + n)
        for w, v in zip(path, path[1:]):
            jump(w + n, v, v + n)
        keep |= 1 << a
    assert state == (ends << n) | free | keep
    assert not (ends & keep)
    STAT["boards"] += 1


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for r, x in [(1, 2), (2, 1)]:
        STAT.clear()
        t = 3 * r
        private = [[(1 << j) | (k << t) for k in range(1 << x)] for j in range(t)]
        contacts = [0] + [1 << j for j in range(t)]
        other = [[c | (k << t) for c in contacts for k in range(1 << x) if k >> j & 1]
                 for j in range(x)]
        for hood in product(*private, *other):
            play(r, x, list(hood))
        print("all", r, x, STAT["boards"], STAT["moves"])
    STAT.clear()

    def example(r, x, name, links):
        h = [1 << i for i in range(3 * r + x)]
        for i, j in links:
            h[i] |= 1 << j
        old = STAT[name]
        play(r, x, h)
        assert STAT[name] > old

    example(4, 5, "back", [(0, 12), (12, 13), (13, 14), (14, 12), (3, 13),
                            (6, 15), (15, 1), (9, 16), (16, 2)])
    example(3, 3, "inactive", [(0, 9), (9, 10), (10, 9), (10, 1),
                               (3, 11), (11, 2), (6, 10)])
    example(4, 4, "redirect", [(0, 12), (12, 13), (13, 12), (13, 3),
                               (3, 14), (14, 1), (6, 15), (15, 2), (9, 13)])
    # A possible last step with d=2 and p=1 in five triangles.
    example(5, 8, "positive", [(0, 15), (15, 16), (16, 17), (17, 15), (15, 0),
                               (3, 18), (18, 3), (18, 16), (6, 19), (19, 1),
                               (9, 20), (20, 2), (12, 21), (21, 4),
                               (0, 22), (1, 22), (2, 22), (22, 5)])
    rng = Random(4137)
    for r in range(2, 9):
        t = 3 * r
        for _ in range(300):
            x = rng.randrange(13)
            h = [(1 << i) | (rng.randrange(1 << x) << t) for i in range(t)]
            h.extend((1 << (t + i)) | (rng.randrange(1 << x) << t)
                     | (1 << rng.randrange(t)) for i in range(x))
            play(r, x, h)
    keys = ["boards", "moves", "add", "drop", "discard", "suffix", "inactive",
            "redirect", "back", "neutral"]
    assert all(STAT[k] for k in keys)
    print("sample", *(STAT[k] for k in keys), STAT["positive"])


if __name__ == "__main__":
    main()
