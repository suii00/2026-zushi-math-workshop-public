"""Replay ordinary jumps that place alternating segments on all long paths."""

from itertools import combinations
from random import Random


def radius(total):
    a, b, j = 0, 1, 3
    while a < total:
        a, b, j = b, a + b, j + 1
    return j


def threshold(n, s):
    b = 1
    while b < 4 * radius(n + s * (b + 1)) + 223:
        b += 1
    return b


def components(adj):
    rest, out = set(adj), []
    while rest:
        todo = [rest.pop()]
        part = set(todo)
        while todo:
            v = todo.pop()
            fresh = adj[v] & rest
            part.update(fresh)
            rest.difference_update(fresh)
            todo.extend(fresh)
        out.append(part)
    return out


def check(n, edges, extended, root, rng):
    b = threshold(n, len(edges))
    lengths = [b + rng.randrange(2) if e in extended else 0 for e in edges]
    total = n + sum(lengths)
    adj = {j: set() for j in range(total)}

    def link(u, v):
        adj[u].add(v)
        adj[v].add(u)

    for (u, v), length in zip(edges, lengths, strict=True):
        if not length:
            link(u, v)
    parts = components({j: set(adj[j]) for j in range(n)})
    who = {i: part for part in parts for i in part}
    live = set(who[root])
    paths = []
    start = n
    for (u, v), length in zip(edges, lengths, strict=True):
        if length:
            path = [u, *range(start, start + length), v]
            paths.append(path)
            start += length
            for i, j in zip(path, path[1:]):
                link(i, j)

    pegs = set(adj) - {root}
    word = []

    def jump(a, mid, c):
        assert a in adj[mid] and c in adj[mid] and a != c
        assert a in pegs and mid in pegs and c not in pegs
        pegs.remove(a)
        pegs.remove(mid)
        pegs.add(c)
        word.append((a, mid, c))

    def finish(part):
        assert part - pegs
        while True:
            for mid in sorted(part & pegs):
                around = adj[mid] & part
                if around & pegs and around - pegs:
                    jump(min(around & pegs), mid, min(around - pegs))
                    break
            else:
                return

    pending = list(paths)
    while pending:
        i = next(j for j, path in enumerate(pending)
                 if path[0] in live or path[-1] in live)
        path = pending.pop(i)
        if path[0] not in live:
            path = path[::-1]
        a, z = path[0], path[-1]
        finish(who[a])
        if a in pegs:
            jump(path[1], a, min((adj[a] & who[a]) - pegs))
            at = 1
        else:
            jump(path[2], path[1], a)
            at = 2
        who[a].update(path[1:at + 1])
        while at + 2 < len(path) - 1:
            jump(path[at + 2], path[at + 1], path[at])
            at += 2
        who[z].update(path[at:-1])
        live.update(who[z])
        assert who[a] - pegs and who[z] - pegs
    for part in parts:
        finish(part)
    assert all(not (adj[j] & pegs) for j in pegs)
    assert len(word) + 1 <= n + sum(k // 2 + 3 for k in lengths if k)

    # Read the moves again from the same initial hole, retain only their
    # centers, and test a long one-way alternating sequence near each middle.
    replay = [True] * total
    replay[root] = False
    centered = [[] for _ in range(total)]
    for a, mid, c in word:
        assert replay[a] and replay[mid] and not replay[c]
        replay[a] = replay[mid] = False
        replay[c] = True
        centered[mid].append(c)
    for path in paths:
        i = len(path) // 2
        region = path[i - 10:i + 11]
        assert any(all(
            centered[v] == ([v + sign] if j % 2 == bit else [])
            and replay[v] == (j % 2 != bit)
            for j, v in enumerate(region))
            for sign in (-1, 1) for bit in (0, 1))
    return len(paths), len(word)


def main():
    rng = Random(314159)
    for n in range(2, 11):
        possible = list(combinations(range(n), 2))
        cases = []
        if n <= 3:
            for size in range(n - 1, len(possible) + 1):
                for edges in combinations(possible, size):
                    for k in range(1, size + 1):
                        for extended in combinations(edges, k):
                            for root in range(n):
                                cases.append((edges, extended, root))
        else:
            for _ in range(15):
                edges = sorted({(rng.randrange(i), i) for i in range(1, n)}
                               | {e for e in possible if rng.randrange(3) == 0})
                cases.append((edges, rng.sample(edges, rng.randint(1, len(edges))),
                              rng.randrange(n)))
        paths = jumps = 0
        for edges, extended, root in cases:
            p, w = check(n, edges, extended, root, rng)
            paths += p
            jumps += w
        print(n, len(cases), paths, jumps)


if __name__ == "__main__":
    main()
