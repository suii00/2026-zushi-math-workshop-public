"""Independent labelled checks for TriangleCover.md."""

from itertools import combinations, combinations_with_replacement, permutations
from sys import stdin

from check_simplicial_pairs_small import (
    NONE, WORDS, bits, clique, endpoint, numbers, play
)


def projection():
    # Occupied bits 1=h, 2=x, 4=y. Keep the words sent to two children.
    codes = {word: i for i, word in enumerate(WORDS)}
    w = len(codes)
    d = 2*w
    scores = [[NONE]*d for _ in range(d)]
    queue = [(s, "", "", False) for s in (3, 5, 6)]
    seen = set()
    for s, a, b, visit in queue:
        if a not in codes or b not in codes:
            continue
        visit |= not s & 1
        if (s, a, b, visit) in seen:
            continue
        seen.add((s, a, b, visit))
        if visit:
            i, j = codes[a], codes[b]
            g = 2*(s & 1)-1-4*(s & 6).bit_count()
            if not s & 1:
                scores[i+w][j] = max(scores[i+w][j], g+4)
                scores[i][j+w] = max(scores[i][j+w], g+4)
                if s:
                    g += 4
            scores[i][j] = max(scores[i][j], g)

        for x, y, z in permutations((1, 2, 4)):
            if s & x and s & y and not s & z:
                queue.append((s-x-y+z, a, b, visit))

        def send(t, char):
            queue.append((t, a+char, b, visit))
            queue.append((t, a, b+char, visit))

        if not s & 1:
            send(s+1, "U")
            continue
        send(s-1, "D")
        for x in (2, 4):
            if s & x:
                send(s-1-x, "R")
            else:
                send(s-1+x, "S")
        queue.append((s-1, a+"R", b+"S", visit))
        queue.append((s-1, a+"S", b+"R", visit))
    return scores


def compare():
    data = []
    w = len(WORDS)
    for i in range(2*w):
        flag, j = divmod(i, w)
        row = [i]
        for opening in (False, True):
            x = endpoint(WORDS[j], flag, opening)
            row.append(x-2*flag if x != NONE else x)
        data.append(row)
    for i, row in enumerate(projection()):
        data.extend([i, j, x] for j, x in enumerate(row))
    assert [list(map(int, line.split())) for line in stdin] == data
    print("projections", 4*w+4*w*w)


def independent(g, s):
    return all(not g[u] & s for u in bits(s))


def verify(g, a):
    full = sum(g)
    alpha, nu = numbers(g, full)
    if alpha != a:
        return None
    f = play(g, full)
    assert alpha >= f and 2*f >= alpha
    return len(g), alpha, nu, f


def cycles(m):
    adj = {1 << i: 0 for i in range(4*m)}
    for i in range(2*m):
        clique(adj, (1 << i, 1 << ((i+1) % (2*m))))
    for i in range(m):
        clique(adj, [1 << j for j in
                     (2*i, 2*i+1, 2*m+i, 3*m+i)])
        for off in (2*m, 3*m):
            clique(adj, (1 << (off+i), 1 << (off+(i+1) % m)))
    assert not any(all(adj[u] & v for u, v in combinations(bits(s), 2))
                   for s in adj.values())
    result = verify(adj, m)
    assert result and result[2] == 2*m
    return result


def attach(core, targets, roots, mode):
    k = len(core)
    adj = dict(core)
    tips = [1 << j for j in range(k, k+6)]
    adj.update({v: 0 for v in tips})
    for i, h in enumerate(roots):
        x, y = tips[2*i:2*i+2]
        clique(adj, (x, y, h))
        if mode == 0:
            # Both tips meet every core vertex, no links between pairs.
            for t in core:
                clique(adj, (x, y, t))
        if mode == 1:
            # One tip of each pair meets every point outside the target.
            for v in bits(sum(core)-targets):
                clique(adj, (v, y))
    if mode:
        for h in set(roots):
            clique(adj, [u for i, u in enumerate(tips) if roots[i//2] == h])
    if mode == 1:
        clique(adj, tips[::2])
        clique(adj, tips[1::2])
    if mode == 2:
        # Make the same two cliques, link each tip to all neighbours of h.
        clique(adj, tips[::2])
        clique(adj, tips[1::2])
        for i, h in enumerate(roots):
            for v in bits(core[h]):
                clique(adj, (v, tips[2*i], tips[2*i+1]))
    return verify(adj, targets.bit_count())


def small(k):
    vertices = [1 << i for i in range(k)]
    pairs = list(combinations(vertices, 2))
    cores = valid = even = empty_w = exact = 0
    for mask in range(1 << len(pairs)):
        g = {v: 0 for v in vertices}
        for i, pair in enumerate(pairs):
            if mask >> i & 1:
                clique(g, pair)
        seen = 1
        for _ in range(k):
            for v in bits(seen):
                seen |= g[v]
        if seen != sum(g):
            continue
        a, b = numbers(g, seen)
        if a+b != k:
            continue
        cores += 1
        for choice in combinations(vertices, a):
            targets = sum(choice)
            w = sum(x for x in bits(seen-targets)
                    if (targets & g[x]).bit_count() == 1)
            if not independent(g, targets) or not independent(g, w):
                continue
            for roots in combinations_with_replacement(choice, 3):
                for mode in range(3):
                    info = attach(g, targets, roots, mode)
                    if info is None:
                        continue
                    valid += 1
                    even += len(set(roots)) == 2
                    empty_w += not w
                    exact += info[0]-info[1]-info[2] == 3
    return cores, valid, even, empty_w, exact


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    compare()
    for k in range(1, 6):
        print("core", k, small(k))
    for m in (3, 4):
        print("cycle", m, cycles(m))
