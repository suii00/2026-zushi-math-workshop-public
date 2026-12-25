"""Local graph enumeration and direct replay of the two-extra-vertex rule."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations


def board(n, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    return adj


def jumps(adj):
    return [(a, b, c) for b, row in enumerate(adj) for a, c in permutations(row, 2)]


def legal(p, jump):
    a, b, c = jump
    return p >> a & p >> b & 1 and not (p >> c & 1)


def move(p, jump):
    return p ^ sum(1 << i for i in jump)


def reachable(adj, init, target):
    options = jumps(adj)
    todo = [init]
    seen = set(todo)
    for p in todo:
        if p == target:
            return True
        for j in options:
            if legal(p, j):
                y = move(p, j)
                if y not in seen:
                    todo.append(y)
                    seen.add(y)
    return False


def module(n, edges):
    # Vertices 0,1 are the ends of the old edge.
    # Vertices 2,...,n+1 are new. Vertex n+2 is a temporarily used hole.
    s = (1 << (n+2)) - 4
    adj = board(n+2, [(0, 1), *edges])
    for i in [0, 1]:
        if not reachable(adj, s+(1 << i), 1 << i):
            return False
        if not reachable(adj, s, 1 << i):
            return False
        g = board(n+3, [(0, 1), *edges, (1-i, n+2)])
        if not reachable(g, s+3, 1 << i):
            return False
    return True


def minimal(n):
    points = range(n+2)
    edges = list(combinations(points, 2))[1:]
    kept = []
    for k in range(len(edges)+1):
        for choice in combinations(edges, k):
            if not any(t.issubset(choice) for t in kept) and module(n, choice):
                kept.append(set(choice))
    def canonical(t):
        return min(tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in t))
                   for q in [(0, 1), (1, 0)]
                   for r in permutations(range(2, n+2)) for p in [q+r])
    classes = sorted({canonical(t) for t in kept})
    print("modules", n, len(kept), len(classes), classes)
    return classes


def check_graph(n, edges, count):
    g = board(n, edges)
    todo = [0]
    for i in todo:
        todo.extend(g[i] - set(todo))
    if len(todo) != n:
        return
    count["connected"] += 1
    full = (1 << n) - 1
    independent = [t for t in range(1, full)
                   if all(not (t >> i & t >> j & 1) for i, j in edges)]

    @cache
    def rank(x, h):
        if not x or not h:
            return 0
        r = x & -x
        return max([rank(x-r, h)] +
                   [1+rank(x-r, h ^ (1 << v))
                    for v in g[r.bit_length()-1] if h >> v & 1])

    def score(p, t):
        return (p & t).bit_count() - 2 * ((p & ~t).bit_count() - rank(p & ~t, t & ~p))

    options = jumps(g)
    # Retain every legal history. Only moves, not terminality, are required.
    histories = [([full ^ (1 << v)], []) for v in range(n)]
    for states, path in histories:
        p = states[-1]
        for j in options:
            if legal(p, j):
                histories.append((states+[move(p, j)], path+[j]))
    count["histories"] += len(histories)
    x, y = n, n+1
    for s, u in edges:
        for i, b in [(s, u), (u, s)]:
            valid = set(jumps(board(n+2, edges+[(x, b), (y, i), (x, y)])))
            goals = [t for t in independent if (t >> i & 1) and not (t >> b & 1)]
            for states, path in histories:
                p = states[-1]
                sep = next((k for k, z in enumerate(states)
                            if (z >> i ^ z >> b) & 1), None)
                hits = {v: next(((k, a) for k, z in enumerate(states)
                                for a in g[v] if not (z >> a & 1)), None) for v in [b, i]}
                for t in goals:
                    k = len(path)
                    if sep is not None:
                        k = sep
                        add = ([(y, i, b), (x, b, i)] if states[k] >> i & 1 else
                               [(x, b, i), (y, i, b)])
                        case = "separated"
                    elif not (p >> i & 1):
                        add = [(x, y, i)]
                        h, e = t & ~p, p & ~t
                        c = next((v for v in g[i] if e >> v & 1 and
                                  1+rank(e ^ (1 << v), h ^ (1 << i)) == rank(e, h)), None)
                        if c is not None:
                            add.append((c, i, b))
                        case = "vacant reserved" if c is not None else "vacant free"
                    elif hits[b]:
                        k, a = hits[b]
                        add = [(x, b, a), (y, i, b), (a, b, i)]
                        case = "full keep i"
                    elif hits[i]:
                        k, a = hits[i]
                        add = [(y, i, a), (x, b, i), (a, i, b)]
                        case = "full keep b"
                    else:
                        count["not activated"] += 1
                        continue
                    z = states[0] | (3 << n)
                    for j in path[:k]+add+path[k:]:
                        if j not in valid or not legal(z, j):
                            raise ValueError((edges, t, i, b, path, add, z, j))
                        z = move(z, j)
                    if z > full or score(z, t) < score(p, t):
                        raise ValueError((edges, t, i, b, p, z))
                    count[case] += 1
    rank.cache_clear()


def main():
    expected = [
        [((0, 2), (1, 3), (2, 3))],
        [((0, 2), (0, 3), (1, 2), (1, 3), (2, 4)),
         ((0, 2), (0, 3), (1, 2), (1, 4), (2, 3), (2, 4)),
         ((0, 2), (0, 3), (1, 2), (1, 4), (2, 3), (3, 4))]]
    for n in [2, 3]:
        if minimal(n) != expected[n-2]:
            raise ValueError(n)
    count = Counter()
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        for k in range(n-1, len(pairs)+1):
            for edges in combinations(pairs, k):
                check_graph(n, list(edges), count)
        print(n, dict(count), flush=True)


if __name__ == "__main__":
    main()
