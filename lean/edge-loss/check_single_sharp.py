"""Check the six-point lemma of SingleSharp.md on labelled bipartite graphs."""
from functools import cache
from itertools import permutations


def check(c):
    # M = 0,1,2. The remaining c vertices form C.
    n = 3 + c
    edges = [(i, j) for i in range(3) for j in range(3, n)]
    connected = holes = small_m = small_c = 0
    for mask in range(1 << len(edges)):
        adj = [set() for _ in range(n)]
        for bit, (i, j) in enumerate(edges):
            if mask >> bit & 1:
                adj[i].add(j)
                adj[j].add(i)
        seen = {0}
        todo = [0]
        for v in todo:
            for w in adj[v] - seen:
                seen.add(w)
                todo.append(w)
        if len(seen) != n:
            continue
        connected += 1
        jumps = [(1 << i | 1 << j, 1 << k) for j in range(n)
                 for i, k in permutations(adj[j], 2)]

        @cache
        def best(p):
            return max((best(p ^ uv ^ w) for uv, w in jumps
                        if uv & p == uv and not w & p), default=p.bit_count())

        degrees = [len(row) for row in adj]
        for h in range(n):
            holes += 1
            exceptional = (sorted(degrees) in ([1, 1, 1, 2, 3],
                                               [1, 1, 2, 2, 2, 2])
                           and degrees[h] == 2
                           and any(degrees[u] == 1 for u in adj[h]))
            score = best(((1 << n) - 1) ^ (1 << h))
            if (score == 1) != exceptional:
                raise ValueError((adj, h, score, exceptional))
            if exceptional and h < 3:
                small_m += 1
            elif exceptional:
                small_c += 1
        best.cache_clear()
    return connected, holes, small_m, small_c


if __name__ == "__main__":
    for c in range(1, 4):
        print(c, *check(c))
