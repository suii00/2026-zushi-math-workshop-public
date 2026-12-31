"""次数二をもたない木の一回細分。局所計算と小さい盤を独立に照合する。"""

from functools import cache
from itertools import combinations_with_replacement, permutations, product


TYPES = ((8, 3), (6, 6), (5, 10))


def local():
    pairs = []
    triples = []
    for i, j in combinations_with_replacement(TYPES, 2):
        a = max(i[0] + j[1], i[1] + j[0])
        pairs.append(a)
        assert a - 10 >= 1
    for choices in combinations_with_replacement(TYPES, 3):
        a = max(i[0] + j[1] + k[0] for i, j, k in permutations(choices)) - 13
        b = max(i[1] + j[1] + k[0] for i, j, k in permutations(choices)) - 8
        assert (a >= 6 and b >= 6) or (a >= 5 and b >= 10)
        triples.append((a, b))
    print("local", len(pairs), min(pairs), len(triples), min(triples))


def trees(k):
    # Prüfer 列に一回だけ現れる点がちょうど次数二。
    seen = set()
    for word in product(range(k), repeat=k-2):
        degree = [1 + word.count(i) for i in range(k)]
        if 2 in degree:
            continue
        graph = [set() for _ in range(k)]
        for v in word:
            u = degree.index(1)
            graph[u].add(v)
            graph[v].add(u)
            degree[u] -= 1
            degree[v] -= 1
        u, v = [i for i, d in enumerate(degree) if d == 1]
        graph[u].add(v)
        graph[v].add(u)

        def rooted(x, parent):
            return "(" + "".join(sorted(rooted(y, x) for y in graph[x] if y != parent)) + ")"

        key = min(rooted(i, None) for i in range(k))
        if key not in seen:
            seen.add(key)
            yield graph


def board(tree, extra):
    k = len(tree)
    adj = [[] for _ in tree]
    for i, row in enumerate(tree):
        for j in sorted(row):
            if j < i:
                continue
            adj[i].append(len(adj))
            adj[j].append(len(adj))
            adj.append([i, j])
    for i, row in enumerate(tree):
        for _ in range(int(len(row) == 1) + int(i == extra)):
            adj[i].append(len(adj))
            adj.append([i])
    n = len(adj)
    assert n == 2*k - 1 + sum(len(s) == 1 for s in tree) + int(extra is not None)
    black = (1 << k) - 1
    full = (1 << n) - 1
    jumps = [((1 << i) | (1 << j), 1 << t)
             for j, row in enumerate(adj) for i in row for t in row if i != t]

    @cache
    def shortest(s):
        if not s & black:
            return 0
        # 一手で駒が一個減るから循環しない。n+1 は到達不能。
        best = n + 1
        for a, b in jumps:
            if s & a == a and not s & b:
                best = min(best, 1 + shortest(s ^ a ^ b))
        return best

    for root in range(n):
        leaf = root >= k and len(adj[root]) == 1
        mid = root >= k and not leaf
        if mid:
            word, lower = "U", 5
        else:
            v = adj[root][0] if leaf else root
            if len(tree[v]) % 2:
                word, lower = ("D", 0) if leaf else ("U", 5)
            else:
                word, lower = ("U", 3) if leaf else ("D", 3)
        initial = full ^ (1 << root)
        if word == "U":
            cost = 1 + min(shortest(initial ^ (1 << i)) for i in adj[root])
        else:
            cost = 1 + shortest(initial)
        assert n - 5 * (cost - k) >= lower + int(extra is not None), (tree, extra, root, cost)
    shortest.cache_clear()
    return n


def main():
    local()
    total = roots = 0
    for k in range(2, 8):
        count = 0
        for tree in trees(k):
            count += 1
            for extra in [None, *range(k)]:
                roots += board(tree, extra)
                total += 1
        print("trees", k, count)
    print("boards", total, "roots", roots)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
