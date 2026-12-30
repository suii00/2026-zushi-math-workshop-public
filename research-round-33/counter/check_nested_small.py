"""問題13　任意の異なる二点を指定し、初期穴 {x}, {x,y} で和集合を直接検査する。"""
from functools import cache
from itertools import combinations, permutations


def connected_block(n, edges):
    # 極大クリークと各点の所属関係が木になることを調べる。
    reached = {0}
    for _ in range(n):
        for a, b in edges:
            if a in reached or b in reached:
                reached.update((a, b))
    if len(reached) < n:
        return False
    seen = []
    for size in range(n, 1, -1):
        for group in combinations(range(n), size):
            if all(e in edges for e in combinations(group, 2)):
                part = set(group)
                if not any(part <= bigger for bigger in seen):
                    seen.append(part)
    return sum(len(part) - 1 for part in seen) == n - 1


def check(n, edges, sample=None):
    board = (1 << n) - 1
    adj = [[] for _ in range(n)]
    pairs = []
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
        pairs.append((1 << a) | (1 << b))

    @cache
    def independent(s):
        return not any(s & p == p for p in pairs)

    @cache
    def alpha(s):
        if not s:
            return 0
        v = s.bit_length() - 1
        t = s ^ (1 << v)
        return max(alpha(t), 1 + alpha(t & ~sum(1 << u for u in adj[v])))

    moves = [((1 << a) | (1 << b), 1 << c)
             for b in range(n) for a, c in permutations(adj[b], 2)]

    @cache
    def terminals(s):
        if independent(s):
            return {s}
        out = set()
        for left, right in moves:
            if left & s == left and not right & s:
                out.update(terminals(s ^ left ^ right))
        assert out
        return out

    equal = total = 0
    for x, y in ([sample] if sample else permutations(range(n), 2)):
        if y in adj[x]:
            continue
        p = terminals(board ^ (1 << x))
        q = terminals(board ^ (1 << x) ^ (1 << y))
        best = max((a | b).bit_count() for a in p for b in q)
        assert best >= alpha(board)
        total += 1
        equal += best == alpha(board)
        if sample:
            print("sample", n, x, y, len(p), len(q), alpha(board), best)
    return total, equal


def labelled(n):
    all_edges = tuple(combinations(range(n), 2))
    graphs = total = equal = 0
    for count in range(n - 1, len(all_edges) + 1):
        for edges in combinations(all_edges, count):
            if connected_block(n, set(edges)):
                graphs += 1
                t, e = check(n, edges)
                total += t
                equal += e
    print("labelled", n, graphs, total, equal)


if __name__ == "__main__":
    for n in range(3, 7):
        labelled(n)
    # 道 0,...,9 に星や葉を付けた例。
    edges = [(i, i + 1) for i in range(9)] + [(0, 10), (6, 11), (6, 12), (6, 13),
                                             (13, 14), (13, 15), (7, 16), (7, 17),
                                             (9, 18), (9, 19)]
    check(20, edges, (0, 9))
