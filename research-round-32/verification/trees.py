"""根付き木の手数を、合成の不等式を使わず原規則で調べる。"""

from heapq import heappop, heappush
from itertools import permutations


def tree_list(limit):
    """根を除いた後の子の多重集合。同じ大きさの子は登録順。"""
    out = [[], [()]]
    for n in range(2, limit + 1):
        small = [(j, t) for j in range(1, n) for t in out[j]]

        def children(left, start):
            if not left:
                yield ()
                return
            for index in range(start, len(small)):
                k, child = small[index]
                if k > left:
                    break
                for rest in children(left - k, index):
                    yield (child,) + rest

        out.append(list(children(n - 1, 0)))
    return out[1:]


def verify(tree):
    adj = []

    def record(branch):
        i = len(adj)
        adj.append(set())
        for sub in branch:
            j = record(sub)
            adj[i].add(j)
            adj[j].add(i)
        return i

    record(tree)
    n = len(adj)
    full = (1 << n) - 1
    paths = [((1 << i) + (1 << j), 1 << k)
             for j in range(n) for i, k in permutations(adj[j], 2)]
    edges = [(1 << i) + (1 << j) for i in range(n) for j in adj[i] if i < j]

    def independent(s):
        return all(s & edge != edge for edge in edges)

    def shortest(ban_d):
        dist = {full: 0}
        todo = [(0, full)]
        while todo:
            h, s = heappop(todo)
            if dist[s] != h:
                continue
            if independent(s):
                return h

            def add(cost, t):
                if t not in dist or dist[t] > h + cost:
                    dist[t] = h + cost
                    heappush(todo, (h + cost, t))

            if not s & 1:
                add(0, s | 1)
            else:
                if not ban_d:
                    add(1, s - 1)
                for v in adj[0]:
                    add(1, s ^ 1 ^ (1 << v))
            for take, put in paths:
                if s & take == take and not s & put:
                    add(1, s ^ take ^ put)
        raise AssertionError("no independent configuration")

    alpha, avoid = max((s.bit_count(), 1 - (s & 1)) for s in range(full + 1)
                       if independent(s))
    tau = n - alpha
    m, minus = shortest(False), shortest(True)
    assert 2*m <= 3*tau and 2*minus <= 3*tau + 1 - avoid
    return tau, m - tau, minus - tau


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    sizes, first = [], {}
    for n, trees in enumerate(tree_list(10), 1):
        sizes.append(len(trees))
        for tree in trees:
            t, d, minus = verify(tree)
            if d == t // 2 and minus == (0 if t == 1 else (t + 1) // 2):
                first.setdefault(t, n)
    print("trees", sizes, sum(sizes))
    print("first", first)
