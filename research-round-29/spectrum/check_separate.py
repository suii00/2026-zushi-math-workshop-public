"""異なる二価格の同居と穴の複製を局所規則から検査する。Python 3.12。"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "lean" / "edge-loss"))
from arm_prices import Arm, dual, primal


def path(eta, theta):
    w = eta + theta
    assert w > 0
    u = [2 * theta, w, w]
    while w != 1:
        w = max(Q(1), w / 2) if w > 1 else min(Q(1), 2 * w)
        u.extend([w, w])
    return u


def setup(prices):
    # 背骨の各点から自分の中心に向けて一本ずつ道を付ける。
    adj = {i: set() for i in range(len(prices))}
    weight = dict.fromkeys(adj, Q(1))
    centers = {}

    def edge(v, w):
        adj[v].add(w)
        adj[w].add(v)

    def attach(v, u):
        w = len(adj)
        adj[w] = set()
        weight[w] = u
        edge(v, w)
        return w

    for i, price in enumerate(prices):
        if i:
            edge(i - 1, i)
        u = path(*price)
        v = i
        for value in reversed(u[:-1]):
            v = attach(v, value)
        centers[v] = price
    tree = set(adj)
    leaves = {v: [] for v in tree}
    for v in tree:
        count = len(adj[v]) + 4
        value = sum(centers[v]) if v in centers else weight[v]
        leaves[v] = [attach(v, value) for _ in range(count)]
    return adj, tree, leaves, weight, centers


def bounds(prices):
    adj, tree, _, u, centers = setup(prices)
    owner = {}
    for i in range(len(prices)):
        part = {i}
        while True:
            more = set.union(*(adj[v] for v in part)) - part - set(range(len(prices)))
            if not more:
                break
            part |= more
        for v in part:
            assert v not in owner
            owner[v] = i
    checks = 0
    for skip in [-1, *range(len(prices))]:
        w = {v: Q(1) if owner[v] == skip else u[v] for v in adj}
        for v in adj:
            if owner[v] == skip:
                assert w[v] == 1 and all(w[x] == 1 for x in adj[v])
            for a, b in permutations(adj[v], 2):
                assert w[a] + w[v] >= w[b]
                checks += 1
            if v in centers and owner[v] != skip:
                eta, theta = centers[v]
                assert w[v] == 2 * theta
                assert all(w[x] == eta + theta for x in adj[v])
    return checks


def holes(prices):
    adj, tree, leaves, _, centers = setup(prices)
    # 中心に長さ四の腕一本ずつ。腕への到達は中心までの最短路だけを使う。
    for v in centers:
        for _ in range(4):
            w = len(adj)
            adj[w] = {v}
            adj[v].add(w)
            v = w
    order = list(tree)
    parent = {}
    for v in order:
        for w in adj[v]:
            if w not in tree and w not in parent:
                parent[w] = v
                order.append(w)
    tests = jumps = 0
    for k in (1, 2):
        for initial in combinations(adj, k):
            empty = set(initial)

            def leaf(v):
                return next(x for x in leaves[v] if x not in empty)

            def jump(a, b, c):
                nonlocal jumps
                assert a != c and a in adj[b] and c in adj[b]
                assert a not in empty and b not in empty and c in empty
                empty.remove(c)
                empty.update([a, b])
                jumps += 1

            if not (empty & tree):
                route = []
                v = min(empty, key=order.index)
                while v not in tree:
                    route.append(v)
                    v = parent[v]
                route.append(v)
                while len(route) >= 3:
                    jump(route[2], route[1], route[0])
                    route = route[2:]
                if len(route) == 2:
                    jump(leaf(v), v, route[0])
            while tree - empty:
                v, w = next((v, w) for v in empty & tree for w in adj[v] & (tree - empty))
                a = leaf(w)
                jump(a, w, v)
                jump(leaf(v), v, w)
                jump(leaf(w), w, a)
            assert tree <= empty
            tests += 1
    return tests, jumps


def mix():
    star = Arm(3, [(0, 1), (0, 2)])
    edge = Arm(2, [(0, 1)])
    pair = Arm(5, [(0, 1), (0, 2), (3, 4)], (0, 3))
    for g, answer in zip((star, edge, pair), (Q(4, 3), 1, 2)):
        rows = g.frontier()
        assert dual(rows)[0] == primal(rows)[0] == answer
    print("separate", Q(7, 3), "shared", 2)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("アサートを有効にしてください。")
    mix()
    samples = [(Q(1, 2), Q(1, 2)), (Q(0), Q(1, 3)), (Q(0), Q(2)),
               (Q(3, 8), Q(1, 8)), (Q(3), Q(0)), (Q(1, 128), Q(1, 128))]
    print("weight checks", sum(bounds(p) for p in product(samples, repeat=2)))
    for i in (0, 1, 2, 5):
        print("holes", i, *holes([samples[i], samples[0]]))
