"""色別の辺の選択と、連結安定化の計数に使った補間を小例で照合する。"""
from collections import deque
from fractions import Fraction
from itertools import combinations, product
from math import factorial, prod

from check_connected import connected, satisfying


def ok(n, edges, cut):
    adj = [set() for _ in range(n)]
    for i, (x, y) in enumerate(edges):
        if i not in cut:
            adj[x].add(y)
            adj[y].add(x)
    return connected(adj, set(range(n)))


def augment(n, edges, color):
    # 各色で高々一辺を選ぶ。色 -1 の辺は消してはならない。
    eligible = {i for i, c in enumerate(color) if c >= 0}
    chosen = set()
    longest = 0
    while True:
        used = {color[i] for i in chosen}
        paths = {i: [i] for i in eligible if color[i] not in used}
        todo = deque(paths)
        while todo:
            i = todo.popleft()
            if i in chosen:
                out = [j for j in eligible - chosen if color[i] == color[j]]
            elif ok(n, edges, chosen | {i}):
                longest = max(longest, len(paths[i]))
                chosen.symmetric_difference_update(paths[i])
                break
            else:
                out = [j for j in chosen if ok(n, edges, (chosen | {i}) - {j})]
            for j in out:
                if j not in paths:
                    paths[j] = paths[i] + [j]
                    todo.append(j)
        else:
            return len(chosen), longest
        assert ok(n, edges, chosen)
        assert len(chosen) == len({color[i] for i in chosen}) == len(used) + 1


def check_augment():
    pairs = list(combinations(range(4), 2))
    cases = longest = 0
    for labels in product(range(-2, 3), repeat=len(pairs)):
        edges = [e for c, e in zip(labels, pairs, strict=True) if c != -2]
        color = [c for c in labels if c != -2]
        if not ok(4, edges, set()):
            continue
        value, length = augment(4, edges, color)
        eligible = [i for i, c in enumerate(color) if c >= 0]
        exact = max(k for k in range(4) for cut in combinations(eligible, k)
                    if len({color[i] for i in cut}) == k and ok(4, edges, cut))
        assert value == exact
        cases += 1
        longest = max(longest, length)
    assert longest > 1
    print('exchange', cases)


def interpolate(pairs, target=None):
    # target を与えないときは次数上限の係数。
    return sum(z * prod(Fraction(1 if target is None else target - v, u - v)
                        for v, _ in pairs if u != v) for u, z in pairs)


def spanning(n, edges, weight):
    return sum(weight ** (len(edges) - k)
               for k in range(len(edges) + 1)
               for cut in combinations(range(len(edges)), k) if ok(n, edges, cut))


def colors(n, edges):
    return sum(all(xs[i] != xs[j] for i, j in edges)
               for xs in product(range(3), repeat=n))


def independent(n, edges):
    return sum(all(not (xs[i] and xs[j]) for i, j in edges)
               for xs in product(range(2), repeat=n))


def check_interpolation():
    # 平行化、クリークとの結合、彩色から独立集合数への補間。
    for n, edges in [(2, [(0, 1)]), (3, [(0, 1), (1, 2)]),
                     (3, [(0, 1), (1, 2), (0, 2)])]:
        for w in (Fraction(1, 2), Fraction(1)):
            pairs = [((1 + w) ** j - 1, spanning(n, edges * j, w))
                     for j in range(1, len(edges) + 2)]
            assert interpolate(pairs, -1) == spanning(n, edges, -1)
        pairs = [(0, 0)]
        for j in range(1, n + 1):
            g = edges + [(i, k) for k in range(n, n + j) for i in range(k)]
            v = spanning(n + j, g, -1)
            pairs.append((-j, Fraction(v, (-1) ** (j - 1) * factorial(j - 1))))
        assert interpolate(pairs, 3) == colors(n, edges)

    # 基準三角形の色を固定。元の各点は色 0,1 のどちらか。
    for n, edges in [(2, [(0, 1)]), (3, [(0, 1), (1, 2)])]:
        pairs = []
        for k in range(1, len(edges) + 2):
            z = 0
            for xs in product(range(2), repeat=n):
                z += prod(sum(a != b and a != xs[i] and b != xs[j]
                              for a, b in product((1, 2), repeat=2))
                          for i, j in edges * k)
            pairs.append((2 ** k, z))
        assert interpolate(pairs, 1) == independent(n, edges)

    # SAT から独立集合数へ。小さいクリークを実際に作る。
    for formula in [((1,),), ((1,), (-1,)), ((1, -2), (-1, 2))]:
        n = max(abs(l) for row in formula for l in row)
        pairs = []
        for a in range(n + 1):
            values = []
            for b in range(len(formula) + 1):
                literals = {l: list(range(i * a, (i + 1) * a))
                            for i, l in enumerate([s * v for v in range(1, n + 1)
                                                  for s in (1, -1)])}
                edges = []
                for i in range(1, n + 1):
                    edges.extend(combinations(literals[i] + literals[-i], 2))
                for j, clause in enumerate(formula):
                    row = list(range(2 * n * a + j * b, 2 * n * a + (j + 1) * b))
                    edges.extend(combinations(row, 2))
                    for l in clause:
                        edges.extend(product(row, literals[l]))
                values.append((b, independent(2 * n * a + len(formula) * b, edges)))
            pairs.append((a, interpolate(values, -1)))
        assert interpolate(pairs) == len(list(satisfying(n, formula)))
    print('interpolation checked')


if __name__ == '__main__':
    check_augment()
    check_interpolation()
