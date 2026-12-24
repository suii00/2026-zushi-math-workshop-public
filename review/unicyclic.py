"""単閉路グラフの半分下界を、根付き木の環状列と全合法手の探索で点検する。
Python 3.12 標準ライブラリ。3〜10頂点で同型を除く全1,040グラフ。
"""
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb, factorial, prod


@cache
def rooted(n):
    """根から下の部分木を順序のない組で表す。"""
    return tuple(children(n - 1))


def children(total, minimum=(0, ())):
    if total == 0:
        yield ()
    for size in range(max(1, minimum[0]), total + 1):
        for branch in rooted(size):
            if (size, branch) >= minimum:
                for rest in children(total - size, (size, branch)):
                    yield (branch,) + rest


def cycle_forest(total):
    if total == 0:
        yield ()
    for size in range(1, total + 1):
        for branch in rooted(size):
            for rest in cycle_forest(total - size):
                yield (branch,) + rest


def graph(forest):
    adj = []

    def add(tree):
        v = len(adj)
        adj.append(set())
        for child in tree:
            join(v, add(child))
        return v

    def join(x, y):
        adj[x].add(y)
        adj[y].add(x)

    roots = [add(t) for t in forest]
    if len(roots) > 1:
        for i, v in enumerate(roots):
            join(v, roots[i-1])
    return adj


def root_symmetries(tree):
    return prod(factorial(m) for m in Counter(tree).values()) * prod(
        root_symmetries(t) for t in tree)


def unicyclic(n):
    for a in cycle_forest(n):
        if len(a) >= 3 and a == min(
            b[i:] + b[:i] for b in (a, a[::-1]) for i in range(len(a))
        ):
            dihedral = sum(
                a == b[i:] + b[:i] for b in (a, a[::-1]) for i in range(len(a))
            )
            yield graph(a), dihedral * prod(root_symmetries(t) for t in a)


def check(adj):
    n = len(adj)
    full = (1 << n) - 1
    jumps = [(1 << x | 1 << y, 1 << z) for y, ns in enumerate(adj)
             for x, z in permutations(ns, 2)]
    edges = [(x, y) for x, ns in enumerate(adj) for y in ns if x < y]
    masks = [(1 << x | 1 << y) for x, y in edges]
    alpha = max(m.bit_count() for m in range(full + 1)
                if all(m & e != e for e in masks))

    @cache
    def best(m):
        return max((best(m ^ p ^ h) for p, h in jumps if m & p == p and not m & h),
                   default=m.bit_count())

    one = [best(full ^ (1 << v)) for v in range(n)]
    assert 2 * max(one) >= alpha
    best.cache_clear()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    total = 0
    for n in range(3, 11):
        count = labeled = 0
        for adj, sym in unicyclic(n):
            assert factorial(n) % sym == 0
            labeled += factorial(n) // sym
            check(adj)
            count += 1
        # 閉路上の k 頂点を根に指定する森の個数は k n^(n-k-1)。
        expected = sum(
            comb(n, k) * factorial(k - 1) // 2 * (k * n**(n-k) // n)
            for k in range(3, n + 1)
        )
        assert labeled == expected
        total += count
        print(f"order {n}: {count} classes, {labeled} labeled graphs")
    assert total == 1040
    print(f"{total} unicyclic classes passed")
