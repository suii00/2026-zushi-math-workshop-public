"""長さの混じる細分の小例で、独立数、指定根手数、補修の費用を検査する。"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product

from check_subdivide_small import by_components, independence, make_graph, minimum


def connected(k, edges):
    seen = {0}
    for _ in range(k - 1):
        for i, j, _ in edges:
            if i in seen or j in seen:
                seen.update((i, j))
    return len(seen) == k


def selection(k, edges, alpha):
    """短い道の両端を取る。選んだ偶数長の部分グラフには閉路を許さない。"""
    even = [(i, j) for i, j, d in edges if not d % 2]
    for mask in range(1 << k):
        take = {i for i in range(k) if mask >> i & 1}
        if any(d == 2 and not {i, j} <= take for i, j, d in edges):
            continue
        if any((i in take) != (j in take) for i, j in even):
            continue
        if any(d % 2 and {i, j} <= take for i, j, d in edges):
            continue
        groups = [{i} for i in take]
        for i, j in even:
            if i not in take:
                continue
            a = next(g for g in groups if i in g)
            b = next(g for g in groups if j in g)
            if a == b:
                break
            groups.remove(b)
            a.update(b)
        else:
            if len(groups) + sum(d // 2 for _, _, d in edges) == alpha:
                return True
    return False


def boards():
    for k in range(2, 5):
        choices = [(i, j, d) for i, j in combinations(range(k), 2) for d in range(2, 6)]
        for m in range(k - 1, 5):
            for edges in combinations_with_replacement(choices, m):
                if k + sum(d - 1 for _, _, d in edges) > 13 or not connected(k, edges):
                    continue

                def rename(p):
                    return tuple(sorted((*sorted((p[i], p[j])), d) for i, j, d in edges))

                if min(map(rename, permutations(range(k)))) == edges:
                    yield k, edges


def repairs(k):
    # 各道を r,p,q,v とし、両端 r,v の共有を許す。切った辺は rp。
    cases = 0
    for links in product(permutations(range(3), 2), repeat=k):
        sources = {r for r, _ in links}
        for ends in product((0, 1), repeat=3):
            for arms in product(((0, 0), (0, 1), (1, 0)), repeat=k):
                if any(q and ends[v] for (r, v), (p, q) in zip(links, arms)):
                    continue
                cases += 1
                active = {v for (_, v), (p, _) in zip(links, arms) if p}
                # 一手を五とする。出発点にならない点は必要になる場合だけ一手を計上。
                budget = sum(ends[i] for i in sources) + 4 * sum(p for p, _ in arms)
                budget += sum((5 - int(i in sources)) * ends[i] for i in active)
                used = 0
                state = list(ends)
                after = []
                for (r, v), (p, q) in zip(links, arms):
                    if state[r] and p:
                        assert not q
                        state[r], p, q = 0, 0, 1
                        used += 5
                        if state[v]:
                            assert q and not p
                            state[v], q, p = 0, 0, 1
                            used += 5
                    after.append((p, q))
                assert used <= budget
                for (r, v), (p, q) in zip(links, after):
                    assert not (state[r] * p or p * q or q * state[v])
    return cases


if __name__ == "__main__":
    count = Counter()
    roots = Counter()
    minimum_gap = {}
    for size, links in boards():
        graph = make_graph(size, links)
        alpha = independence(graph)
        assert by_components(size, links) == alpha
        short = any(d == 2 for _, _, d in links)
        if not selection(size, links, alpha):
            assert short
            continue
        count[short] += 1
        for x in range(len(graph)):
            gap = len(graph) - 5 * (minimum(graph, x) + alpha - len(graph))
            assert gap > 0, (size, links, x)
            roots[short] += 1
            minimum_gap[short] = min(gap, minimum_gap.get(short, gap))
    for key in (False, True):
        print("short", int(key), count[key], roots[key], minimum_gap[key])
    print("repairs", *(repairs(k) for k in range(1, 5)))
