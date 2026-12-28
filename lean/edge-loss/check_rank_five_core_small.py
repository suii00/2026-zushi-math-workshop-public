"""Check the two forced-C insertions and the rank-five core bound by direct play."""

from collections import Counter
from functools import cache
from itertools import combinations

from check_move_to_leaf import numbers
from check_private_cut import f, scores
from check_private_cut_small import filled
from check_rank_four_all_small import examples
from check_rank_three_small import canonical, exact, graphs
from check_restored_neighbor_small import data


@cache
def local(n, edges):
    return list(exact(n, edges))


def attachments(n, edges, count, tight):
    graph = [set() for _ in range(n)]
    for i, j in edges:
        graph[i].add(j)
        graph[j].add(i)

    def part(take, x):
        use = sorted(take)
        return (len(use), tuple((use.index(a), use.index(b))
                                for a, b in edges if a in take and b in take),
                use.index(x))

    for z in range(n):
        for y in graph[z]:
            inside = [y]
            for i in inside:
                inside.extend(j for j in graph[i] if {i, j} != {y, z} and j not in inside)
            if z in inside:
                continue
            outside = set(range(n))-set(inside)
            k, arm, root = part(inside, y)
            alpha = numbers(k, arm, root)[0]
            t, fields = local(k, arm)[root]
            v = (t, *fields)
            a = max(f(v, "D"), f(v, "DD"), f(v, "U")-5)
            b = max(a, f(v, "DD")+5)
            u = max(f(v, "U"), f(v, "U", False)-5, f(v, "UL", False)-5)
            if k == len(arm)+1:
                if t:
                    assert a >= -7 and b >= -4
                    if k > 1 and scores(v)[1] <= -2:
                        assert k == 3 and len(graph[y]) == 2
                else:
                    assert min(a, u) >= -3
            for x in {z} | (graph[z] & outside):
                full = filled(n, tuple(edges), x)
                _, m, first = data(*part(outside, x))
                candidates = [("root", a, m), ("first", b, first)] if x == z else [
                    ("near", u, m)]
                for tag, score, old in candidates:
                    if score < -900:
                        continue
                    slack = k-score-5*(full-old+alpha-k)
                    assert slack >= 0
                    count[tag] += 1
                    tight[tag] += slack == 0


def rank_five(limit):
    seen = set()
    for n, edges in examples(limit):
        for e in combinations(range(n), 2):
            if e in edges:
                continue
            links = edges+[e]
            key = (n, canonical(n, links))
            if key not in seen:
                seen.add(key)
                yield n, links


def core_roots(n, edges):
    g = [set() for _ in range(n)]
    for a, b in edges:
        g[a].add(b)
        g[b].add(a)
    left = set(range(n))
    while True:
        old = len(left)
        left = {v for v in left if len(g[v] & left) >= 2}
        if old == len(left):
            return left


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    checks, tight = Counter(), Counter()
    for n, edges in graphs(7):
        attachments(n, edges, checks, tight)
    print("insert", sorted(checks.items()), "tight", sorted(tight.items()))
    totals, outcomes = Counter(), Counter()
    for n, edges in rank_five(8):
        totals[n] += 1
        for x in core_roots(n, edges):
            d = numbers(n, edges, x)[2]
            assert 5*d <= n
            outcomes[d] += 1
    print("rank five", sorted(totals.items()), "core roots", outcomes.total(),
          "by d", sorted(outcomes.items()))


if __name__ == "__main__":
    main()
