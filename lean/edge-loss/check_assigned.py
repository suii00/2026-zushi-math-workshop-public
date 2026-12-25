"""For every assignment domain, charge a matching touching the unassigned pegs."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from check_mixed_small import adjacency


def verify(adj, results):
    n = len(adj)
    full = (1 << n)-1
    ns = [sum(1 << j for j in row) for row in adj]
    moves = [((1 << x)+(1 << y), 1 << z) for y, row in enumerate(adj)
             for x, z in permutations(row, 2)]

    @cache
    def best(p):
        return max((best(p ^ take ^ put) for take, put in moves
                    if p & take == take and not p & put), default=p.bit_count())

    @cache
    def assign(left, right):
        if not left:
            return True
        x = left & -left
        return any(assign(left-x, right ^ (1 << j))
                   for j in adj[x.bit_length()-1] if right >> j & 1)

    @cache
    def charge(c, unmatched):
        if not unmatched:
            return 0
        x = unmatched & -unmatched
        options = [charge(c-x, unmatched-x)]
        for j in adj[x.bit_length()-1]:
            if c >> j & 1:
                keep = (c-x) ^ (1 << j)
                options.append(1 + charge(keep, unmatched & keep))
        return max(options)

    results['graphs'] += 1
    for target in range(full+1):
        if any(target >> i & 1 and target & row for i, row in enumerate(ns)):
            continue
        c = full ^ target
        for p in range(full+1):
            x = p & c
            domain = x
            while True:
                if assign(domain, target & ~p):
                    j = x ^ domain
                    cost = charge(c, j)
                    score = (p & target).bit_count()-j.bit_count()-cost
                    assert cost <= j.bit_count() and best(p) >= score
                    results['domains'] += 1
                    if cost < j.bit_count():
                        results['improved'] += 1
                    if cost and best(p) == score:
                        results['tight with extra charge'] += 1
                if not domain:
                    break
                domain = (domain-1) & x
    best.cache_clear()
    assign.cache_clear()
    charge.cache_clear()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    results = Counter()
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        for m in range(1 << len(edges)):
            verify(adjacency(n, (e for i, e in enumerate(edges) if m >> i & 1)), results)
    print(dict(results))
    # Two adjacent centres with two leaves each.
    verify(adjacency(6, [(0,1), (0,2), (0,3), (1,4), (1,5)]), results)
    print(dict(results))
