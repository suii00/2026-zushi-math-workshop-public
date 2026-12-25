"""Recompute the best intermediate score directly on small matched trees."""
from functools import cache
from itertools import permutations
from check_weighted_small import generate, key


def check(graph):
    n = len(graph)
    full = (1 << n)-1
    moves = [((1 << i)+(1 << j), 1 << k) for j, row in enumerate(graph)
             for i, k in permutations(row, 2)]
    seen = {full ^ (1 << h) for h in range(n)}
    todo = list(seen)
    for p in todo:
        for take, put in moves:
            if p & take == take and not p & put:
                q = p ^ take ^ put
                if q not in seen:
                    seen.add(q)
                    todo.append(q)

    @cache
    def matching(x, holes):
        if not x or not holes:
            return 0
        y = x & -x
        options = [matching(x-y, holes)]
        for z in graph[y.bit_length()-1]:
            if holes >> z & 1:
                options.append(1+matching(x-y, holes ^ (1 << z)))
        return max(options)

    def score(p, target):
        x = p & ~target
        return (p & target).bit_count()-2*(x.bit_count()-matching(x, target & ~p))

    rows = []
    for target in range(full+1):
        if any(target >> i & 1 and any(target >> j & 1 for j in graph[i]) for i in range(n)):
            continue
        b = n//2-target.bit_count()
        best = max(score(p, target) for p in seen)
        slack = 9*best-2*n+24*b+3
        assert slack >= 0
        rows.append((slack, b))
    matching.cache_clear()
    return rows, len(seen)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    for k in range(1, 7):
        trees = set()
        nsets = missed = states = 0
        low = 100
        for graph in generate(k):
            shape = key(graph)
            if shape in trees:
                continue
            trees.add(shape)
            rows, size = check(graph)
            nsets += len(rows)
            missed += sum(b > 0 for _, b in rows)
            states += size*len(rows)
            low = min(low, min(s for s, _ in rows))
        print(k, len(trees), nsets, missed, states, low, flush=True)
