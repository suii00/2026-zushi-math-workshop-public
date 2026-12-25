"""Direct verification of the exchange choice and the strong score bound."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations


def verify(n, edges, tally):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    todo = [0]
    for i in todo:
        todo.extend(adj[i] - set(todo))
    if len(todo) != n:
        return
    tally["connected"] += 1
    full = (1 << n) - 1
    nei = [sum(1 << v for v in row) for row in adj]

    @cache
    def rank(x, h):
        if not x or not h:
            return 0
        b = x & -x
        return max([rank(x - b, h)] +
                   [1 + rank(x - b, h ^ (1 << j))
                    for j in adj[b.bit_length()-1] if (h >> j) & 1])

    def independent(z):
        return all(not (z >> i & z >> j & 1) for i, j in edges)

    ind = [i for i in range(1, full+1) if independent(i)]
    alpha = max(map(int.bit_count, ind))
    best = [i for i in ind if i.bit_count() == alpha]
    if rank(full ^ best[0], best[0]) < n - alpha:
        rank.cache_clear()
        return
    tally["equality graphs"] += 1
    if 2 * alpha == n:
        tally["perfect"] += 1
    if not any(independent(full ^ i) for i in ind):
        tally["non-bipartite"] += 1

    moves = [((1 << a) | (1 << b), 1 << c)
             for b, row in enumerate(adj) for a, c in permutations(row, 2)]
    states = [full ^ (1 << i) for i in range(n)]
    seen = set(states)
    for p in states:
        for take, put in moves:
            z = p ^ take ^ put
            if p & take == take and not (p & put) and z not in seen:
                seen.add(z)
                states.append(z)
    opt = {}
    for i in best:
        opt[i] = max((p & i).bit_count() - 2*(p & ~i).bit_count()
                     + 2*rank(p & ~i, i & ~p) for p in states)
    for i in best:
        single = [v for v in range(n) if not (i >> v & 1) and (nei[v] & i).bit_count() == 1]
        dist = [sum(1 for u in best if (i & j).bit_count() > (u & j).bit_count()) for j in best]
        if not independent(sum(1 << v for v in single)):
            if min(dist) == 0:
                raise ValueError(("exchange", adj, i))
            continue
        tally["sets"] += 1
        if single:
            tally["sets with possible exchanges"] += 1
        improved = opt[i]
        for z in range(1 << len(single)):
            u = i
            for t, v in enumerate(single):
                if z >> t & 1:
                    u ^= (1 << v) | (nei[v] & i)
            if u not in opt:
                raise ValueError(("toggle", adj, i, z))
            improved = max(improved, opt[u])
        if 2 * improved < alpha:
            raise ValueError(("bound", adj, i, improved))
        if 2 * opt[i] < alpha:
            tally["exchange needed"] += 1
    rank.cache_clear()


def main():
    tally = Counter()
    for n in range(2, 7):
        pairs = list(combinations(range(n), 2))
        for k in range(n-1, len(pairs)+1):
            for edges in combinations(pairs, k):
                verify(n, edges, tally)
    print(dict(tally))


if __name__ == '__main__':
    main()
