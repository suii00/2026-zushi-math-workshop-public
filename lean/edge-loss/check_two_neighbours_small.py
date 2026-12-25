"""Direct check on small matched graphs with two I-neighbours per C vertex."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product


def verify(m, f, cross, tally):
    q = len(f)
    n = m+q
    adj = [set() for _ in range(n)]
    for i, j in ([(i, m+i) for i in range(q)] +
                 [(j, m+i) for i, j in enumerate(f)] + cross):
        adj[i].add(j)
        adj[j].add(i)
    seen = [0]
    for i in seen:
        seen.extend(adj[i] - set(seen))
    if len(seen) != n:
        return
    tally['connected'] += 1
    if q == m:
        tally['perfect'] += 1
    color = {0: 0}
    for i in seen:
        for j in adj[i]:
            if j not in color:
                color[j] = 1 - color[i]
    if any(color[i] == color[j] for i in seen for j in adj[i]):
        tally['non-bipartite'] += 1
    unique = True
    for z in range(1, 1 << q):
        if any((z >> (i-m)) & (z >> (j-m)) & 1 for i, j in cross):
            continue
        if all(z >> f[i] & 1 for i in range(q) if z >> i & 1):
            unique = False
            break
    if unique:
        tally['unique'] += 1

    @cache
    def rank(x, holes):
        if not x or not holes:
            return 0
        b = x & -x
        i = b.bit_length()-1
        return max([rank(x-b, holes)] +
                   [1+rank(x-b, holes ^ (1 << j)) for j in [i, f[i]] if holes >> j & 1])

    moves = [((1 << a) | (1 << b), 1 << c)
             for b, row in enumerate(adj) for a, c in permutations(row, 2)]
    all_pegs = (1 << n) - 1
    target = (1 << m) - 1
    todo = [all_pegs ^ (1 << i) for i in range(n)]
    visited = set(todo)
    best = -2*n
    for p in todo:
        x = p >> m
        best = max(best, (p & target).bit_count() - 2*(x.bit_count() - rank(x, target & ~p)))
        for remove, add in moves:
            if p & remove != remove or p & add:
                continue
            nxt = p ^ remove ^ add
            if nxt not in visited:
                visited.add(nxt)
                todo.append(nxt)
    rank.cache_clear()
    if 2*best < m:
        raise ValueError((f, cross, best))
    if 2*best == m:
        tally['equality'] += 1


def main():
    tally = Counter()
    for q in range(1, 5):
        for m in [q, q+1]:
            edges = list(combinations(range(m, m+q), 2))
            for f in product(*(sorted(set(range(m)) - {i}) for i in range(q))):
                for n in range(len(edges)+1):
                    for cross in combinations(edges, n):
                        verify(m, f, list(cross), tally)
    print(dict(tally))


if __name__ == '__main__':
    main()
