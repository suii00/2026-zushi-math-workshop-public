"""Check the reduction and both scores on every labelled small graph.
No edge words, degree restrictions on the script, or profile generation.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    return adj


def walk(adj, allowed):
    seen = set()
    color = {}
    tree = []
    for start in sorted(allowed):
        if start not in seen:
            color[start] = 0
            seen.add(start)
            todo = [start]
            for i in todo:
                for j in sorted((adj[i] & allowed) - seen):
                    tree.append((i, j))
                    color[j] = 1 - color[i]
                    seen.add(j)
                    todo.append(j)
    return tree, color


def match(adj, left, right):
    if not left:
        return []
    i = min(left)
    for j in sorted(adj[i] & right):
        m = match(adj, left - {i}, right - {j})
        if m is not None:
            return [(i, j)] + m
    return None


def forest(n, edges):
    comp = [{i} for i in range(n)]
    kept = []
    for i, j in edges:
        if comp[i] != comp[j]:
            merged = comp[i] | comp[j]
            for x in merged:
                comp[x] = merged
            kept.append((i, j))
    return kept


def root_scores(adj, root, targets):
    n = len(adj)
    full = (1 << n) - 1
    move = [((1 << a) | (1 << b), 1 << c)
            for b, row in enumerate(adj) for a, c in permutations(row, 2)]

    @cache
    def rank(x, holes):
        if not x or not holes:
            return 0
        b = x & -x
        return max([rank(x-b, holes)] +
                   [1 + rank(x-b, holes ^ (1 << j))
                    for j in adj[b.bit_length()-1] if (holes >> j) & 1])

    present = {full ^ (1 << root)}
    todo = list(present)
    for p in todo:
        for take, put in move:
            nxt = p ^ take ^ put
            if p & take == take and not (p & put) and nxt not in present:
                present.add(nxt)
                todo.append(nxt)
    total = 0
    for target in targets:
        t = sum(1 << i for i in target)
        total += max((p & t).bit_count() - 2 * ((p & ~t).bit_count() - rank(p & ~t, t & ~p))
                     for p in present)
    rank.cache_clear()
    return total


def check(n, edges, counts):
    adj = graph(n, edges)
    v = set(range(n))
    if len(walk(adj, v)[0]) != n-1:
        return
    counts['connected'] += 1
    ind = next((set(a) for k in range(n, n//2, -1) for a in combinations(range(n), k)
                if all(j not in adj[i] for i, j in combinations(a, 2))), None)
    if ind is None:
        return
    cover = v-ind
    matching = match(adj, cover, ind)
    if matching is None:
        return
    counts['unmatched, equality'] += 1
    mate = dict(matching)
    a = ind - set(mate.values())
    b = set()
    forced = []
    todo = sorted(a)
    for i in todo:
        for j in sorted(adj[i] - b):
            if j not in cover or mate[j] in a:
                raise ValueError((adj, ind, matching))
            b.add(j)
            a.add(mate[j])
            todo.append(mate[j])
            forced.extend([(i, j), (j, mate[j])])
    d = v-a-b
    generic, color = walk(adj, d)
    if any(i in d and j in d and color[i] == color[j] for i, j in edges):
        counts['excluded'] += 1
        return
    counts['admitted'] += 1
    if any(c[i] == c[j] for c in [walk(adj, v)[1]] for i, j in edges):
        counts['non-bipartite'] += 1
    chosen = forced + [(i, j) for i, j in matching if i in d]
    tree = forest(n, chosen + generic + edges)
    t = graph(n, tree)
    if len(tree) != n-1 or tree[:len(chosen)] != chosen or any(len(t[i] & a) < 2 for i in b):
        raise ValueError((tree, chosen, a, b))
    _, color = walk(t, v)
    targets = [a | {i for i in d if color[i] == s} for s in [0, 1]]
    if any(len(z) != len(ind) or any(i in z and j in z for i, j in edges) for z in targets):
        raise ValueError((adj, targets))
    roots = [i for i in a if len(t[i]) == 1]
    if not roots:
        raise ValueError((t, a))
    for h in roots:
        score = root_scores(t, h, targets)
        if score < len(ind):
            raise ValueError((adj, t, targets, h, score))
        counts['roots'] += 1
        if score == len(ind):
            counts['tight roots'] += 1


def main():
    counts = Counter()
    for n in range(2, 7):
        pairs = list(combinations(range(n), 2))
        for k in range(n-1, len(pairs)+1):
            for edges in combinations(pairs, k):
                check(n, list(edges), counts)
    print(dict(counts))


if __name__ == '__main__':
    main()
