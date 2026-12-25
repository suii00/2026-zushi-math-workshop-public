"""Independent score search for Thirds.md, using only tree generation from prior work."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations

from check_branch_gain import encode, trees


def plays(adj, initial):
    """All occupancies reachable on the given graph from some listed start."""
    moves = [(1 << a | 1 << b, 1 << c) for b, neighbours in enumerate(adj)
             for a, c in permutations(neighbours, 2)]
    seen = set(initial)
    pending = list(seen)
    while pending:
        p = pending.pop()
        final = True
        for take, put in moves:
            if p & take == take and not p & put:
                final = False
                q = p ^ take ^ put
                if q not in seen:
                    seen.add(q)
                    pending.append(q)
        yield p, final


def matching(adj):
    @cache
    def best(left, right):
        if not left or not right:
            return 0
        u = left & -left
        answer = best(left ^ u, right)
        for i in adj[u.bit_length()-1]:
            if right >> i & 1:
                answer = max(answer, 1 + best(left ^ u, right ^ (1 << i)))
        return answer
    return best


def rooted(t, counts):
    edges, nodes = encode(t)
    n = len(nodes)
    adj = [set() for _ in nodes]
    M = 1
    for v, x in edges:
        adj[v].add(x)
        adj[x].add(v)
        if not M >> v & 1:
            M |= 1 << x
    full = (1 << n)-1
    C = full ^ M
    if any(M >> v & 1 and nodes[v].count(()) > 1 for v in range(n)):
        return
    counts['trees'] += 1
    match = matching(adj)
    ordinary, spare, donor = 0, -1, 0
    for p, _ in plays(adj, [full ^ 1]):
        value = (C & ~p).bit_count() - (M & ~p).bit_count() + 1
        ordinary = max(ordinary, value + match(C & p, M & ~p))
        if p & 1:
            for x in adj[0]:
                if p >> x & 1:
                    spare = max(spare, value + match(C & p ^ (1 << x), M & ~p))
    for p, _ in plays(adj, [full ^ 1 ^ (1 << x) for x in adj[0]]):
        if not p & 1:
            value = (C & ~p).bit_count() - (M & ~p).bit_count()
            donor = max(donor, value + match(C & p, M & ~p ^ 1))
    match.cache_clear()
    slack = 3*(ordinary+min(donor,ordinary)) - 2*C.bit_count()
    assert slack >= -1
    if slack == -1:
        assert 3*(spare+min(donor,spare-1)) >= 2*C.bit_count()-1
        counts['spare needed'] += 1
    if slack == 0:
        counts['zero'] += 1


def boards(a, b, counts):
    n = a+b
    edges = [(i, j) for i in range(a) for j in range(a, n)]
    for mask in range(1 << len(edges)):
        if mask.bit_count() < n-1:
            continue
        adj = [set() for _ in range(n)]
        for k, (i, j) in enumerate(edges):
            if mask >> k & 1:
                adj[i].add(j)
                adj[j].add(i)
        seen, pending = {0}, [0]
        while pending:
            more = adj[pending.pop()] - seen
            seen.update(more)
            pending.extend(more)
        if len(seen) != n:
            continue
        full, left = (1 << n)-1, (1 << a)-1
        starts = [full ^ (1 << v) for v in range(n)]
        f = max(p.bit_count() for p, terminal in plays(adj, starts) if terminal)
        match = matching(adj)
        nu = match(left, full ^ left)
        match.cache_clear()
        alpha = max(a+b-k for k in range(n+1)
                    if any(all(i in S or j in S for i in range(a) for j in adj[i])
                           for S in combinations(range(n), k)))
        assert alpha == n - nu
        assert 4*f >= alpha + 1 + 3*abs(b-a)
        counts['boards'] += 1
        counts['fourfold equality'] += 4*f == alpha + 1 + 3*abs(b-a)
        for C in (range(a), range(a,n)):
            gap = 3*(f-n+2*len(C)) - nu
            assert gap >= 0
            counts['sides'] += 1
            counts['thirds equality'] += gap == 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    counts = Counter()
    for n in range(2, 14):
        for t in trees(n):
            rooted(t, counts)
        print(n, dict(counts), flush=True)
    counts = Counter()
    for n in range(2, 9):
        for a in range(1, n//2+1):
            boards(a, n-a, counts)
    print(dict(counts))
