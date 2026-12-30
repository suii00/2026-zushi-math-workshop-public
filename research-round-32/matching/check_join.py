"""Join.md. Check all starts and all distinguished roots in labelled joins."""
from functools import cache
from heapq import heappop, heappush
from itertools import combinations, permutations


def bits(s):
    while s:
        a = s & -s
        yield a
        s -= a


def audit(n, k, mask, only_leaf=False):
    v = (1 << n)-1
    left = (1 << k)-1
    edges = []
    for a,b in combinations(bits(v),2):
        if bool(a & left) == bool(b & left):
            take = mask & 1
            mask >>= 1
            if not take:
                continue
        edges.append((a,b))
    adj = {a: [] for a in bits(v)}
    for a,b in edges:
        adj[a].append(b)
        adj[b].append(a)
    moves = [(a+b,c) for b in adj for a,c in permutations(adj[b], 2)]
    independent = [p for p in range(v+1) if all(p & (a+b) != a+b for a,b in edges)]
    tau = n-max(p.bit_count() for p in independent)

    def next_plays(p):
        for take,put in moves:
            if p & take == take and not p & put:
                yield p-take+put

    @cache
    def ends(p):
        out = set()
        for q in next_plays(p):
            out.update(ends(q))
        return out or {p}

    def shortest(x, ban):
        distance = {v: 0}
        todo = [(0,v)]
        while todo:
            cost,p = heappop(todo)
            if cost != distance[p]:
                continue
            if p in independent:
                return cost

            def offer(q, w=1):
                if cost+w < distance.get(q, n+2):
                    distance[q] = cost+w
                    heappush(todo, (cost+w,q))

            if p & x:
                if not ban:
                    offer(p-x)
                for b in adj[x]:
                    offer((p-x) ^ b)
            else:
                offer(p+x, 0)
            for q in next_plays(p):
                offer(q)
        raise AssertionError("No path found")

    def stars(x):
        if len(adj[x]) != 1:
            return False
        # A graph is a star forest iff no edge has both degrees >= 2.
        c, = adj[x]
        assert len(adj[c]) == n-1
        return all(c in (u,w) or min(len(adj[u]),len(adj[w])) <= 2
                   for u,w in edges)

    if only_leaf:
        assert k == 1 and adj[2] == [1]
        b = shortest(2, True)
        assert (b > tau) == (stars(2) and tau % 2 == 0)
        if stars(2):
            assert b == tau + (tau % 2 == 0) and shortest(2, False) == tau
        return 1, int(tau == 4), int(tau == 4 and b > tau), int(b > tau)

    tested = 0
    for p in range(v):
        for i in independent:
            if not i & ~p:
                assert any((i & ~q).bit_count() <= 1 for q in ends(p))
                tested += 1
    if k >= 2:
        for a in bits(left):
            for b in bits(v-left):
                assert max(q.bit_count() for q in ends(v-a-b)) >= n-tau-1

    gap = 0
    for x in bits(v):
        a, b = shortest(x, False), shortest(x, True)
        assert a <= tau and b <= tau+1
        assert (b > tau) == (stars(x) and tau % 2 == 0 and n != 4)
        if stars(x):
            assert a == tau
        if b > tau:
            assert len(adj[x]) == 1 and tau % 2 == 0 and a == tau
            gap += 1
    ends.cache_clear()
    return 1,tested,n,gap


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    for n in range(2, 7):
        boards = (audit(n,k,m) for k in range(1,n//2+1)
                  for m in range(1 << (n*(n-1)//2-k*(n-k))))
        print(n, *map(sum, zip(*boards)))
    for n in (7, 8):
        roots = (audit(n, 1, m << (n-2), True)
                 for m in range(1 << ((n-2)*(n-3)//2)))
        print("leaf", n, *map(sum, zip(*roots)))
