"""Independent reachability tests on both sides of an opposite bridge."""
from collections import Counter, deque
from itertools import combinations, permutations, product
from functools import cache


def jumps(edges):
    for a,b,c in permutations(sorted({v for e in edges for v in e}),3):
        if tuple(sorted((a,b))) in edges and tuple(sorted((b,c))) in edges:
            yield (1<<a)+(1<<b),1<<c


def walk(start, moves, extra=None):
    # Using the special operation at an arbitrary position is optional
    # in the search. Only states after exactly one use count.
    q = deque([(start, extra is None)])
    seen = set(q)
    while q:
        s,done = q.popleft()
        rows = moves if done else moves+(extra,)
        for i,(take,put) in enumerate(rows):
            if s & (take|put) != take:
                continue
            nxt = s^take^put,done or i==len(moves)
            if nxt not in seen:
                seen.add(nxt)
                q.append(nxt)
    return {s for s,done in seen if done}


def options(n, edges):
    for s in range(1<<n):
        if all(s & (1<<i | 1<<j) for i,j in edges):
            yield s


def sides(n):
    possible = list(combinations(range(n),2))[1:]
    for bits in range(1<<len(possible)):
        e = {(0,1)} | {v for i,v in enumerate(possible) if bits>>i&1}
        tree = {0}
        while more := {a+b-t for a,b in e for t in tree if t in (a,b)}-tree:
            tree.update(more)
        if len(tree)==n:
            yield e


def verify(n, e):
    a,x = 1<<n,2<<n
    enlarged = e | {(0,n),(n,n+1),(1,n+1)}
    inside,full = tuple(jumps(e)),tuple(jumps(enlarged))
    open_cost,pre,shift,remove = [{} for _ in range(4)]

    def note(data, results, k):
        for t in results:
            data[t] = min(k,data.get(t,n+3))

    for s in options(n,e):
        k = s.bit_count()
        if s&2:
            note(shift,walk(s,inside,(2,1)),k)
        else:
            note(open_cost,walk(s,inside),k)
            note(remove,walk(s|2,inside,(3,0)),k)
    for s in options(n+2,enlarged):
        if s&a:
            note(pre,walk(s,full),s.bit_count()-1)
    counts = Counter()
    for t,k in open_cost.items():
        if pre.get(t|a,n+3)<=k+1:
            counts["direct"] += 1
        elif t&1:
            assert remove.get(t-1,n+3)<=k
            counts["removed"] += 1
        else:
            assert shift.get(t+1,n+3)<=k+1
            counts["shifted"] += 1
    return counts


def forward(n, edges):
    moves = list(jumps(edges))

    @cache
    def play(s):
        return max((play(s^u^v) for u,v in moves if s&(u|v)==u),
                   default=s.bit_count())

    return [play((1<<n)-1-(1<<h)) for h in range(n)]


def obstruction():
    # Both ways of adding a single endpoint miss the desired state.
    h = {(0,1),(0,3),(0,4),(1,2),(2,3),(2,5),(3,6),(0,7),(7,8),(7,9)}
    g = h | {(1,8)}
    s = 765
    assert 15 in walk(s,tuple(jumps(h)))
    assert 15 not in walk(s|2,tuple(jumps(g)))
    assert 15 not in walk(s|256,tuple(jumps(g)))
    repaired = (s^4)|258
    assert all(repaired & (1<<i | 1<<j) for i,j in g)
    assert 15 in walk(repaired,tuple(jumps(g)))
    print('fixed additions fail, changed cover succeeds')


def main():
    obstruction()
    for n in range(2,6):
        totals = Counter()
        for e in sides(n):
            totals.update(verify(n,e))
            totals["boards"] += 1
        print(n,dict(totals))
    pairs = holes = sharp = 0
    for i,j in product(range(2,5),repeat=2):
        for left,right in product(sides(i),sides(j)):
            # On the left 0,1 denote a,x. Order on the right is b,y.
            h = left | {(i+u,i+v) for u,v in right} | {(0,i)}
            g = h | {(1,i+1)}
            for v,w in zip(forward(i+j,h),forward(i+j,g)):
                assert v<=w+1
                holes += 1
                sharp += int(v==w+1)
            pairs += 1
    print('pairs',pairs,'holes',holes,'sharp',sharp)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
