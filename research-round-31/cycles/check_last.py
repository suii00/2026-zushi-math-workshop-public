"""For Last.md. Compare marking with all legal words, no pruning by cuts."""
from itertools import combinations_with_replacement, permutations, product


def states(cap):
    return list(product(*(range(b+1) for b in cap)))


def marks(a, t, cap, spec):
    n = len(cap)
    seen = [u < b for u,b in zip(t,cap)] + [False, False]
    for _ in range(n+2):
        for (p, out), (owner, replies) in zip(a, spec):
            if p < 0:
                if owner and not seen[n+owner-1]:
                    continue
            elif not seen[p]:
                continue
            if replies & 1:
                seen[n] = True
            if replies & 2:
                seen[n+1] = True
            for v,j in enumerate(out):
                if j:
                    seen[v] = True
    return all(seen[n:])


def conditions(k,m):
    choices = [(i,j) for i in range(3) for j in range(4) if not i & j]
    for supply in product(choices,repeat=k):
        if not {1,2} <= set(i for i,j in supply):
            continue
        for cons in product(range(4),repeat=m-k):
            spec = supply + tuple((0,j) for j in cons)
            goals = []
            for mask in [1,2]:
                P = tuple(i for i,(s,r) in enumerate(spec) if s == mask)
                Q = tuple(i for i,(s,r) in enumerate(spec) if r & mask)
                goals.append((P,Q))
            if all(Q for P,Q in goals):
                yield spec, goals


def check(cap, bound):
    starts = states(cap)
    n = len(cap)
    letters = [(p,w) for p in range(-1,n) for w in starts if p == -1 or w[p] == 0]
    answer = [0]*5
    for m in range(2,bound+1):
        labels = {k:list(conditions(k,m)) for k in range(2,m+1)}
        for a in combinations_with_replacement(letters,m):
            k = sum(p < 0 for p, _ in a)
            if k < 2:
                continue
            step = [tuple(j-int(i == p) for i,j in enumerate(w)) for p,w in a]
            for s in starts:
                t = tuple(x+sum(r[i] for r in step) for i,x in enumerate(s))
                if t not in starts:
                    continue
                words = []
                for order in permutations(range(m)):
                    u = s
                    for i in order:
                        u = tuple(x+y for x,y in zip(u,step[i]))
                        if u not in starts:
                            break
                    else:
                        assert u == t
                        words.append(tuple(order.index(i) for i in range(m)))
                if not words:
                    continue
                for spec, goals in labels[k]:
                    ok = [False]*2
                    possible = set()
                    for order in words:
                        pair = [max(order[i] for i in P) < max(order[i] for i in Q)
                                for P,Q in goals]
                        ok = [x or y for x,y in zip(ok,pair)]
                        if all(pair):
                            possible.add(tuple(tuple(sorted(P,key=order.__getitem__))
                                               for P,Q in goals))
                    both = bool(possible)
                    assert marks(a,t,cap,spec) == both
                    if both:
                        assert possible == set(product(*(permutations(P) for P,Q in goals)))
                    answer[0] += 1
                    answer[1] += both
                    answer[2] += all(ok) and not both
                    answer[3] += both and any(j == 3 for i,j in spec)
                    answer[4] += both and any(i and j for i,j in spec)
    return answer


if __name__ == '__main__':
    for cap in [(1,),(1,1),(2,2),(1,1,1)]:
        print(cap, *check(cap, 4), flush=True)
