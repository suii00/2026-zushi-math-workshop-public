"""Group all hits by isomorphism with a marked deleted edge, replay forward."""
from collections import Counter
from itertools import combinations
from math import factorial
import sys
from check_example import jumps, terminal_counts, successors

V = frozenset(range(15))
XY = (7,8)


def isomorphic(g, h):
    # The deleted edge is unordered. The rest of the square is unmarked.
    def adj(e):
        return [frozenset(a+b-i for a,b in e if i in (a,b)) for i in range(15)]

    a,b = adj(g),adj(h)

    def sig(i, z):
        return (i in XY, len(z[i]), sorted(len(z[j]) for j in z[i]))

    allowed = {i:{j for j in V if sig(i,a)==sig(j,b)} for i in V}
    order = sorted(V, key=lambda i:len(allowed[i]))
    mapping = {}

    def assign(t):
        if t == len(order):
            return True
        i = order[t]
        for j in allowed[i]-set(mapping.values()):
            if all((v in a[i])==(w in b[j]) for v,w in mapping.items()):
                mapping[i] = j
                if assign(t+1):
                    return True
                del mapping[i]
        return False

    return assign(0)


def direct(g):
    return max(terminal_counts(jumps(sorted(g)), [V-{i} for i in V]))


def add_copies(edges, neighbours):
    # Test this graph with arbitrarily many new vertices that have
    # neighbours only in the specified set. They are all empty at the start.
    sets = [s for t in range(9) for s in map(frozenset,combinations(sorted(V),t))
            if all(s.intersection(e) for e in edges)]
    assert all(len(s)==8 for s in sets)
    paths = jumps(edges | {(v,z) for v in neighbours for z in range(15,22)})
    seen = set(sets)
    for s in sets:
        assert len(s) >= 2
        for t in successors(paths,s):
            p = (t & V) | frozenset(range(15, 15+len(t-V)))
            if p not in seen:
                seen.add(p)
                sets.append(p)
    return len(seen)


def counts(k, cap=15):
    # Count labelled jump histories before the final edge test. The two
    # classes are distinguished by whether they initially carry a peg.
    from functools import cache

    @cache
    def rec(s,t,w):
        if s+t == 2:
            return int(s>0)
        result = 0
        if s>0 and t>0:
            result += 2*s*t*(k-s)*rec(s,t-1,w)
            result += s*t*((w-t)*rec(s-1,t,w)+(w<cap-k)*rec(s-1,t,w+1))
        if s>1:
            result += s*(s-1)*((k-s)*rec(s-1,t,w)
                               +(w-t)*rec(s-2,t+1,w)
                               +(w<cap-k)*rec(s-2,t+1,w+1))
        return result
    return rec(k,0,2)//factorial(k-2)


def main():
    groups,rows = [],Counter()
    for line in sys.stdin:
        if not line.startswith("hit "):
            continue
        a = line.split()
        assert a[1] == "15"
        g = {tuple(map(int, x.split("-"))) for x in a[2:]}
        assert XY in g and len(g)==len(a)-2
        match = [i for i,h in enumerate(groups) if isomorphic(g,h)]
        if not match:
            match = [len(groups)]
            groups.append(g)
        assert len(match)==1
        rows[match[0]] += 1
    assert len(groups)==9 and sum(rows.values())==74
    assert [rows[i] for i in range(9)] == [12,24,12,2,4,4,4,8,4]
    assert [len(g)-14 for g in groups] == [8,7,6,6,7,6,7,6,5]
    assert [counts(7),counts(8)]==[29745870,2405331880]
    for i,g in enumerate(groups):
        f,h = direct(g),direct(g-{XY})
        assert (f,h)==(6,8)
        copies = add_copies(g, (0,1) if i==3 else (2,3,4))
        print(i, len(g)-14, rows[i], f,h,copies," ".join(f"{u}-{v}" for u,v in sorted(g)))
    print("graphs", len(groups), "hits", sum(rows.values()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
