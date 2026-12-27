"""Recompute the finite certificates and the one-centre comparisons."""
from fractions import Fraction as Q

from arm_prices import Arm, primal
from check_exterior_price import solve
from check_rank_three_small import graphs
from replica_flow import Family, minimum


def single():
    total = 0
    for n, edges in [(1, [])]+list(graphs(4)):
        for p in range(1, 1<<n):
            ports = [i for i in range(n) if p>>i&1]
            rows = tuple(sorted(Arm(n, edges, ports).frontier()))
            outer = [(1+i) for i in ports]
            within = [(1+i, 1+j) for i,j in edges]+[(0,i) for i in outer]
            family = Family(1,[n],within)
            value, _ = primal(rows)
            assert family.solve([1])==[value]
            assert family.solve([1],discard=True)==[value]
            for t, flag in ((0, False), (1, False), (1, True), (3, False)):
                r = 1+t+int(flag)
                fixed = [(j, j+1) for j in range(t)]
                if flag:
                    fixed += [(0,2),(1,2)]
                f = Family(r,[n],fixed+[(r+i,r+j) for i,j in edges]+
                           [(0,r+i) for i in ports])
                assert f.solve([1],t)==[solve(rows,t,flag)[0]]
            total += 1
    print("one-centre", total, "LPs", 6*total)


def trade():
    # x=0, star centre 1, leaves 2,3 and new vertices 4.
    g = Family(1,[3,1],[(0,1),(1,2),(1,3),(0,4)],[(2,4),(3,4)])
    for root, rays in ((None,[(1,0),(2,1),(0,1)]),
                       (0,[(1,0),(3,2),(1,4),(0,1)])):
        checked = set()
        for (a,b), (c,d) in zip(rays,rays[1:]):
            for s,t in [(a,b),(c,d),(a+c,b+d)]:
                if (s,t) in checked:
                    continue
                checked.add((s,t))
                one = max(Q(6*s+3*t,5),s+t) if root is None else max(
                    s+Q(t,2),Q(4*(s+t),5),t)
                result = g.solve([s,t],root)
                assert result == [one,2*s]
                if root is None:
                    assert min(g.solve([s,t],discard=True))==min(result)
                print("rays",root,s,t,*result)

    for j, edge in enumerate([[],[(0,1)]]):
        extra = Family(2,[3],[(0,2),(2,3),(2,4),(1,3),(1,4)]+edge)
        f,a,b = [extra.solve([1],root)[0] for root in (None,0,1)]
        assert f==b==[Q(4,3),Q(6,5)][j] and a==1
        print("edge",j,f,a,b)


def more():
    # The empty data for one support can lead to infeasibility.
    assert minimum({(1,-1): 1},[1,0]) is None
    assert minimum({(1,1): 1},[1,1]) == 1
    star = Family(1,[1],[(0,1)])
    assert star.solve([1]) == [0]
    k = 0
    for n, edges in graphs(4):
        family = Family(0,[1]*n,[],edges)
        for s in ([1]*n,list(range(1,n+1))):
            alpha = max(sum(w for j,w in enumerate(s) if x>>j&1)
                        for x in range(1<<n)
                        if all(not (x>>a&1 and x>>b&1) for a,b in edges))
            vals = family.solve(s)
            assert min(z for z in vals if z is not None)==sum(s)-alpha
            assert min(family.solve(s,discard=True))==sum(s)-alpha
            k += 1
    print("independent parts",k)
    f = Family(1,[3],[(0,1),(1,2),(1,3)],[(1,1)])
    assert f.solve([1])==[1] and f.solve([1],0)==[Q(2,3)]
    print("clique centres",1,Q(2,3))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    trade()
    more()
    single()
