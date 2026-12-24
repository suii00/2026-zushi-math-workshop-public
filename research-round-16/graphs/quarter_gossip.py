"""Quarter-integral dyadic bound: a family attaining its floor and a linear-deficit extension."""
import argparse
from collections import defaultdict
from fractions import Fraction

from balanced_gossip import upper
from gossip_bounds import check_schedule
from half_integral_gossip import cube


def residual_plan(width, h):
    """A slot is a single macro-label or one merged pair of macro-labels."""
    g = (h-1)//2
    macro_count = width+g
    singles = [[] for _ in range(h)]
    requests = defaultdict(list)
    rows = []
    for j in range(h):
        edges = [(j+2*i)%h for i in range(g)]
        if g%2 and edges[-1]%2:
            edges[-1] += 1
        rows.append([(e,(e+1)%h) for e in edges])
    # For h>width an inactive label needs too many raw copies. Assign it
    # to both occurrences of a request, keeping every edge's parity.
    for i in range(max(0,h-width)):
        first = (4*i)%h
        second = (first+2)%h
        for k in range(1,macro_count-h+1):
            e = (first+2*k)%h
            before = (e,(e+1)%h)
            after = (e,h+k-1)
            for row in (rows[first],rows[second]):
                row[row.index(before)] = after
    for j,edges in enumerate(rows):
        used = set()
        for e,v in edges:
            assert e not in used and v not in used
            used.update((e,v))
            requests[e,v].append(j)
        singles[j] = sorted(set(range(macro_count))-used)
    calls = []
    for (a,b),teams in requests.items():
        while len(teams) >= 2:
            calls.append((a,b,teams.pop(),teams.pop()))
        if teams:
            assert g%2 and (a,b) == (0,1)
            singles[teams.pop()].append(0)
    assert len(calls) == h*g//2
    demands = [0]*macro_count
    for row in singles:
        for e in row:
            demands[e] += 1
    for a,b,_,_ in calls:
        demands[a] += 1
        demands[b] += 1
    assert sum(demands) == width*h and max(demands) <= width
    return singles,calls,demands


def schedule(width,h):
    assert width >= 1 and width & (width-1) == 0
    assert 1 <= h < 2*width and h%2 == 1
    m = 2*width+h
    n = m*width
    groups = [list(range(i*width,(i+1)*width)) for i in range(m)]
    calls = [c for row in groups for c in cube(row)]
    singles,last,demands = residual_plan(width,h)
    blocks = [[] for _ in range(width)]
    at = 0
    for macro,demand in enumerate(demands):
        for i in range(demand):
            blocks[(at+i)%width].append(macro)
        at += demand
    reserves = [[] for _ in demands]
    teams = []
    for wanted in blocks:
        assert len(wanted) == len(set(wanted)) == h
        spare = sorted(set(range(m))-{p for e in wanted for p in (2*e,2*e+1)})
        # In the upper-end case, two paired labels form each four-group slot.
        triple_count = min(h,len(spare))
        quad_pairs = []
        left,right = [],[]
        for i,e in enumerate(wanted):
            a,b = groups[2*e].pop(),groups[2*e+1].pop()
            calls.append((a,b))
            reserves[e].append(b)
            if i < triple_count:
                p = groups[spare[i]].pop()
                calls.append((a,p))
                left.append(a); right.append(p)
            else:
                quad_pairs.append(a)
        unmerged = [groups[p].pop() for p in spare[triple_count:]] + quad_pairs
        assert len(unmerged)%2 == 0
        for a,b in zip(unmerged[::2],unmerged[1::2]):
            calls.append((a,b))
            left.append(a); right.append(b)
        assert len(left)==len(right)==width
        teams.extend((left,right))
    assert all(not row for row in groups)
    other = [[reserves[e].pop() for e in row] for row in singles]
    for a,b,i,j in last:
        u,v = reserves[a].pop(),reserves[b].pop()
        calls.append((u,v))
        other[i].append(u); other[j].append(v)
    assert all(not row for row in reserves)
    teams.extend(other)
    assert len(teams)==m and all(len(t)==width for t in teams)
    for team in teams:
        calls.extend(cube(team))
    missed_groups = h + 2*((h//2)%2)
    assert upper(n)-len(calls) == Fraction(missed_groups,4)
    return calls, missed_groups*width*width


def verify(width,h,walks):
    n=(2*width+h)*width
    calls,missing = schedule(width,h)
    assert len(calls)==len({tuple(sorted(e)) for e in calls})
    sources=[1<<i for i in range(n)]
    for a,b in calls:
        assert a!=b and not sources[a]&sources[b]
        sources[a]=sources[b]=sources[a]|sources[b]
    reached=sum(bin(x).count('1') for x in sources)
    assert reached == n*n-missing
    if walks:
        assert check_schedule(range(n),calls)==reached
    print(width,h,n,len(calls),upper(n)-len(calls),missing,flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('width',type=int,nargs='+')
    parser.add_argument('--walks',action='store_true')
    args=parser.parse_args()
    print('width h n calls dyadic-deficit missing-ordered-pairs')
    for width in args.width:
        for h in range(1,2*width,2):
            verify(width,h,args.walks)
