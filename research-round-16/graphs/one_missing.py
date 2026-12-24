"""A 23-vertex extremal ordered graph, and the missing-pair obstruction."""
from collections import Counter
from itertools import combinations

from balanced_gossip import balanced_schedule, upper
from gossip_bounds import check_schedule


def main():
    calls=balanced_schedule(3,8)
    degrees=Counter(v for edge in calls for v in edge)
    v=min(degrees,key=degrees.get)
    others=set(range(24))-{v}
    kept=[e for e in calls if v not in e]
    assert len(kept)==50 and degrees[v]==4
    paths=check_schedule(others,kept)
    print('24-vertex construction reduced at degree',degrees[v],'to',len(kept),'edges, reached pairs',paths)
    n=23;k=n.bit_length()-1
    budget=(2 << k)*(upper(n)-51)
    assert budget==1
    print('if 51 edges at n=23: at most',budget,'missing ordered pair')
    # Independent exhaustive small-state check without identifying relabelings.
    # Once the two endpoints share information they never call each other again.
    for n in range(2,7):
        start=tuple(1<<v for v in range(n));stack=[start];seen={start}
        missing=set()
        while stack:
            row=stack.pop()
            missing.add(n*n-sum(bin(v).count('1') for v in row))
            for i,j in combinations(range(n),2):
                if row[i]&row[j]:continue
                new=list(row);new[i]=new[j]=row[i]|row[j];t=tuple(new)
                if t not in seen:seen.add(t);stack.append(t)
        assert (1 in missing)==(n==3)
        print('n',n,'reachable knowledge states',len(seen),'smallest positive deficiency',min(x for x in missing if x))
if __name__=='__main__': main()
