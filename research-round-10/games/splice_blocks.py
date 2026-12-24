"""Blockwise intersection certificates for extending inherited prime circles."""
from collections import Counter
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research-round-7/games'))
from extend_circle import circles, sieve, edges, insert, verify

prime = sieve(1002**2)


def bound(flags, block):
    # Each cyclic edge joins two distinct parities except the compulsory 1--3.
    # Keep parity classes separate; their index order is the cyclic edge order.
    total = 0
    for group in flags:
        for p in range(0,len(group),block):
            total += max(0, sum(group[p:p+block]))
    return total


for initial in list(circles())[:2]:
    c = initial
    sizes = Counter()
    exact_min = len(c)
    for line in (ROOT/f'research-round-8/games/chain-{len(c)}.txt').read_text().splitlines():
        n,x,y,i,j = map(int,line.split())
        assert n == len(c)
        edge_list = list(edges(c))
        alternatives = []
        for u,v in ((x,y),(y,x)):
            groups = [[],[]]
            for a,b in edge_list:
                groups[a%2].append(int(prime[a*u-1]) + int(prime[b*v-1])-1)
            alternatives.append(groups)
        exact = max(bound(groups,1) for groups in alternatives)
        exact_min = min(exact_min,exact)
        assert exact >= 2
        for block in (64,32,16,8,4,2,1):
            estimate = max(bound(groups,block) for groups in alternatives)
            assert estimate <= exact
            if estimate >= 2:
                sizes[block] += 1
                break
        c = insert(c,x,y,i,j)
    verify(c)
    print('chain',len(initial), 'end',len(c), 'largest passing block among 1..64',
          sorted(sizes.items()),'minimum of best directed hit counts',exact_min)
