"""Enumerate three-terminal disk joins and verify their unrestricted edge labels."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'research-round-2/geometry-graphs'))
from join import FACES, disk_boundary, girth, good, graph_of, join


def census():
    boundary = disk_boundary(FACES)
    edges, _ = graph_of(FACES)
    freq = Counter()
    allowed = {}
    for p in combinations(boundary, 3):
        for q in permutations(boundary, 3):
            adj, left, right = join(p, q, edges)
            g = girth(adj)
            freq[g, len(set(left+right))] += 1
            if g == 5:
                assert len(adj) == 23
                pairs = sorted((index,u,v) for u, row in enumerate(adj) for v,index in row if u<v)
                allowed[p+q] = adj, [(u,v) for _,u,v in pairs]
    return freq, allowed


if __name__ == '__main__':
    freq, allowed = census()
    if '--graphs' in sys.argv:
        for key, (_, pairs) in allowed.items():
            print(*key, len(pairs), *(n for pair in pairs for n in pair))
    else:
        print('Three-terminal joins by (girth,number of edges):', sorted(freq.items()))
        remaining = dict(allowed)
        for row in (HERE/'ranks14.tsv').read_text().splitlines():
            values = list(map(int,row.split()))
            adj, pairs = remaining.pop(tuple(values[:6]))
            order = values[6:]
            assert sorted(order)==list(range(len(pairs)))
            rank = [0]*len(pairs)
            for i, j in enumerate(order):
                rank[j] = i
            assert good(adj, rank)
        assert not remaining
        print(len(allowed), 'girth-5 joins verified by simple-path enumeration')
