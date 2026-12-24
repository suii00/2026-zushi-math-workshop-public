"""Classify every prime edge in optimal integral bipartite degree-two subgraphs."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'research-round-12'))
from candidate_checks_06_11 import Flow, prime_sieve

prime = prime_sieve(402**2)


def classify(n):
    network = Flow(n+2)
    edges = []
    for odd in range(1,n+1,2):
        network.add(n,odd-1,2)
        for even in range(2,n+1,2):
            if prime[odd*even-1]:
                network.add(odd-1,even-1,1)
                edges.append((odd,even,network.graph[odd-1][-1]))
    for even in range(2,n+1,2):
        network.add(even-1,n+1,2)
    assert network.maximum(n,n+1)==n
    children = [[] for _ in range(n)]
    parents = [[] for _ in range(n)]
    for o,e,arc in edges:
        a,b = (o-1,e-1) if arc[1] else (e-1,o-1)
        children[a].append(b)
        parents[b].append(a)

    def visit(v, graph, seen, done):
        if v not in seen:
            seen.add(v)
            for w in graph[v]:
                visit(w,graph,seen,done)
            done.append(v)
    order = []
    seen = set()
    for v in range(n):visit(v,children,seen,order)
    groups = {}
    seen.clear()
    for v in reversed(order):
        group = []
        visit(v,parents,seen,group)
        for w in group:groups[w]=v
    return {(o,e):('free' if groups[o-1]==groups[e-1] else
                   ('absent' if arc[1] else 'forced')) for o,e,arc in edges}


def brute(n):
    # Every spanning even cycle decomposes into two disjoint perfect matchings.
    odds = range(1,n+1,2)
    perfect = []
    for seq in permutations(range(2,n+1,2)):
        edges = frozenset(zip(odds,seq))
        if all(prime[a*b-1] for a,b in edges):perfect.append(edges)
    all_edges = {(o,e) for o in odds for e in range(2,n+1,2) if prime[o*e-1]}
    must = set(all_edges)
    may = set()
    for j,first in enumerate(perfect):
        for second in perfect[:j]:
            if first.isdisjoint(second):
                must.intersection_update(first|second)
                may.update(first|second)
    return {p: 'absent' if p not in may else ('forced' if p in must else 'free') for p in all_edges}


if __name__=='__main__':
    exceptional = []
    total = 0
    for n in range(8,401,2):
        labels=classify(n)
        if n<=14: assert labels==brute(n)
        counts=Counter(labels.values())
        total+=len(labels)
        if counts['free']<len(labels):
            exceptional.append(n)
            if n<=24 or n>100:
                print('n',n,dict(counts),'first forced',next((p for p,k in labels.items() if k=='forced'),None),
                      'first absent',next((p for p,k in labels.items() if k=='absent'),None))
    print('n with restricted prime edges',exceptional,'total edge decisions',total)
