"""Exact certificate for co-avoiding every ordinary square of period >=2 and long shuffle squares."""
from collections import deque
from fractions import Fraction as Q
from itertools import product

def automaton(periods):
    edges=[{}]
    terminal=set()
    for period in periods:
        for root in product(range(4),repeat=period):
            state=0
            for symbol in root+root:
                if symbol not in edges[state]:
                    edges[state][symbol]=len(edges)
                    edges.append({})
                state=edges[state][symbol]
            terminal.add(state)
    failure=[0]*len(edges)
    queue=deque()
    for symbol in range(4):
        if symbol in edges[0]:
            queue.append(edges[0][symbol])
        else:
            edges[0][symbol]=0
    while queue:
        state=queue.popleft()
        for symbol in range(4):
            fallback=edges[failure[state]][symbol]
            if symbol not in edges[state]:
                edges[state][symbol]=fallback
                continue
            child=edges[state][symbol]
            failure[child]=fallback
            if fallback in terminal:
                terminal.add(child)
            queue.append(child)
    reachable=[0]
    index={0:0}
    for state in reachable:
        for child in edges[state].values():
            if child not in terminal and child not in index:
                index[child]=len(reachable)
                reachable.append(child)
    return [[index[child] for child in edges[state].values() if child in index] for state in reachable]

def extend(graph,counts):
    return [sum(counts[t] for t in row) for row in graph]

base=Q(3717,1000)
beta=Q(3719,1000)
growth=Q(37212,10000)
ratio=Q(9,2)
point=Q(13664,100000)
graph=automaton([2])
counts=[1]*len(graph)
phi=Q(1)
for i in range(1,32):
    counts=extend(graph,counts)
    phi+=Q(3,4)*counts[0]*point**i
phi+=Q(3,4)*(4*point)**32/(1-4*point)
assert phi<point*base**2
print("rise generating series bound",float(phi),"supersolution",float(point*base**2))

graph=automaton(range(2,8))
weights=[1]*len(graph)
for depth in range(1,65):
    new=extend(graph,weights)
    if all(growth.denominator*b>=growth.numerator*a for a,b in zip(weights,new)):
        break
    weights=new
else:
    raise AssertionError("no lower growth certificate")
assert max(weights)*ratio.denominator<=min(weights)*ratio.numerator
print("reachable states",len(graph),"weight depth",depth-1,"min",min(weights),"max",max(weights))
r=4/beta**2
ordinary=beta*ratio*r**8/(1-r)
N=12000
# Round a block of 1000 root length units upward before raising to power 12.
decay=(base/beta)**2000
assert decay<Q(35,100)
shuffle=beta*ratio*Q(4,3)*point*base**2*Q(35,100)**12
assert ordinary+shuffle < growth-beta
print("ordinary tail",float(ordinary),"shuffle tail",float(shuffle),"allowed",float(growth-beta),"N",N)
