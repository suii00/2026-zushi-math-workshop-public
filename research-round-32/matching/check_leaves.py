from functools import cache
from itertools import combinations
from check_prescribed_small import bits

def inspect(n, edges):
    v = (1 << n)-1
    adj = [0]*(v+1)
    for a,b in edges:
        adj[a] |= b
        adj[b] |= a
    for i in range(1,v+1):
        a = i & -i
        adj[i] = adj[a] | adj[i-a]
    a = 1
    while adj[a] & ~a:
        a |= adj[a]
    if a != v:
        return 0,0,0
    I = [i for i in range(v+1) if not i & adj[i]]
    size = int.bit_count
    alpha = max(map(size,I))
    gain = max(size(i)-3*size(adj[i]) for i in I)
    @cache
    def play(p):
        if not adj[p] & p:
            return size(p)
        return max(play(p-a-b+c) for b in bits(p)
                   for a in bits(adj[b] & p) for c in bits(adj[b] & ~p))
    count = 0
    for x in bits(v):
        for y in bits(adj[x] & (x-1)):
            f = play(v-x),play(v-y),play(v-x-y)
            assert sum(f)-max(f) >= alpha+gain
            count += 1
    if n == 13:
        assert (alpha,gain) == (7,1)
    return 1,count,int(gain>0)

for n in range(2,7):
    e = list(combinations(bits((1<<n)-1),2))
    counts = (inspect(n,(e[b.bit_length()-1] for b in bits(m)))
              for m in range(1<<len(e)))
    print(n,*map(sum,zip(*counts)))
example = [(0,j) for j in range(1,5)] + list(combinations(range(5,9),2))
example += [(0,5),(0,9),(0,11),(9,10),(11,12)]
print(13,*inspect(13,((1<<i,1<<j) for i,j in example)))
