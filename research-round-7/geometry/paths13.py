"""Rooted double broom with a variable path handle, all pendant leaves untouched."""
from collections import deque
from itertools import permutations


def path_core(length):
    # 0=root, 1,2 and 3,4 are stem/support pairs. Path starts at 5.
    path = [0] + list(range(5,5+length))
    return [(0,1),(1,2),(0,3),(3,4)] + list(zip(path,path[1:]))


def solve(length):
    edges=path_core(length)
    n=5+length
    whole=(1<<n)-1
    adj=[[] for _ in range(n)]
    for i,j in edges:
        adj[i].append(j); adj[j].append(i)
    moves=[(1<<i,1<<j,1<<k) for j,row in enumerate(adj) for i,k in permutations(row,2)]
    edge_masks=[1<<i | 1<<j for i,j in edges]
    q=deque((whole^(1<<i)) for i in range(n))
    parent=dict.fromkeys(q)
    while q:
        s=q.popleft()
        if s&1 and not s&20 and all(s&m != m for m in edge_masks):
            moves_used=[]
            end=s
            while parent[s] is not None:
                s,m=parent[s]
                moves_used.append(m)
            return (whole^s).bit_length()-1, moves_used[::-1], [i for i in range(n) if end>>i&1]
        for i,j,k in moves:
            if s&i and s&j and not s&k:
                t=s^i^j^k
                if t not in parent:
                    parent[t]=(s,tuple(a.bit_length()-1 for a in (i,j,k)))
                    q.append(t)
    return None


if __name__=='__main__':
    for l in range(2,12):
        answer=solve(l)
        print('length',l, answer)
