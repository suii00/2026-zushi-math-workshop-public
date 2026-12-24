"""Find and replay root-occupied solitaire end positions on the P5 double broom."""
from collections import deque
from functools import lru_cache
from itertools import permutations


def branches(p, q):
    edges = [(0,1),(1,2),(2,3),(3,4),(0,5),(5,6),(0,7),(7,8)]
    edges.extend((6,i) for i in range(9,9+p))
    edges.extend((8,i) for i in range(9+p,9+p+q))
    return edges


def solve(p, q):
    edges = branches(p, q)
    n = 9 + p + q
    neighbors = [set() for _ in range(n)]
    for i,j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    moves = [(i,j,k) for j,row in enumerate(neighbors)
             for i,k in permutations(sorted(row),2)]
    whole = (1<<n)-1
    starts = [whole ^ (1<<i) for i in range(n)]
    queue = deque(starts)
    parent = {s: None for s in starts}
    isolated = lambda s: all(s & (1<<i) == 0 or s & (1<<j) == 0 for i,j in edges)
    alpha = max(bin(s).count("1") for s in range(whole+1) if isolated(s))
    leaf_parents = (1<<6)|(1<<8)
    while queue:
        s = queue.popleft()
        if s&1 and not s&leaf_parents and 2*bin(s).count("1") >= alpha and isolated(s):
            out, last = [], s
            while parent[s] is not None:
                s, mv = parent[s]
                out.append(mv)
            return starts.index(s), out[::-1], alpha, last
        for i,j,k in moves:
            i_bit, j_bit, k_bit = 1<<i, 1<<j, 1<<k
            if s&i_bit and s&j_bit and not s&k_bit:
                dest = s^i_bit^j_bit^k_bit
                if dest not in parent:
                    parent[dest] = s, (i,j,k)
                    queue.append(dest)
    raise ValueError("No qualifying end position")


def replay(p, q, hole, moves):
    occupied = set(range(9+p+q)) - {hole}
    edges = {frozenset(e) for e in branches(p,q)}
    for i,j,k in moves:
        assert frozenset((i,j)) in edges and frozenset((j,k)) in edges
        assert {i,j} <= occupied and k not in occupied
        occupied -= {i,j}
        occupied.add(k)
    assert 0 in occupied and 6 not in occupied and 8 not in occupied
    assert all(not edge <= occupied for edge in edges)
    return occupied


def exclude_maximum(p, q):
    edges = branches(p,q)
    n = 9+p+q
    neighbors = [set() for _ in range(n)]
    for i,j in edges:
        neighbors[i].add(j); neighbors[j].add(i)
    moves = [(1<<i,1<<j,1<<k) for j,row in enumerate(neighbors)
             for i,k in permutations(row,2)]
    @lru_cache(None)
    def reverse_to_start(s,steps):
        if not steps: return bin(s).count("1")==n-1
        return any(reverse_to_start(s^i^j^k,steps-1) for i,j,k in moves
                   if not s&(i|j) and s&k)
    maximum = []
    for core in range(512):
        s = core
        if not core & (1<<6): s |= ((1<<p)-1)<<9
        if not core & (1<<8): s |= ((1<<q)-1)<<(9+p)
        if any(s&(1<<i) and s&(1<<j) for i,j in edges): continue
        k=bin(s).count("1")
        assert k<=p+q+4
        if k==p+q+4: maximum.append(s)
    assert maximum and not any(reverse_to_start(s,4) for s in maximum)
    return len(maximum)


if __name__ == "__main__":
    for p,q in ((1,1),(1,2),(2,1),(2,2)):
        hole, moves, alpha, last = solve(p,q)
        end = replay(p,q,hole,moves)
        assert last == sum(1<<i for i in end)
        print((p,q), "alpha",alpha,"hole",hole,"moves",moves,"end",sorted(end))
    # Relabel the two original leaves; new leaves stay occupied at every step.
    hole, moves, _, _ = solve(1,1)
    for p in range(1,10):
        for q in range(1,10):
            rename = lambda v: (9+p if v==10 else v)
            end = replay(p,q,rename(hole),[tuple(map(rename,m)) for m in moves])
            assert len(end) == p+q+3
    print("Counts of maximum end-position candidates, each unable to reverse four steps:")
    for p in range(1,6): print(p,[exclude_maximum(p,q) for q in range(1,6)])
