"""Fixed independent targets in perfectly matched trees, Python 3.12."""
from heapq import heappop, heappush

ARM = [(i, i+1) for i in range(9)] + [(8, 10), (10, 11), (10, 12), (12, 13)]
W = (0, 2, 5, 7, 9, 10, 13)
TINY = [(i, i+1) for i in range(13)] + [(12, 14), (14, 15), (14, 16), (16, 17),
                                         (0, 18), (18, 19), (19, 20), (20, 21)]
WT = (0, 2, 4, 7, 9, 11, 13, 14, 17, 19, 21)


def structure(edges, white):
    n = 2*len(white)
    assert len(set(white)) == len(white)
    assert all(0 <= i < n for i in white)
    assert len(edges) == len(set(edges)) == n-1
    adj = [set() for _ in range(n)]
    reach = {0}
    for i,j in edges:
        assert 0 <= i < j < n and (i not in white or j not in white)
        adj[i].add(j)
        adj[j].add(i)
    for _ in range(n):
        reach |= {v for u in reach for v in adj[u]}
    assert len(reach) == n
    assert all(i+1 in adj[i] for i in range(0, n, 2))
    return adj


def init(edges, white):
    adj = structure(edges, white)
    moves = [(1 << i | 1 << j, 1 << k, 2)
             for j, row in enumerate(adj) for i in row for k in row if i != k]
    masks = [1 << i | 1 << j for i, j in edges]
    return (1 << len(adj))-1, sum(1 << i for i in white), moves, masks

def small():
    full, target, moves, masks = init(TINY, WT)
    for holes in (1, 3, 1 | 1 << 18):
        seen = set()
        stack = [full ^ holes]
        best = total = 0
        while stack:
            p = stack.pop()
            if p in seen:
                continue
            seen.add(p)
            if all(p & a != a for a in masks):
                best = max(best, (p & target).bit_count())
                total = max(total, p.bit_count())
            else:
                stack.extend(p ^ x ^ y for x,y,_ in moves if p & x == x and not p & y)
        assert best == (4 if holes == 1 else 5)
        print("small", holes, len(seen), best, total)


def bound():
    full, target, moves, masks = init(ARM, W)
    moves.extend(((1, 0, 1), (0, 1, 0), (1, 2, 1), (3, 0, 3)))
    dist = {full: 0}
    paths = {full: ()}
    queue = [(0, full)]
    while queue:
        cost, p = heappop(queue)
        if dist[p] != cost:
            continue
        for x,y,c in moves:
            if p & x == x and not p & y:
                q = p ^ x ^ y
                if q not in dist or dist[q] > cost+c:
                    dist[q] = cost+c
                    paths[q] = paths[p] + ((x,y),)
                    heappush(queue, (cost+c, q))
    assert len(dist) == 1 << 14
    values = []
    for p in range(1 << 14):
        for x,y,c in moves:
            if p & x == x and not p & y:
                assert dist[p ^ x ^ y] <= dist[p]+c
        if all(p & a != a for a in masks):
            values.append(3*(p & target).bit_count() + 2*(14-p.bit_count()) - dist[p])
    print("bound", len(dist), len(values), max(values))
    assert dist[full] == 0 and max(values) == 10
    result = {}
    symbols = {(1,0): "D", (0,1): "C", (1,2): "L", (3,0): "U"}
    for p in (10794, 10517, 10276, 10277, 10245):
        w = "".join(symbols.get(step, "") for step in paths[p])
        result[w] = paths[p]
        print(w, p, (p & target).bit_count())
    assert set(result) == {"U", "D", "DL", "DLC", "DC"}
    return result


# A list of transfers at the center:
# Use ("U",i), ("L",i) and ("D",i,j). The latter transfers one peg from arm i to arm j.
# Arm -1 is the external leaf.
def plan(k, start):
    if start and k == 1:
        return [("D",0,-1)]
    if not start and k == 1:
        return [("U",0)]
    if k == 2:
        if start:
            return [("D",0,-1), ("U",1), ("L",0)]
        return [("U",1), ("D",0,-1)]
    if k == 3:
        if start:
            return [("D",0,-1), ("U",1), ("L",0), ("U",2), ("D",-1,0)]
        return [("U",1), ("D",0,-1), ("U",2), ("L",0)]
    if k == 4 and not start:
        return [("U",1), ("D",0,-1), ("U",2), ("D",3,0)]
    prev = plan(k-3, start)
    h = next(i for i,t in enumerate(prev) if t[0] == "D")
    _,i,j = prev[h]
    a,b,c = k-3,k-2,k-1
    chain = [("D",a,j), ("U",b), ("L",a), ("U",c), ("D",i,a)]
    return prev[:h] + chain + prev[h+1:]


def replay(k, start, paths):
    def first(i):
        return 0 if i < 0 else 2+14*i

    edges = [(0,1)]
    white = [0]
    for i in range(k):
        b = first(i)
        edges.append((1,b))
        edges.extend((b+u,b+v) for u,v in ARM)
        white.extend(b+u for u in W)
    adj = structure(edges, white)
    state = set(range(2-start, 2+14*k))

    def jump(u, v, w):
        assert u in state and v in state and w not in state
        assert u in adj[v] and w in adj[v]
        state.remove(u)
        state.remove(v)
        state.add(w)

    program = plan(k, start)
    word = [""]*k
    for step in program:
        if step[1] >= 0:
            word[step[1]] += step[0]
        if step[0] == "D" and step[2] >= 0:
            word[step[2]] += "C"
    queue = [list(reversed(paths[w])) for w in word]

    def advance(i, end):
        if i < 0:
            return
        b = first(i)
        while queue[i]:
            x,y = queue[i].pop()
            if (x,y) == end:
                return
            assert x.bit_count() == 2 and y.bit_count() == 1
            u,v = (b+h for h in range(14) if x >> h & 1)
            w = b+y.bit_length()-1
            if w in adj[u]:
                u,v = v,u
            jump(u,v,w)
        assert end is None

    for step in program:
        op,i = step[:2]
        if op == "U":
            advance(i, (3,0))
            jump(first(i)+1, first(i), 1)
        elif op == "L":
            advance(i, (1,2))
            jump(1, first(i), first(i)+1)
        else:
            j = step[2]
            advance(i, (1,0))
            advance(j, (0,1))
            jump(first(i), 1, first(j))
    for i in range(k):
        advance(i, None)
    assert all(not (adj[v] & state) for v in state)
    assert len(set(white) & state) == (10*k+start+1)//3


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    small()
    plans = bound()
    for i in range(1, 31):
        for s in (0,1):
            replay(i,s,plans)
    print("replayed", 60)
