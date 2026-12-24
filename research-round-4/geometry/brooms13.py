"""Two length-three branches, with and without an extra leaf at the first stem."""
from collections import deque
from itertools import permutations


def graph(p,q,extra):
    # Root 0; left arm 0-1-2-A; right arm 0-3-4-B. Optional leaf L on 1.
    count=5+p+q+int(extra)
    edges=[(0,1),(1,2),(0,3),(3,4)]
    edges.extend((2,a) for a in range(5,5+p))
    edges.extend((4,b) for b in range(5+p,5+p+q))
    if extra: edges.append((1,count-1))
    neighbors=[[] for _ in range(count)]
    for a,b in edges:
        neighbors[a].append(b);neighbors[b].append(a)
    moves=[(a,b,c) for b in range(count) for a,c in permutations(neighbors[b],2)]
    return count,edges,moves


def census(p,q):
    size,_,moves=graph(p,q,False)
    start=(1<<size)-2
    queue=deque([start])
    seen={start}
    while queue:
        board=queue.popleft()
        for a,b,c in moves:
            if board>>a&1 and board>>b&1 and not board>>c&1:
                nxt=board^(1<<a)^(1<<b)^(1<<c)
                if nxt not in seen:
                    seen.add(nxt);queue.append(nxt)
    def signature(s):
        missing=lambda ids:sum(1-(s>>v&1) for v in ids)
        return s&31,missing(range(5,5+p)),missing(range(5+p,size))
    return {signature(s) for s in seen}


def six_jumps(p,q):
    size,edges,moves=graph(p,q,True)
    b=5+p
    extra=size-1
    program=[(2,1,0),(3,0,1),(extra,1,0),(b,4,3),(0,3,4),(b+1,4,b)]
    board=set(range(1,size))
    for a,v,c in program:
        assert (a,v,c) in moves and {a,v}<=board and c not in board
        board=board.difference({a,v})|{c}
    expected=set(range(5,5+p+q))-{b+1}
    assert board==expected and all(not {a,v}<=board for a,v in edges)
    if p+q>=4:
        assert 2*len(board)>=p+q+2


if __name__=='__main__':
    symbolic={(7,0,0),(10,0,1),(10,1,0),(12,0,0),(18,0,0),(25,0,0),(30,0,0)}
    for p in range(1,10):
        for q in range(1,10):
            assert census(p,q)==symbolic
    for p in range(1,20):
        for q in range(2,20):
            six_jumps(p,q)
    print('bare branches: all 81 explicit graphs give the same seven quotient states')
    print('extra leaf at the stem: 342 direct simulations, 6 moves, p+q-1 isolated pegs')
