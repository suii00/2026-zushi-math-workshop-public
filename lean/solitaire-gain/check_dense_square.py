"""Unbounded two-part construction for the square. See DenseSquare.md."""
from collections import Counter
from itertools import combinations
from check_example import jumps, terminal_counts

XY = (7, 8)
FIXED = {(0,1),(0,7),(0,8),(1,7),(1,8),XY,(0,9),(1,9),(0,2),(1,3),(2,3),
         (5,10),(6,10),(5,11),(6,12)}
BASE = frozenset(range(13))-{4}
S = frozenset({0,1,2,3,5,6})


def graph(ps, qs, pairs):
    return (FIXED | {(i,10) for i in ps} | {(i,j) for i in (2,3) for j in qs}
            | pairs)


def certificate():
    # Forget which clones carry pegs. P is either empty or nonempty.
    ps = {13,14}
    qs = {15,16}
    e = graph(ps,qs,{(p,q) for p in ps for q in qs})
    paths = {tuple('P' if x in ps else 'Q' if x in qs else x for x in xyz)
             for xyz in jumps(e)}
    states = [(S|{x},True,0) for x in XY]
    seen = set(states)
    for board,active,num in states:
        assert len(board)+active+num>=2
        for a,b,c in paths:
            take = {a,b}&BASE
            if not take<=board or c in board:
                continue
            q = (a,b).count('Q')
            if num<q:
                continue
            # The two input vertices are adjacent, and P is independent.
            consume = 'P' in (a,b)
            if consume and not active:
                continue
            if c=='P':
                after = [True]
            elif consume:
                after = [False,True]
            else:
                after = [active]
            for new in after:
                z = (board ^ (take | ({c}&BASE)),new,num-q+(c=='Q'))
                if z not in seen:
                    seen.add(z)
                    states.append(z)
    print("patterns",len(paths),"states",len(states),"by Q",
          sorted(Counter(q for _,_,q in states).items()))
    assert len(states)==560


def verify(p,q):
    ps = list(range(13,13+p))
    qs = list(range(13+p,13+p+q))
    vertices = BASE | set(ps) | set(qs)
    edges = {(v,u) for i,v in enumerate(ps) for u in qs[i:i+2]}
    free = sorted({(v,u) for v in ps for u in qs} - edges)
    h = graph(ps,qs,edges)-{XY}
    moves = [(0,2,qs[0]),(1,3,qs[p])]
    moves.extend((qs[i],ps[i],qs[i+1]) for i in range(p-1))
    moves.extend([(qs[p-1],ps[-1],10),(5,10,ps[-1]),
                  (qs[p],ps[-1],10),(10,6,12)])
    s = S|set(ps)
    legal = set(jumps(h))
    for a,b,c in moves:
        assert (a,b,c) in legal and {a,b}<=s and c not in s
        s = s ^ {a,b,c}
    assert s=={12}
    tested = 0
    if len(vertices)<=18:
        starts = [vertices-{v} for v in vertices]
        for t in range(len(free)+1):
            for more in combinations(free,t):
                g = h|set(more)|{XY}
                assert len(g)-len(vertices)+1==4+q+2*p+t
                assert max(terminal_counts(jumps(g),starts))==q+4
                assert max(terminal_counts(jumps(g-{XY}),starts))==q+6
                tested += 1
    return tested


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    certificate()
    print("small pairs",sum(verify(p,q) for p in (1,2) for q in range(p+1,7-p)))
    for p in range(1,65):
        verify(p,2*p+10)
    print("replayed 64 more paths")
