"""First two stem/support pairs condense to a peg at the root. Two more arms can be absorbed indefinitely."""
from itertools import product

def strategy(m,length):
    # Each forest arm j is represented by stem 2j+1 and support 2j+2.
    # A temporary arm is the first two handle vertices.
    r=0; h1=2*m+1; h2=2*m+2
    base=2 if m%2==0 else 3
    if base==2:
        moves=[(2,1,r),(3,r,1),(h2,h1,r),(1,r,3),(4,3,r)]
    else:
        moves=[(2,1,r),(3,r,1),(6,5,r),(1,r,5),(h2,h1,r),(5,r,3),(4,3,r)]
    for j in range(base,m,2):
        a,b=2*j+1,2*j+3
        moves.extend([(a,r,1),(b+1,b,r),(1,r,a),(a+1,a,r)])
    moves.extend((2*m+d,2*m+d-1,2*m+d-2) for d in range(4,length+1,2))
    return moves

def replay(m,length,leafsizes):
    n=1+2*m+length
    es=[(0,2*j+1) for j in range(m)]+[(2*j+1,2*j+2) for j in range(m)]
    for j,p in enumerate(leafsizes):
        es.extend((2*j+2,n+t) for t in range(p));n+=p
    handle=[0]+list(range(2*m+1,2*m+length+1))
    es.extend(zip(handle,handle[1:]))
    es={frozenset(e) for e in es}
    board=set(range(1,n))
    for u,v,w in strategy(m,length):
        assert {u,v} in es and {v,w} in es and {u,v}<=board and w not in board
        board-={u,v}; board.add(w)
    assert all(not e<=board for e in es)
    assert len(board)==sum(leafsizes)+(length+1)//2 and 0 in board

if __name__=='__main__':
    for m in range(2,51):
        for L in range(3,101):
            replay(m,L,[1+j%4 for j in range(m)])
    print('4802 explicit instances, m in [2,50], L in [3,100], positive leaf multiplicities 1..4')
