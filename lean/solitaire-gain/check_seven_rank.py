"""Check sharpness, the two extremal shapes, and the low ranks for seven holes."""
from collections import Counter
from itertools import permutations
import sys
from check_example import jumps, successors, terminal_counts

XY = (7, 8)
square = {(0,1), (0,7), (1,8), XY}


def join(g, n, mask):
    return g | {(j,n) for j in range(7) if mask>>j&1}


def dense(b, q):
    g = square | {(0,2),(1,3),(0,8),(1,7),(2,3),(0,9),(1,9)}
    for n,z in enumerate(([48,48,80,80] if b else [112,32,64]) + [28]*q, 10):
        g = join(g,n,z)
    return n+1,g


def sparse(beta):
    g = square | {(0,2),(1,3),(2,9),(2,11),(3,10),(4,9),(5,10),(5,11),(6,9)}
    if beta == 4:
        g.add((0,8))
    for n,z in enumerate(([1,2] if beta==2 else [3])+[8,16,64],12):
        g = join(g,n,z)
    return n+1,g


def direct(n, g):
    full = frozenset(range(n))
    return max(terminal_counts(jumps(g), [full-{v} for v in full]))


def covers(n, g, must=0):
    return [frozenset(i for i in range(n) if a>>i&1)
            for a in range(1<<n) if a.bit_count()<=8 and a&must==must
            and all(a & ((1<<u)|(1<<v)) for u,v in g)]


def copies(n, g, mask):
    whole = frozenset(range(n))
    stack = covers(n,g)
    assert stack and {len(z) for z in stack}=={8}
    for i in range(n,n+7):
        g = join(g,i,mask)
    moves = jumps(g)
    seen = set(stack)
    for s in stack:
        assert len(s)>1
        for t in successors(moves,s):
            canon = (t&whole) | frozenset(range(n,n+len(t-whole)))
            if canon not in seen:
                seen.add(canon)
                stack.append(canon)
    return len(seen)


def patterns(types,cost,hits):
    # At minimum cost no positive-cost type may be duplicated.
    tri, = (t for t in types if t.bit_count()==3)
    pos = [t for t in types if t!=tri]

    def visit(i, left, union):
        if left==0:
            if union|tri in hits:
                yield ()
            return
        for j in range(i,len(pos)):
            t = pos[j]
            for tail in visit(j+1,left-3+t.bit_count(),union|t):
                yield (t,)+tail

    for seq in visit(0,cost,0):
        yield seq,tri


def signature(n,g,tri,p):
    inner = {tuple(sorted((p[a],p[b]))) for a,b in g if b<9}
    groups = sorted(sum(1<<p[a] for a,b in g if b==i) for i in range(9,n))
    return inner,groups,sum(1<<p[a] for a in range(7) if tri>>a&1)


def shape(n,g,tri):
    for b in (0,1):
        q = n-13-b
        if q not in (1,2):
            continue
        size,h = dense(b,q)
        ref = signature(size,h,28,range(9))
        for middle in permutations(range(2,7)):
            if signature(n,g,tri,(0,1,*middle,7,8))==ref:
                return b,q
    raise ValueError("unclassified")


def main():
    results = Counter()
    for line in sys.stdin:
        w = line.split()
        if w[0] not in ("core","small"):
            continue
        n,cost = map(int,w[1:3])
        g = {tuple(map(int,s.split("-"))) for s in w[3:]}
        assert XY in g and len(g)==len(w)-3
        if w[0]=="small":
            assert n==16 and len(g)==17 and direct(n,g)>=8
            results["small"] += 1
            continue
        types = list(map(int,next(sys.stdin).split()[1:]))
        hits = set(map(int,next(sys.stdin).split()[1:]))
        for seq,tri in patterns(types,cost,hits):
            m,h = n,g
            for t in seq:
                h = join(h,m,t)
                m += 1
            assert len(h)-m+1 == 2*m-22
            # If a cover including all three neighbours reduces already,
            # it gives a successful play even after any number of copies.
            if 1 in terminal_counts(jumps(h),covers(m,h,tri)):
                results["excluded"] += 1
                continue
            results[shape(m,h,tri)] += 1
    print(results)
    assert results=={"small":2,"excluded":2,(0,1):4,(1,1):4,(0,2):8,(1,2):8}
    for b in (0,1):
        n,g = dense(b,1)
        assert direct(n,g)>=n-8
        n,g = dense(b,2)
        assert (direct(n,g),direct(n,g-{XY}))==(n-9,n-7)
        print("dense",b,n,copies(n,g,28))
    for beta in (2,3,4):
        n,g = sparse(beta)
        assert len(g)-n+1==beta
        assert (direct(n,g),direct(n,g-{XY}))==(n-9,n-7)
        print("sparse",beta,n,copies(n,g,1))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
