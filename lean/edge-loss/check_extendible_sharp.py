"""Check the five-vertex stem in the lower bound with one initial letter."""
from collections import deque

def permitted(w):
    if w[:1] in ('C','L') or (w.startswith('U') and len(w)>=2 and w[1]!='C'):
        return False
    # Subtract phi from the charge. D=phi-1, C=1-phi, L=2phi-3, U=1.
    a=w.count('U')-w.count('D')+w.count('C')-3*w.count('L')
    b=w.count('D')-w.count('C')+2*w.count('L')-1
    # 2(a+b phi) = (2a+b)+b sqrt(5).
    r=2*a+b
    if b>=0:
        return r<0 and r*r>5*b*b
    return r<0 or r*r<5*b*b

def enumerate_stem(initial):
    start=(initial,'','')
    seen={start}
    q=deque([start])
    terminal=set()
    while q:
        m,a,b=q.popleft()
        def add(n,u='',v=''):
            x,y=sorted((a+u,b+v))
            t=(n,x,y)
            if permitted(x) and permitted(y) and t not in seen:
                seen.add(t)
                q.append(t)
        if a and b and not m&10:
            terminal.add((a,b,m))
        # Five stem vertices from the split at bit 0 to the root at bit 4.
        for i in range(3):
            if (m>>i)&7 in (3,6):
                add(m^(7<<i))
        if m&1:
            add(m^1,'L','')
            add(m^1,'','L')
            add(m^1,'D','C')
            add(m^1,'C','D')
            e='C' if m&2 else 'D'
            add(m^3,e,'')
            add(m^3,'',e)
        else:
            add(m^1,'U','')
            add(m^1,'','U')
    return len(seen),terminal


def check():
    for initial,expected in [(15,(20,11)),(7,(23,2))]:
        size,states=enumerate_stem(initial)
        assert (size,len(states))==expected
        assert all(a in ('D','DD','DL','DDL') for a,b,m in states)
        viable=sorted((a,b,m) for a,b,m in states if a=='DL')
        assert viable==([('DL','U',16),('DL','UCU',20)] if initial==15 else [])
        print(initial,size,len(states),viable)


def small():
    # Optional comparison when arbitrary external letters are allowed.
    from check_clique_cover_small import solve
    for k in range(1,5):
        n=4*k+5
        edges=[(i,i+1) for i in range(4)]
        for start in (5,5+2*k):
            edges.append((4,start))
            edges.extend((i,i+1) for i in range(start,start+2*k-1))
        I=sum(1<<v for v in range(0,n,2))
        m,free=solve(n,edges,0,I)
        assert (m,free)==[(6,5),(9,7),(11,10),(13,12)][k-1]
        print(n,m,free,m+2*k+3-n)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    check()
    small()
