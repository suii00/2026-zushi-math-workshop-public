"""Independent two-site projection check, using relaxed rational weights."""
from functools import cache


def potential(w):
    d,c,u,l=map(w.count,'DCUL')
    # 104*Q bounded below using 8/13 < phi-1 < 5/8.
    return 104*u+64*d-65*c+24*l+78*max(0,c-d-u-l)


def extend(v,c):
    if not v and c in 'CL':
        return False
    if v.endswith('U') and c!='C':
        return False
    if v=="D" and c=="U":  # decreases weight by phi exactly
        return False
    return potential(v+c)<169


def candidates():
    # Use only U<=6 and 2L+C+D<=12 from the count estimates in
    # the proof. The rational tests here are weaker than its prefix test.
    todo=['']
    for w in todo:
        c,d,u,l=map(w.count,'CDUL')
        if w and 2*(u-l)>=c+d:
            yield w
        for x in 'UDLC':
            if not extend(w,x):
                continue
            v=w+x
            if v.count('U')<=6 and v.count('C')+v.count('D')+2*v.count('L')<=12:
                todo.append(v)


@cache
def remove_two(w):
    # Legal actions on the first two sites.  The rest is left as an
    # arbitrary environment subject to the right-hand word checks.
    start=(3,0,'')
    todo=[start]
    seen={start}
    out=set()
    for m,i,v in todo:
        if i==len(w) and m<2 and v:
            out.add((m,v))
        def put(n,j,u):
            t=(n,j,u)
            if t not in seen:
                seen.add(t)
                todo.append(t)
        if i<len(w):
            a,b={'D':(1,0),'U':(3,0),'C':(0,1),'L':(1,2)}[w[i]]
            if m&a==a and not m&b:
                put(m^a^b,i+1,v)
        # 123 toward right (C), 321 left (D), 234 right (L), 432 left (U)
        for a,b,t in [(3,0,'C'),(2,1,'D'),(2,0,'L'),(0,2,'U')]:
            if m&a==a and not m&b and extend(v,t):
                put(m^a^b,i,v+t)
    return out


def check():
    states={(w,w,0) for w in candidates()}
    print('candidates',len(states))
    for i in range(3):
        states={(w,y,h+g) for w,v,g in states for h,y in remove_two(v)}
        print(i+1,len(states),len({w for w,v,g in states}))
    print(sorted(states))
    print('continuation',sorted(remove_two('UC')))
    assert states=={('UC','UC',0),('UCC','UC',1)}
    assert remove_two('UC')=={(0,'UC')}


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    check()
