"""A necessary word condition on odd paths, with exact integer arithmetic."""


def negative(a,b):
    # 2*(a+b*phi) = 2*a+b + b*sqrt(5).
    r=2*a+b
    return (r<0 and r*r>5*b*b) if b>=0 else (r<0 or r*r<5*b*b)


def possible_prefix(w):
    c,d,u,l=map(w.count,'CDUL')
    t=max(0,c-d-u-l)
    # U + (phi-1)(D-C) + (2phi-3)L + (4-2phi)t < phi.
    return negative(u-d+c-3*l+4*t,d-c+2*l-2*t-1)


def letters(w):
    if not w:
        return 'DU'
    if w[-1]=='U':
        return 'C'
    return 'CDUL'


def candidate_words():
    paths=['']
    out=set()
    for w in paths:
        if w and 2*(w.count('U')-w.count('L'))>=w.count('C')+w.count('D'):
            out.add(w)
        for a in letters(w):
            v=w+a
            if not possible_prefix(v):
                continue
            b=v.count('C')+v.count('D')
            if b<=8 and v.count('U')<=6 and b+2*v.count('L')<=12:
                paths.append(v)
    print('prefixes',len(paths),'candidates',len(out))
    return out


def admissible(w):
    return bool(w) and all(a in letters(w[:i]) and possible_prefix(w[:i+1])
                           for i,a in enumerate(w))


def project(w,last):
    # Occupancy of the first vertex determines every intervening toggle.
    body=''
    full=1
    for a in w:
        before=int(a!='C')
        if full!=before:
            body+='L' if full else 'U'
        body+={'D':'','C':'','U':'D','L':'C'}[a]
        full=1-before
    if full!=last:
        body+='L' if full else 'U'
    return body


def strip_two(w):
    for h in (0,1):
        b=project(w,h)
        v=project(b,0)
        if admissible(b) and admissible(v):
            yield v,h


def check():
    states={(w,w,0) for w in candidate_words()}
    for i in (1,2,3):
        states={(w,v,g+h) for w,b,g in states for v,h in strip_two(b)}
        print('pairs removed',i,'rows',len(states),
              'initial words',len({w for w,b,g in states}))
    assert states=={('UC','UC',0),('UCC','UC',1)}
    assert list(strip_two('UC'))==[('UC',0)]
    print(sorted(states))
    print('continuation',list(strip_two('UC')))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    check()
