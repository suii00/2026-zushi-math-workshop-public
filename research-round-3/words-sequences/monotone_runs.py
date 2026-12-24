"""Verify the literal distinct-square construction for the two monotonicity cases."""
from itertools import combinations, product


def check(runs):
    if runs[0] > runs[2]:
        return check(runs[::-1])
    word = ''.join('ab'[i%2]*n for i,n in enumerate(runs))
    found = {'a'*(2*h) for h in range(1,1+runs[6]//2)}
    found.update('b'*(2*h) for h in range(1,1+max(runs[1::2])//2))
    same = runs[1] < runs[3]
    for j in (range(4) if same else (1,3)):
        outer,inner,center,last = runs[j:j+4]
        a,b = 'ab'[j%2],'ba'[j%2]
        for u in range(1,min(outer,center)+1):
            if (u-center)%2 == 0:
                found.add(a*u+b*inner+a*center+b*inner)
        if not same:
            for v in range(1,inner+1):
                if (inner-v)%2 == 0:
                    found.add(a*center+b*inner+a*center+b*v)
        assert last >= inner
    for s in found:
        m = len(s)//2
        assert m*2 == len(s) and s[:m].count('a') == s[m:].count('a') and s in word
    a,b,c,d,e,f,g = runs
    lower = (sum(n//2 for n in (a,b,c,d,f,g)) if same else
             g//2+b//2+sum((n+1)//2 for n in (c,d,e,f))-2)
    assert len(found)>=lower>=sum(runs)//4


if __name__ == '__main__':
    cases=0
    for odd, even in product(combinations(range(1,10),4), combinations(range(1,10),3)):
        for xs, ys in product((odd,odd[::-1]),(even,even[::-1])):
            check((xs[0],ys[0],xs[1],ys[1],xs[2],ys[2],xs[3]))
            cases+=1
    print('literal seven-run witnesses verified for',cases,'inputs with run lengths at most 9')
