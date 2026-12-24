"""Construct the stated disjoint literal square families; compare with direct factors."""
import argparse
from itertools import product


def witnesses(s, t, a, b, m):
    p = a+b
    whole = '0'*s + ('1'*b+'0'*a)*(m-1) + '1'*b+'0'*t
    l = min(a,s)
    r = min(a,t)
    central = whole[s-l : len(whole)-(t-r)]
    found = {'0'*(2*i) for i in range(1,max(s,t,a)//2+1)}
    found.update('1'*(2*i) for i in range(1,b//2+1))
    total = max(s,t,a)//2 + b//2
    for j in range(1,len(central)//(2*p)+1):
        h = j*p
        starts = min(p,len(central)-2*h+1)
        total += starts
        for k in range(starts):
            sq = central[k:k+2*h]
            assert sq[:h] == sq[h:] and '0' in sq and '1' in sq
            found.add(sq)
    assert len(found) == total and total >= len(whole)//4 + 1
    # Independent literal enumeration over all starts and all possible half lengths.
    actual = {whole[i:i+2*h] for i in range(len(whole))
              for h in range(1,(len(whole)-i)//2+1)
              if whole[i:i+h] == whole[i+h:i+2*h]}
    assert found <= actual
    return total - len(whole)//4 - 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('round', type=int,choices=(7,8,9))
    args = parser.parse_args()
    cases=0
    zeros=0
    for a,b,x,y in product(range(1,6),repeat=4):
        s,t = (a+x-1,a+y-1) if args.round==7 else (x,y)
        for m in ([3] if args.round<9 else range(4,12)):
            extra=witnesses(s,t,a,b,m)
            cases+=1
            zeros+=extra==0
    print('round',args.round,'checked words',cases,'tight constructed lower bound',zeros)


if __name__=='__main__':
    main()
