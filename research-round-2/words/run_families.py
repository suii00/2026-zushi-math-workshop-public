"""Count literal binary abelian-square factors with at most five runs."""
from itertools import groupby, product
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'research-round-1'/'05-08'))
from seven_runs import all_squares


def families(runs):
    # Identical first letter and identical positive run lengths encode the
    # same literal factor, including factors drawn from different windows.
    found = {(i, 2*k) for i in range(2)
             for k in range(1, 1 + max(runs[i::2])//2)}
    for j in range(len(runs)-2):
        a,b,c = runs[j:j+3]
        if b % 2 == 0:
            found.update((j%2,u,b,u) for u in range(1,min(a,c)+1))
    for j in range(len(runs)-3):
        a,b,c,d = runs[j:j+4]
        if a >= c:
            found.update((j%2,c,b,c,v) for v in range(1,min(b,d)+1) if (b-v)%2 == 0)
        if d >= b:
            found.update((j%2,u,b,c,b) for u in range(1,min(a,c)+1) if (c-u)%2 == 0)
    for j in range(len(runs)-4):
        a,b,c,d,e = runs[j:j+5]
        if b == d:
            for u in range(1,a+1):
                for v in range(1,e+1):
                    if abs(u-v) <= c and (u+v+c)%2 == 0:
                        found.add((j%2,u,b,c,d,v))
        elif (b-d)%2 == 0:
            if b > d:
                found.update((j%2,c+v,b,c,d,v) for v in range(1,min(e,a-c)+1))
            else:
                found.update((j%2,u,b,c,d,c+u) for u in range(1,min(a,e-c)+1))
    return found


def encode(word):
    return (int(word[0]=='b'), *(len(list(g)) for _,g in groupby(word)))


def compare(runs):
    word = ''.join('ab'[j%2]*r for j,r in enumerate(runs))
    actual = {encode(s) for s in all_squares(word)}
    can_certify = families(runs)
    assert can_certify == {x for x in actual if len(x)<=6}, runs
    return len(actual),len(can_certify)


if __name__ == '__main__':
    for runs in product(range(1,4),repeat=7):
        compare(runs)
    prev = (6,3,1,1,7,3,7)
    print('prior obstruction: full, at most 5 runs =',compare(prev))
    below = 0
    minimum = 100
    example = None
    for runs in product((1,2,3,4,6,7), repeat=7):
        slack = len(families(runs)) - sum(runs)//4
        minimum = min(minimum,slack)
        if slack<0:
            below += 1
            if example is None or (sum(runs),runs) < (sum(example),example):
                example = runs
    print('grid',6**7,'minimum slack',minimum,'below',below,'smallest failing',example)
    if example:
        print('smallest failing full, at most 5 runs',compare(example))
