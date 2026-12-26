"""Direct distances for decorated extra paths with and without an apex."""
from collections import Counter
from check_cactus_apex_small import direct


def check():
    hits = Counter()
    for apex in [False,True]:
        # Base triangle (an extra path creates a theta graph), or
        # 1-0-2-3 with a long cycle between 2 and 3. The root is 0.
        base = [(0,1),(0,2),(2,3)] if apex else [(0,1),(0,2),(1,2)]
        b = 4 if apex else 3
        path = [b-2,*range(b,b+6),b-1]
        edges = base+[tuple(sorted(e)) for e in zip(path,path[1:])]
        for i in range(b,b+6):
            for kind in ['leaf','triangle']:
                head = edges+[(i,b+6)]
                if kind=='triangle':
                    head += [(i,b+7),(b+6,b+7)]
                n = b+7+(kind=='triangle')
                if not apex:
                    a,m,_ = direct(n,head)
                    assert 5*(a+m-n)<n
                    hits['theta'] += 1
                    continue
                alpha,_,_ = direct(n,head)
                for mask in range(1,64):
                    board = head+[(3,n)]+[(b+j,n) for j in range(6) if (mask>>j)&1]
                    a,m,_ = direct(n+1,board)
                    if a==alpha:
                        assert 5*(a+m-n-1)<=n+1
                        hits['apex_'+kind] += 1
    print(dict(hits))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    check()
