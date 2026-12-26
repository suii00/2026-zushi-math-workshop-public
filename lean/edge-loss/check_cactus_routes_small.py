"""Direct distances for two consecutive cycle blocks leading to an apex."""
from collections import Counter
from itertools import product
from check_cactus_apex_small import direct


def check():
    hits = Counter()
    # Specify the numbers of internal vertices on the two arcs of
    # each cycle. The endpoints of the cycles are 2,3 and 3,4.
    kinds = [(0,1),(0,2),(1,1),(0,3),(1,2),(2,2)]
    for left,right in product(kinds,repeat=2):
        mid = []
        end = 5
        for a,arcs in [(2,left),(3,right)]:
            for size in arcs:
                u = [a,*range(end,end+size),a+1]
                mid += [tuple(sorted(e)) for e in zip(u,u[1:])]
                end += size
        for category,head in [('bridge',[(0,2),(0,1)]),
                              ('cycle',[(0,2),(0,1),(1,2)]),
                              ('leaf',[(0,1),(1,2),(2,end)])]:
            edges = head+mid
            p = end+(category=='leaf')
            alpha,_,forced = direct(p,edges)
            assert category!='leaf' or not forced
            for mask in range(1,1<<(end-5)):
                board = edges+[(4,p)]+[(5+j,p) for j in range(end-5) if (mask>>j)&1]
                a,m,_ = direct(p+1,board)
                if a==alpha:
                    assert 5*(a+m-p-1)<=p+1
                    hits[category] += 1
    print(dict(hits))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    check()
