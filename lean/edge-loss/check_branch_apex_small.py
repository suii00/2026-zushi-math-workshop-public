"""Independent distance check for BranchApex.md, using Python 3.12."""

from collections import Counter
from itertools import combinations_with_replacement
from check_cactus_apex_small import boards, direct
from check_unicyclic_small import attach_tree, rooted_trees, solve_component


def lists(k, extra):
    if not k:
        if not extra:
            yield ()
        return
    for a in range(extra+1):
        for t in rooted_trees(1+a):
            for rest in lists(k-1,extra-a):
                yield (t,)+rest


def exceptional(size):
    # 0 is reserved for p. Paths go from 1 to 2.
    for lengths in combinations_with_replacement(range(1,size),3):
        if lengths[1] == 1:
            continue
        k = sum(lengths)-1
        if k >= size:
            continue
        edges = []
        start = 3
        for d in lengths:
            run = [1,*range(start,start+d-1),2]
            edges.extend(zip(run,run[1:]))
            start += d-1
        assert start == k+1
        for parts in lists(k,size-k):
            graph = list(edges)
            nxt = start
            for i,t in enumerate(parts,1):
                nxt = attach_tree(t,i,nxt,graph)
            assert nxt == size+1
            for mask in range(1,1<<(size-k)):
                marks = [(0,i) for i in range(start,nxt) if mask>>(i-start)&1]
                yield tuple(sorted(tuple(sorted(e)) for e in graph+marks)),len(marks)


def main():
    total = Counter()
    for n in range(6,11):
        cases = Counter()
        for size in range(5,n):
            tails = list(boards(n-1-size,offset=size))
            for front,num in exceptional(size):
                for tail in tails:
                    edges = front+tail
                    a,m,forced = direct(n,edges)
                    if n <= 8:
                        assert (a,m) == solve_component(n,edges)[:2]
                    d = m+a-n
                    assert 5*d <= n
                    cases['inputs'] += 1
                    cases['forced'] += int(forced)
                    cases['many'] += int(num >= 2)
                    cases['other'] += int(sum(u==0 for u,v in tail) >= 2)
                    cases['tight'] += int(5*d == n)
        print(n,dict(cases),flush=True)
        total.update(cases)
    print('total',dict(total))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    main()
