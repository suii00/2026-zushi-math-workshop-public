"""TwinSeries.md. Form all small six-hole examples, check the bivariate series."""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
from check_eight_rank import canonical_board, forward

TYPES = (1,2,4,8,16,32,18,12,48)
BASE = {(0,1),(0,6),(6,7),(1,7),(0,2),(2,8),(3,8),(3,9),
        (1,9),(1,10),(4,10),(4,11),(5,11)}


def coefficient(n, r):
    # Coefficient of z^(n-15) w^(r-2) after removing z^15 w^2.
    def term(i, j):
        h = r-2-j
        l = n-15-i-h
        return comb(h+2,2)*comb(l+5,5) if min(h,l) >= 0 else 0
    return (term(0,0) + 2*term(0,1) - 2*term(1,1)
            + term(0,2) - 2*term(1,2) + term(2,2))


def check(n):
    seen = set()
    counts = Counter()
    for row in combinations_with_replacement(TYPES,n-12):
        if not all(any(t >> i & 1 for t in row) for i in (0,2,5)):
            continue
        edges = BASE | {(v,j) for j,t in enumerate(row,12)
                        for v in range(6) if t >> v & 1}
        # canonical_board marks 8-9. Relabel the actual marked endpoints.
        p = [*range(n)]
        p[6:10] = [8,9,6,7]
        name = canonical_board(n,{tuple(sorted([p[a],p[b]])) for a,b in edges})
        assert name not in seen
        seen.add(name)
        if n <= 17:
            assert forward(n,edges) == n-8
            assert forward(n,edges-{(6,7)}) == n-6
        counts[len(edges)-n+1] += 1
    assert set(counts) == set(range(2,n-10))
    assert all(counts[r] == coefficient(n,r) for r in counts)
    assert len(seen) == 4*comb(n-7,8)-4*comb(n-8,8)+comb(n-9,8)
    print(n,len(seen),*(counts[r] for r in sorted(counts)),flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for n in range(15,21):
        check(n)
