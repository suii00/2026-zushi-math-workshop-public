"""Rich incidence bounds from the exact shared points of chosen short supports."""
from collections import Counter
from functools import lru_cache
from itertools import combinations

from audit_low_usefulness import OLD_SET, cross, side
from sixteen_disjoint_short_four15 import DATA, EQUATIONS
from sixteen_general_bound15 import ORIGIN
from sixteen_two_slim15 import rich_through


def fresh_meet(a,b):
    p = cross(a,b)
    return p if p and p[2] and p not in OLD_SET else None


@lru_cache(maxsize=65536)
def short_layouts(support,origin,threshold,extra=None):
    def equation(i):
        return extra[1] if extra and i==extra[0] else EQUATIONS[i]

    def data(i):
        return extra[2] if extra and i==extra[0] else DATA[i]

    axes = tuple(equation(i) for i,_ in support)
    hits = {fresh_meet(a,b) for a,b in combinations(axes,2)}-{None}
    source = {p:tuple(i for i,_ in support if not side(equation(i),p)) for p in hits}
    double = {p for i,_ in support for p in data(i)[1]}
    origin_on_short = bool(origin and any(not side(l,ORIGIN) for l in axes))
    counts = dict(support)
    result = []
    for n in range(len(hits)+1):
        for shared in combinations(sorted(hits),n):
            used = Counter(i for p in shared for i in source[p])
            if any(n>counts[i] for i,n in used.items()):
                continue
            union = len(shared)+sum(r-used[i] for i,r in support)
            if union>8 or (origin and not origin_on_short and union==8):
                continue
            forbidden = frozenset(hits)-set(shared)
            doubles = tuple(sorted(p for p in double-forbidden if p in shared or
                                   all(r>used[i] for i,r in support if not side(equation(i),p))))
            base = frozenset(shared) | frozenset((ORIGIN,) if origin else ())
            cap = 16+origin-union+len(doubles)+origin_on_short
            cap -= sum(not rich_through(p) for p in shared)
            if cap>=threshold:
                result.append((base,doubles,forbidden,cap))
    return tuple(result)
