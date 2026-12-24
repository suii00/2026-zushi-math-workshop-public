"""Bound unblocked equal-endpoint pairs by two moments of their interior counts."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from math import ceil
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'research-round-8/games'))
from return_pairs import sequence, intervals, ranks, data

a = sequence(1400000)
r = ranks(a)
old = quadratic = cubic = 0
missing = []
unresolved = []
for d, begin, j in intervals(a,1000000):
    if not d:
        continue
    by_letter = defaultdict(Counter)
    for t,x,k in data(a,r,d,j):
        by_letter[x][k] += 1
    old_bound = bound = combined = 0
    for counts in by_letter.values():
        m = max(counts)
        pairs = sum(counts.values())
        first = sum(k*v for k,v in counts.items())
        second = sum(k*(k-1)*v for k,v in counts.items())
        third = sum(k*(k-1)*(k-2)*v for k,v in counts.items())
        old_bound += max(0,pairs-first)
        lower = pairs-first + (Fraction(second,m) if m else 0)
        bound += max(0,ceil(lower))
        # (1-k)(r-k)(r+1-k)/(r*(r+1)) <= 1[k=0] on integers.
        # The sign of the difference between successive r is sign(third-(r-1)*second).
        r_best = 1 + (ceil(Fraction(third,second)) if second else 0)
        lower3 = pairs-first + Fraction((2*r_best-1)*second-third, r_best*(r_best+1))
        combined += max(0,ceil(lower),ceil(lower3))
    actual = sum(counts[0] for counts in by_letter.values())
    assert old_bound <= bound <= combined <= actual == 1
    old += old_bound
    quadratic += bound
    cubic += combined
    if not old_bound:
        print('missed by first moment', d, 'two-moment lower', bound, 'with third', combined)
    if not combined:
        missing.append(d)
        # At the first occurrence only the value preceding d supplies a zero.
        # Can a positive-only multiset give this letter's same measured data?
        counts = by_letter[a[j-1]]
        m = max(counts)
        if d in (41,53):
            n = sum(counts.values())
            moments = [sum(k**q*v for k,v in counts.items()) for q in range(1,4)]
            possible = []
            for positive in combinations_with_replacement(range(1,m+1),n-1):
                alternative = positive + (m,)
                if [sum(k**q for k in alternative) for q in range(1,4)] == moments:
                    possible.append(alternative)
            assert not possible
            print('integer certificate',d,'letter',a[j-1],'count',n,'maximum',m,
                  'moments',moments,'positive-only alternatives',len(possible))
        else:
            substitutions = {161: ((0,5,5,10),(1,2,8,9)), 1673: ((0,7,9,16),(1,4,12,15))}
            before, after = substitutions[d]
            assert not (Counter(before)-counts)
            altered = counts - Counter(before) + Counter(after)
            assert min(altered)>0 and max(altered)==m
            assert all(sum(k**q*v for k,v in counts.items()) ==
                       sum(k**q*v for k,v in altered.items()) for q in range(4))
            print('indistinguishable histograms',d,'letter',a[j-1],'replace',before,'by',after)
            unresolved.append(d)
print('positive old',old,'two-moment',quadratic,'with third',cubic,'uncertified',missing)
print('integer certificate or bound',old + (cubic-old) + len(missing)-len(unresolved),
      'same three moments may lack a zero',unresolved)
