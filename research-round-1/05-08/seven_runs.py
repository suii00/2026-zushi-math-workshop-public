"""Check seven positive runs, lengths 1..4, up to exchange of a and b.

Report how often the three five-run constructions in the workshop note plus
the constant squares already certify the desired count. There is no quotient by reversal.
"""
from collections import Counter
from itertools import product
from math import prod
import json


def all_squares(word):
    found = set()
    for start in range(len(word)):
        for k in range(1, 1 + (len(word)-start)//2):
            u, v = word[start:start+k],word[start+k:start+2*k]
            if sorted(u) == sorted(v):
                found.add(u+v)
    return found


def lemma_family(runs, a, b):
    p, q, r, s, t = runs
    if q > s:
        return {word[::-1] for word in lemma_family(runs[::-1], a, b)}
    return {a*k + b*q + a*r + b*q for k in range(r % 2, min(p, r)+1, 2)}


def main():
    slack_hist, certificate_hist = Counter(),Counter()
    obstruction = None
    checked = 0
    overlaps = [0,0,0]
    max_overlap = [0,0,0]
    for runs in product(range(1,5), repeat=7):
        word = ''.join('ab'[i%2]*r for i,r in enumerate(runs))
        actual = all_squares(word)
        fam = [lemma_family(runs[i:i+5], 'ab'[i%2], 'ba'[i%2]) for i in range(3)]
        pure = {c*(2*k) for i,c in enumerate('ab') for k in range(1, max(runs[i::2])//2+1)}
        cert = pure.union(*fam)
        if not cert <= actual:
            raise AssertionError((runs, cert-actual))
        bound = len(word)//4
        slack_hist[len(actual)-bound] += 1
        certificate_hist[len(cert)-bound] += 1
        if len(cert)<bound and (obstruction is None or (len(word),word)<(len(obstruction['word']),obstruction['word'])):
            obstruction = dict(runs=runs,word=word,bound=bound,pure=sorted(pure),families=[sorted(g) for g in fam],
                               extra=sorted(actual-cert),actual=len(actual))
        for i,(a,b) in enumerate(((0,1),(0,2),(1,2))):
            n=len(fam[a] & fam[b]); overlaps[i] += bool(n); max_overlap[i]=max(max_overlap[i],n)
        checked+=1
    assert checked == prod([4]*7)
    outside = (6,3,1,1,7,3,7)
    word = ''.join('ab'[i%2]*n for i,n in enumerate(outside))
    outside_families = [lemma_family(outside[i:i+5], 'ab'[i%2], 'ba'[i%2]) for i in range(3)]
    limited = len(set.union(*outside_families)) + sum(max(outside[i::2])//2 for i in (0,1))
    example = dict(runs=outside, word=word, distinct=len(all_squares(word)),
                   three_windows_plus_constant=limited, bound=len(word)//4)
    print(json.dumps(dict(outside_grid=example, checked=checked, fewer_than_bound=sum(n for k,n in slack_hist.items() if k<0),
                          minimum_slack=min(slack_hist), exact_equality=slack_hist[0],
                          formula_below_bound=sum(n for k,n in certificate_hist.items() if k<0),
                          most_negative_formula_slack=min(certificate_hist),
                          pair_overlap_frequency=overlaps,maximum_pair_overlap=max_overlap,
                          shortest_formula_failure=obstruction), indent=2))


if __name__ == '__main__':
    main()
