"""Independent affine data and incidence audit for the maximum-four case."""
from collections import Counter,defaultdict
from itertools import combinations

from audit_low_usefulness import OLD
from audit_sharpness15 import affine,equation,evaluate
from audit_sixteen_general15 import intersection


def independent_geometry():
    old = tuple(sorted(map(affine,OLD)))
    old_set = frozenset(old)
    zero = (0,0)
    all_lines = tuple(sorted({equation(a,b) for a,b in combinations(old,2)}))
    line_old = {line:tuple(i for i,p in enumerate(old) if not evaluate(line,p)) for line in all_lines}
    rich = frozenset(l for l,n in line_old.items() if len(n)>=3)
    thin = frozenset(all_lines)-rich
    print('original line sizes',sorted(Counter(map(len,line_old.values())).items()))
    assert Counter(map(len,line_old.values()))=={2:135,3:15,5:3}

    rich_crossings = {intersection(a,b) for a,b in combinations(sorted(rich),2)}-old_set-{None}
    rich_degrees = Counter(sum(not evaluate(l,p) for l in rich) for p in rich_crossings)
    print('exterior rich crossings by degree',sorted(rich_degrees.items()))
    assert rich_degrees=={2:75,3:1}
    central = {line for line in all_lines if not evaluate(line,zero)}
    assert len(central)==3 and zero in rich_crossings
    for line in central:
        old_on = tuple(old[i] for i in line_old[line])
        assert len(old_on)==3 and old_on[0]<zero<old_on[-1]

    exceptional = set()
    for line in thin:
        ext = {p for p in rich_crossings if not evaluate(line,p)}
        assert len(ext)<=1
        if ext:
            exceptional.add(line)
    assert len(exceptional)==9
    for a in exceptional:
        for b in thin-{a}:
            p = intersection(a,b)
            if p is not None and p not in old_set:
                assert all(evaluate(l,p) for l in rich)
                if b in exceptional:
                    assert all(evaluate(l,p) for l in thin-{a,b})

    candidates = {equation(p,q) for p in old for q in rich_crossings}
    pencils = {line for line in candidates if sum(not evaluate(line,p) for p in old)==1}
    pencil_types = Counter((len(tuple(p for p in rich_crossings if p!=zero and not evaluate(line,p))),
                           not evaluate(line,zero)) for line in pencils)
    print('one-original-old axes by other rich crossings and the origin',sorted(pencil_types.items()))
    assert pencil_types=={(1,False):1002,(2,False):30,(0,True):9,(1,True):3}
    profiles = tuple((line_old[l],tuple((evaluate(l,p)>0)-(evaluate(l,p)<0) for p in old)) for l in rich)
    return old,profiles


def hard_old_census(old,profiles):
    result = Counter()
    all_old = set(range(len(old)))
    for deleted in combinations(range(len(old)),5):
        retained = all_old-set(deleted)
        hard = set(retained)
        for on,signs in profiles:
            fixed = tuple(i for i in on if i in retained)
            if len(fixed)<4:
                continue
            d = sum(signs[i] for i in retained)
            for j,i in enumerate(fixed):
                allowed = False
                for appended in range(2):
                    arms = (2*j+1-len(fixed)-appended,2*j+1-len(fixed)+appended)
                    for left in range(9-appended):
                        value = d+2*left-(8-appended)
                        if 3<=abs(value)<max(map(abs,arms)):
                            allowed = True
                            break
                    if allowed:
                        hard.discard(i)
                        break
        result[len(hard)] += 1
    print('hard old pivots over all five-deletions',sorted(result.items()))
    assert result=={10:5634,12:9399,14:4704,16:612}


def four_axis_graphs():
    labels = tuple(range(8))
    axis = frozenset(labels[:4])
    outside = tuple(labels[4:])
    pairs = Counter()
    for also in combinations(labels,4):
        overlap = len(axis & set(also))
        if overlap>1:
            continue
        pairs[overlap] += 1
        others = tuple(line for line in combinations(labels,3)
                       if len(set(line)&axis)<=1 and len(set(line)&set(also))<=1)
        if not overlap:
            assert not others
            continue
        last, = set(labels)-(axis | set(also))
        assert all(last in line for line in others)
        assert all(len(set(also)&set(line))==len(axis&set(line))==1 for line in others)
        assert all(sum(len(set(a)&set(b))<=1 for a,b in combinations(group,2))<6
                   for group in combinations(others,4))
    print('second four-axis patterns by new-point overlap',sorted(pairs.items()))
    assert pairs=={0:1,1:16}

    graphs = Counter()
    for edges in combinations(combinations(outside,2),4):
        degrees = Counter(v for edge in edges for v in edge)
        degree_type = tuple(sorted(degrees.values()))
        pairings = tuple((a,b) for a,b in combinations(edges,2) if not set(a)&set(b))
        assert len(set(e for p in pairings for e in p))==2*len(pairings)
        graphs[degree_type,len(pairings)] += 1
    print('four exterior edges by degree sequence and possible axial coincidences',sorted(graphs.items()))
    assert graphs=={((2,2,2,2),2):3,((1,2,2,3),1):12}


def main():
    old,profiles = independent_geometry()
    hard_old_census(old,profiles)
    four_axis_graphs()


if __name__=='__main__':
    main()
