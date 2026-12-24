"""Exhaust all six-thin layouts at or above a specified rich incidence."""
from collections import Counter
from itertools import combinations
import argparse
from six_axes import indexed, trial, THIN_AXES
from audit_low_usefulness import ON


def check(minimum):
    by_deletion = {}
    for mask in indexed(minimum)[0]:
        rays = tuple(axis for i,axis in enumerate(THIN_AXES) if mask & (1<<i))
        anchored = {old for ray in rays for old in ON[ray]}
        for dead in combinations(sorted(set(range(21))-anchored),6):
            by_deletion.setdefault(dead,[]).append(rays)
    counts = Counter()
    for dead in trial.deletions():
        if dead not in by_deletion:
            continue
        counts['deletions with old endpoints retained'] += 1
        for origin, hard, _, rich, thin, allowed in trial.arithmetic(dead,6,6):
            assert not origin
            rich_values = tuple(i for i in allowed if i >= minimum)
            if not rich_values:
                continue
            options = dict(thin)
            for rays in by_deletion[dead]:
                if any(ray not in options for ray in rays):
                    continue
                counts['six-tuples with individual thin roles'] += 1
                chosen = tuple((ray,options[ray]) for ray in rays)
                for support in trial.supports(rich,chosen,hard,False,rich_values,6,6):
                    counts['supports'] += 1
                    old = tuple(p for j,p in enumerate(trial.OLD) if j not in dead)
                    ray = trial.LINES[rays[0]]
                    for fixed,moving in trial.placements(support,False):
                        counts['layouts',len(moving)] += 1
                        if not trial.first_old_lines(dead,fixed,len(moving)):
                            continue
                        counts['old survivors',len(moving)] += 1
                        assert len(moving)<=2 and trial.excludes(old,fixed,moving,ray,incidental=True)
    print('minimum rich incidence',minimum,'full 18102 deletion representatives; counts:',sorted(counts.items(),key=str),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('minimum',type=int,choices=(6,7,8,9))
    check(parser.parse_args().minimum)
