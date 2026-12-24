"""Global high-incidence check on six thin supports, before any deletions."""
from collections import Counter
from itertools import combinations
from six_axes import indexed, trial, THIN_AXES
from fifteen_thin_incidence15 import rich_mask_at


def high_cases(minimum):
    masks = indexed(minimum)[0]
    counts = Counter()
    survivors = []
    for mask in masks:
        rays = tuple(axis for j,axis in enumerate(THIN_AXES) if mask & (1<<j))
        sites = []
        for p,a in trial.thin_intersections(rays):
            r = rich_mask_at(p).bit_count()
            if a+r>2:
                on = tuple(j for j, ray in enumerate(rays) if not trial.side(trial.LINES[ray],p))
                assert len(on) == a
                sites.append((p,on,a+r-2))
        counts['axis sets'] += 1
        for size in range(min(len(sites),9)+1):
            for used in combinations(sites,size):
                bonus = sum(site[2] for site in used)
                if bonus < minimum:
                    continue
                counts['qualified positive subsets'] += 1
                slots = [3]*6
                for _,on,_ in used:
                    for j in on:
                        slots[j] -= 1
                if min(slots) < 0 or max(slots) > 9-size:
                    continue
                if sum(slots) > 2*(9-size):
                    # Any additional triple-thin point is a previously unselected positive site.
                    continue
                counts['after thin capacities'] += 1
                survivors.append((rays,tuple(p for p,_,_ in used),slots,bonus-minimum))
    print('rich incidence >=', minimum, sorted(counts.items()), flush=True)
    return survivors


if __name__ == '__main__':
    for threshold in (9,8,7):
        cases = high_cases(threshold)
        print('residual sizes',sorted(Counter((9-len(fixed),slack) for _,fixed,_,slack in cases).items()),flush=True)
