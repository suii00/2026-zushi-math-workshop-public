"""Transpose the search: index deletion representatives compatible with each ray."""
import argparse
import sys
from pathlib import Path
from collections import Counter, defaultdict

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'research-round-18/geometry'))
from six_axes import indexed, trial, THIN_AXES
from audit_low_usefulness import BASE, ON, OLD_SIGNS, bits


def check(minimum):
    deletions = list(trial.deletions())
    dead_masks = [bits(dead) for dead in deletions]
    eligible = {}
    for ray in THIN_AXES:
        endpoints = bits(ON[ray])
        plus = bits(i for i, signs in enumerate(OLD_SIGNS) if signs[ray] == 1)
        minus = bits(i for i, signs in enumerate(OLD_SIGNS) if signs[ray] == -1)
        row = bytearray((len(deletions)+7)//8)
        for j, dead in enumerate(dead_masks):
            if endpoints & dead:
                continue
            score = BASE[ray]-(dead & plus).bit_count()+(dead & minus).bit_count()
            if abs(score) <= 9:
                row[j//8] |= 1 << (j%8)
        eligible[ray] = int.from_bytes(row, 'little')
    by_deletion = defaultdict(list)
    for mask in indexed(minimum)[0]:
        rays = tuple(axis for i,axis in enumerate(THIN_AXES) if mask & (1<<i))
        viable = eligible[rays[0]]
        for ray in rays[1:]:
            viable &= eligible[ray]
        while viable:
            bit = viable & -viable
            by_deletion[bit.bit_length()-1].append(rays)
            viable ^= bit
    counts = Counter()
    print('after requiring both old vertices and imbalance at most 9:', len(by_deletion),
          'deletion representatives and', sum(map(len,by_deletion.values())), 'six-tuples',flush=True)
    for j, choices in sorted(by_deletion.items()):
        dead = deletions[j]
        for origin, hard, _, rich, thin, allowed in trial.arithmetic(dead,6,6):
            assert not origin
            rich_values = tuple(i for i in allowed if i >= minimum)
            if not rich_values:
                continue
            options = dict(thin)
            for rays in choices:
                if any(ray not in options for ray in rays):
                    continue
                counts['eligible six-tuples'] += 1
                chosen = tuple((ray,options[ray]) for ray in rays)
                for support in trial.supports(rich,chosen,hard,False,rich_values,6,6):
                    counts['supports'] += 1
                    old = tuple(p for j,p in enumerate(trial.OLD) if j not in dead)
                    for fixed,moving in trial.placements(support,False):
                        counts['layouts',len(moving)] += 1
                        if not trial.first_old_lines(dead,fixed,len(moving)):
                            continue
                        counts['old survivors',len(moving)] += 1
                        assert len(moving)<=2 and trial.excludes(old,fixed,moving,trial.LINES[rays[0]],incidental=True)
    print('completed all',len(deletions),'representatives; minimum',minimum,sorted(counts.items(),key=str))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('minimum',type=int,choices=(5,6,7,8,9))
    check(parser.parse_args().minimum)
