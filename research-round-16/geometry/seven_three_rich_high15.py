"""A rich four-new line and two rich three-new lines supporting the hard pivots."""
import argparse
from collections import Counter
from itertools import combinations

from audit_low_usefulness import BASE, LINES, OLD, OLD_SIGNS, ON, RICH, bits, cross, meet, population
from seven_general15 import (DELETIONS, might_survive, pivot_profile, placements,
                              possible, possible_pivots)
from seven_single_four_high import balanced_line, passes


def unsupported_axis(third_short):
    old_lines = frozenset(LINES)
    pair_count = 2 if third_short else 3
    covers = Counter()
    survivors = Counter()
    for dead in DELETIONS:
        hard, pair, active = pivot_profile(dead)
        if population(hard) != 11:
            continue
        old = tuple(p for i,p in enumerate(OLD) if i not in dead)
        rich, short = {}, {}
        for i, score in active:
            if not third_short and i not in RICH:
                continue
            order = [j for j in ON[i] if j not in dead]
            candidate = hard & bits(order[k] for k in possible(len(order),score,3))
            if population(candidate) == 2:
                (rich if i in RICH else short)[i] = candidate
        for chosen in combinations((i for i,mask in pair.items() if population(mask)==2),pair_count):
            remaining = hard
            for j in chosen:
                remaining &= ~pair[j]
            if population(remaining) != 11-2*pair_count:
                continue
            for i,j in combinations((k for k in rich if k not in chosen and not rich[k] & ~remaining),2):
                if rich[i] & rich[j]:
                    continue
                missing = remaining & ~(rich[i]|rich[j])
                extra = tuple((k,) for k,mask in short.items() if not mask & ~missing) if third_short else ((),)
                for extension in extra:
                    left = missing if not extension else missing & ~short[extension[0]]
                    if population(left) != 1:
                        continue
                    pivot = OLD[left.bit_length()-1]
                    triple = (i,j)+extension
                    supports = chosen+triple
                    crossings = {p for l,m in combinations(supports,2)
                                 if (p:=meet(LINES[l],LINES[m])) is not None}
                    for axis in {cross(pivot,p) for p in crossings} - old_lines:
                        high_lines = tuple(LINES[k] for k in triple)+(axis,)
                        mandatory = tuple(meet(l,m) for l,m in combinations(high_lines,2))
                        if None in mandatory or len(set(mandatory)) != len(mandatory):
                            continue
                        covers["axes"] += 1
                        need = (2,)*pair_count+(3,)*len(triple)+(4,)
                        for fixed,free in placements(supports,need,tuple(sorted(mandatory)),axis):
                            covers["templates",len(free)] += 1
                            if None in free:
                                keep = not balanced_line(old+fixed,len(free))
                            else:
                                moving = tuple((axis,False) if label == -1 else (LINES[label],True)
                                               for label in free)
                                assert len(moving) <= 3
                                keep = passes(old,pivot,axis,fixed,moving)
                            if keep:
                                survivors[len(free)] += 1
                                print("unresolved",dead,supports,axis,fixed,free,flush=True)
    print("unsupported axis with third short useful triple",third_short)
    print("covers",sorted(covers.items(),key=str))
    print("unresolved",sorted(survivors.items()))
    assert not survivors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--short-axis", action="store_true",
                        help="the four-new axis is not rich")
    parser.add_argument("--third-short", action="store_true",
                        help="a third useful triple line is not rich")
    parser.add_argument("--unsupported", action="store_true",
                        help="the four-new axis has only one published point")
    args = parser.parse_args()
    if args.unsupported:
        unsupported_axis(args.third_short)
        return
    short_axis, third_short = args.short_axis, args.third_short
    pair_count = 2+int(short_axis)-int(third_short)
    shapes, checked, unresolved = Counter(), Counter(), Counter()
    covers = 0
    for dead in DELETIONS:
        hard, pair, active = pivot_profile(dead)
        if population(hard) != 11:
            continue
        scores = tuple(d-sum(OLD_SIGNS[j][i] for j in dead) for i,d in enumerate(BASE))
        old = tuple(p for i,p in enumerate(OLD) if i not in dead)
        axes, triples, other = {}, {}, {}
        for i in range(len(LINES)):
            kept = [j for j in ON[i] if j not in dead]
            if not kept:
                continue
            roles = []
            if (i not in RICH) == short_axis:
                roles.append((axes,4))
            if i in RICH and len(kept) >= 2:
                roles.append((triples,3))
            if third_short and i not in RICH and len(kept) >= 2:
                roles.append((other,3))
            for output,r in roles:
                mask = hard & bits(kept[k] for k in possible(len(kept),scores[i],r))
                if mask:
                    output[i] = mask
        for chosen in combinations(pair,pair_count):
            remaining = hard
            for i in chosen:
                remaining &= ~pair[i]
            if population(remaining) > (8 if short_axis else 9) - (0 if third_short else 2):
                continue
            for axis,pool in axes.items():
                if axis in chosen:
                    continue
                todo = remaining & ~pool
                if population(todo) > (6 if third_short else 4):
                    continue
                for j,k in combinations((i for i in triples if i != axis and i not in chosen),2):
                    need = todo & ~(triples[j] | triples[k])
                    if (not third_short and need) or population(need) > 2:
                        continue
                    candidates = tuple((t,) for t,mask in other.items() if t!=axis and not need & ~mask)
                    extras = candidates if third_short else ((),)
                    for ext in extras:
                        high = (axis,j,k)+ext
                        points = tuple(meet(LINES[a],LINES[b]) for a,b in combinations(high,2))
                        if None in points or len(set(points)) != len(points):
                            continue
                        covers += 1
                        supports = chosen+high
                        masks = tuple(pair[i] for i in chosen)+(pool,triples[j],triples[k])
                        masks += tuple(other[i] for i in ext)
                        for fixed,moving in placements(supports,(2,)*pair_count+(4,3,3)+(3,)*len(ext),
                                                      tuple(sorted(points))):
                            assert len(moving) <= 1 and None not in moving
                            shapes[len(moving)] += 1
                            actual = 0
                            for i, mask in zip(supports,masks):
                                actual |= possible_pivots(old,fixed,moving,i,mask,scores[i])
                            if hard & ~actual:
                                continue
                            checked[len(moving)] += 1
                            if might_survive(old,fixed,moving,active,False):
                                unresolved[len(moving)] += 1
                                print("unresolved",dead,supports,fixed,moving,flush=True)
    print("short axis / third short useful triple",short_axis,third_short)
    print("covers",covers)
    print("templates by free points",sorted(shapes.items()))
    print("passing location-aware pivot checks",sorted(checked.items()))
    print("unresolved",sorted(unresolved.items()))
    assert not unresolved


if __name__ == "__main__":
    main()
