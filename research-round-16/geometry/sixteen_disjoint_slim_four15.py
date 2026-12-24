"""Two disjoint selected four-new lines through original old point pairs."""
from collections import Counter
from itertools import combinations

from audit_low_usefulness import BASE, OLD_SIGNS, ON, bits, population
from sixteen_general_bound15 import deletion_rows, pivot_masks
from sixteen_one_triple15 import rich_states, role_options
from sixteen_slim_minimum15 import deletion_orbits
from sixteen_two_slim15 import SLIM, combined_options


def short_four_options(dead,hard):
    choices = {}
    for i in SLIM:
        kept = tuple(j for j in ON[i] if j not in dead)
        if kept:
            score = BASE[i]-sum(OLD_SIGNS[j][i] for j in dead)
            local = bits(j for j,p in enumerate(kept) if hard & (1 << p))
            options = {(bits(p for j,p in enumerate(kept) if m & (1 << j)),n)
                       for m,n in pivot_masks(len(kept),local,score,4) if m or n}
            if options:
                choices[i] = options
    return choices


def possible_totals(rich,short,hard):
    options = set()
    for a,b in combinations(short.values(),2):
        options.update(combined_options(a,b))
    size = population(hard)
    loose = rich_states(rich,10,False,False)
    if not any(m+population(a)>=size and n+b>=8
               for (_,_,m),n in loose.items() for a,b in options):
        return set()
    exact = rich_states(rich,10,False,True)
    return {i for (i,_,m),n in exact.items()
            if any((m | a)==hard and n+b>=8 for a,b in options)}


def main():
    tested,passed = Counter(),Counter()
    for dead in deletion_orbits():
        hard,rows = deletion_rows(dead)
        size = population(hard)
        full_five = sum(len(order)==5 for order,_ in rows.values())
        if size+8>10+2*full_five+4:
            continue
        tested[size] += 3
        rich,_ = role_options(rows,hard)
        if totals := possible_totals(rich,short_four_options(dead,hard),hard):
            passed[size,tuple(sorted(totals))] += 3
    print("tested deletions",sorted(tested.items()))
    print("deletions meeting joint old and new target counts",sorted(passed.items()))
    assert not passed


if __name__=="__main__":
    main()
