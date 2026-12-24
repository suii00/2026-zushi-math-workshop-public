"""Additional exclusions for up to three selected slim triples and many rich triples."""
from collections import Counter
from itertools import combinations, product

from audit_low_usefulness import OLD, bits, population
from rotating_extension import rotate
from sixteen_general_bound15 import deletion_rows, hard_with_origin
from sixteen_one_triple15 import role_options
from sixteen_rich_triples15 import rich_roles


def reachable_counts(roles,old_needed,cap):
    counts = {(0,0,False,0):0}
    for role in roles:
        nxt = {}
        for (i,t,o,m),new in counts.items():
            for r,s,p,q,n in role:
                if i+r<=cap:
                    key = i+r,t+s,o or p,min(old_needed,m+q)
                    nxt[key] = max(nxt.get(key,-1),new+n)
        counts = nxt
    return counts


def deletion_orbits():
    turn = tuple(OLD.index(rotate(p)) for p in OLD)
    assert all(i!=turn[i] and turn[turn[turn[i]]]==i for i in range(len(OLD)))
    for dead in combinations(range(21),5):
        second = tuple(sorted(turn[i] for i in dead))
        third = tuple(sorted(turn[i] for i in second))
        if dead==min(dead,second,third):
            yield dead


def main():
    tested,passed = Counter(),Counter()
    for dead in deletion_orbits():
        hard,rows = deletion_rows(dead)
        full_five = sum(len(order)==5 for order,_ in rows.values())
        if population(hard)+8>15+2*full_five+7:
            continue
        for origin in (False,True):
            if origin:
                hard = hard_with_origin(rows,((1 << len(OLD))-1)^bits(dead))
            old_needed = population(hard)
            new_needed = 8-origin
            rich = tuple(rich_roles(rows,hard,origin))
            if origin and not any(o for role in rich for _,_,o,_,_ in role):
                continue
            _,slim = role_options(rows,hard)
            if not slim:
                continue
            short = {(population(m),n) for _,choices in slim for m,n in choices}
            counts = reachable_counts(rich,old_needed,14+origin)
            for chosen in (1,2,3):
                cap = 16-2*chosen+origin
                tested[origin,chosen] += 3
                # Reusing a slim line and double-counting target assignments
                # only add options to this necessary condition.
                capacity = {(sum(a for a,_ in selected),sum(b for _,b in selected))
                            for selected in product(short,repeat=chosen)}
                possible = {t for (i,t,o,m),new in counts.items()
                            if i<=cap and t+chosen>=4 and o==origin and any(
                                m+a>=old_needed and new+b>=new_needed for a,b in capacity)}
                for t in possible:
                    passed[origin,chosen,t,old_needed] += 3
    print("tested by origin and selected slim triple count",sorted(tested.items()))
    print("passing loose rotation target counts",sorted(passed.items()))
    assert set(passed)<={(True,3,1,10)}


if __name__=="__main__":
    main()
