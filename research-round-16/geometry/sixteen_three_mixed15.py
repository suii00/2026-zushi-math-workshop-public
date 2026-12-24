"""Cover the mixed rich/slim cases with three selected three-new lines."""
from collections import Counter
from itertools import combinations

from audit_low_usefulness import LINES, OLD, RICH, bits, min_balance, population, side
from sixteen_general_bound15 import deletion_rows, hard_with_origin
from sixteen_one_triple15 import role_options
from sixteen_one_triple_placements15 import occupancy_vectors
from sixteen_rich_triples15 import rich_role_records
from sixteen_two_slim15 import combined_options, realizations, required_layouts


def missing_targets(records,hard,origin,triples,cap,identities):
    old_needed = population(hard)
    new_needed = 7 if origin else 8
    d = {(0,0,False,0):0}
    for _,entries in records:
        options = {(r,t,o,m if identities else population(m),n) for r,t,o,m,n in entries}
        nxt = {}
        for (i,t,o,m),new in d.items():
            for r,count,center,old,n in options:
                if i+r>cap or t+count>triples:
                    continue
                covered = m | old if identities else min(old_needed,m+old)
                state = i+r,t+count,o or center,covered
                nxt[state] = max(nxt.get(state,-1),new+n)
        d = nxt
    return {(i,hard & ~covered if identities else old_needed-covered,max(0,new_needed-n))
            for (i,t,o,covered),n in d.items() if t==triples and o==origin}


def combined_short_options(slim,count):
    if count==1:
        return {value for _,values in slim for value in values}
    return {value for (_,a),(_,b) in combinations(slim,2) for value in combined_options(a,b)}


def main():
    layouts = required_layouts()
    coarse,exact,minima = (Counter() for _ in range(3))
    supports = 0
    for dead in combinations(range(21),5):
        hard,rows = deletion_rows(dead)
        full_five = sum(len(order)==5 for order,_ in rows.values())
        if population(hard)+8>15+2*full_five+4:
            continue
        for origin in (False,True):
            if origin:
                hard = hard_with_origin(rows,((1 << len(OLD))-1)^bits(dead))
            size = population(hard)
            roles = tuple(rich_role_records(rows,hard,origin))
            if origin and not any(anchor for _,options in roles for _,_,anchor,_,_ in options):
                continue
            # On slim lines we relax the off-line contribution of O even
            # when the origin is present.
            _,slim = role_options(rows,hard)
            for short_count in (1,2):
                rich_count = 3-short_count
                cap = (14 if short_count==1 else 12)+origin
                if size+8>cap+2*full_five+rich_count+2*short_count:
                    continue
                missing = missing_targets(roles,hard,origin,rich_count,cap,False)
                if not any(a+b<=2*short_count for _,a,b in missing):
                    continue
                short = combined_short_options(slim,short_count)
                if not any(population(m)>=a and n>=b for _,a,b in missing for m,n in short):
                    continue
                coarse[short_count,origin,size] += 1
                missing = missing_targets(roles,hard,origin,rich_count,cap,True)
                totals = {i for i,a,b in missing if any((a & ~m)==0 and n>=b for m,n in short)}
                if not totals:
                    continue
                exact[short_count,origin,size,tuple(sorted(totals))] += 1
                assert short_count==2 and origin and totals=={13}
                allowed = {(m,n) for m,n in short if any((a & ~m)==0 and n>=b
                                                        for _,a,b in missing)}
                options = dict(slim)
                external = []
                for pair in layouts:
                    i,j = pair
                    if i in options and j in options:
                        valid = allowed & combined_options(options[i],options[j])
                        if valid:
                            external.append((pair,valid))
                if not external:
                    continue
                rich,_ = role_options(rows,hard,origin_present=True)
                old = tuple(p for j,p in enumerate(OLD) if j not in dead)
                for support in occupancy_vectors(rich,hard,external,cap,origin):
                    supports += 1
                    pair = tuple(i for i,r in support if r==3 and i not in RICH)
                    for label,fixed in realizations(support,layouts[pair],origin=True):
                        assert len(fixed)==len(set(fixed))==8
                        assert all(sum(not side(LINES[i],p) for p in fixed)==r for i,r in support)
                        imbalance = min_balance(old+fixed)
                        minima[label,imbalance] += 1
                        assert imbalance<=2,(dead,support,fixed)
    print("coarse counts",sorted(coarse.items()))
    print("exact pivot identity counts",sorted(exact.items()))
    print("support vectors",supports)
    print("minimum imbalance counts",sorted(minima.items()))


if __name__=="__main__":
    main()
