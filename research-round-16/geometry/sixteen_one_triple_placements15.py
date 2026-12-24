"""Fixed intersection templates for one selected three-new line."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations

from audit_low_usefulness import LINES, OLD, bits, min_balance, population, side
from sixteen_general_bound15 import ORIGIN, deletion_rows, hard_with_origin
from sixteen_general_placements15 import crossing, placements
from sixteen_one_triple15 import rich_incidences, role_options, slim_incidences


def option_frontier(choices):
    best = {0:0}
    for options in choices:
        nxt = {}
        for covered,old_new in best.items():
            for m,n in options:
                union = covered | m
                nxt[union] = max(nxt.get(union,-1),old_new+n)
        best = nxt
    return best


def occupancy_vectors(roles,hard,slim,target,has_origin,need_rich_triple=None,external_size=3):
    if need_rich_triple is None:
        need_rich_triple = has_origin
    needed_triples = int(need_rich_triple)
    required_new = 7 if has_origin else 8
    grouped = []
    for i,entries in roles:
        by_cost = defaultdict(list)
        for cost,t,m,n in entries:
            if t and not needed_triples:
                continue
            occupied = cost if t or m or n else 0
            by_cost[cost,t,occupied].append((m,n))
        choices = []
        for (cost,t,r),opts in by_cost.items():
            union = 0
            for m,_ in opts:
                union |= m
            choices.append((cost,t,r,union,max(n for _,n in opts),tuple(opts)))
        grouped.append((i,choices))
    max_cost = [0]*(len(grouped)+1)
    max_new = [0]*(len(grouped)+1)
    max_total = [0]*(len(grouped)+1)
    old_union = [0]*(len(grouped)+1)
    triple = [0]*(len(grouped)+1)
    for j in reversed(range(len(grouped))):
        choices = grouped[j][1]
        max_cost[j] = max_cost[j+1]+max(c for c,_,_,_,_,_ in choices)
        max_new[j] = max_new[j+1]+max(n for _,_,_,_,n,_ in choices)
        max_total[j] = max_total[j+1]+max(max(population(m)+n for m,n in opts)
                                           for _,_,_,_,_,opts in choices)
        old_union[j] = old_union[j+1]
        for _,_,_,m,_,_ in choices:
            old_union[j] |= m
        triple[j] = triple[j+1]+any(t for _,t,_,_,_,_ in choices)
    for _,opts in slim:
        for m,n in opts:
            old_union[-1] |= m
            max_new[-1] = max(max_new[-1],n)
            max_total[-1] = max(max_total[-1],population(m)+n)
    if slim:
        for j in range(len(grouped)):
            old_union[j] |= old_union[-1]
            max_new[j] += max_new[-1]
            max_total[j] += max_total[-1]

    def visit(j,cost,t,old,n,total,support,options):
        if not cost<=target<=cost+max_cost[j] or hard & ~(old | old_union[j]):
            return
        if n+max_new[j]<required_new or total+max_total[j]<population(hard)+required_new:
            return
        if not t<=needed_triples<=t+triple[j]:
            return
        if j==len(grouped):
            possible = option_frontier(options)
            if not slim:
                if possible.get(hard,-1)>=required_new:
                    yield support
            else:
                for axes,choices in slim:
                    if any((covered | m)==hard and got+want>=required_new
                           for covered,got in possible.items() for m,want in choices):
                        yield tuple(sorted((*support,*((i,external_size) for i in axes))))
            return
        line,choices = grouped[j]
        for further,add_triple,r,mask,new,alternatives in choices:
            if t+add_triple<=needed_triples:
                extra = max(population(m)+n for m,n in alternatives)
                yield from visit(j+1,cost+further,t+add_triple,old | mask,n+new,total+extra,
                                 support+((line,r),) if r else support,
                                 options+(alternatives,) if r else options)

    yield from visit(0,0,0,0,0,0,(),())


def rich_vectors(roles,hard,slim):
    # The selected central triple and compulsory origin charges use all 17.
    if not slim:
        yield from occupancy_vectors(roles,hard,(),17,True)
    else:
        options = tuple(((i,),by_line) for i,by_line in slim)
        yield from occupancy_vectors(roles,hard,options,14,False)


def slim_crossing(support,k):
    hits = defaultdict(int)
    for i,_ in support:
        if i!=k and (p := crossing(i,k)):
            hits[p] += 1
    candidates = [p for p,n in hits.items() if n>=2]
    assert len(candidates)<=1 and all(n<=2 for n in hits.values())
    return candidates[0] if candidates else None


@cache
def fixed_templates(support,origin):
    p = ORIGIN if origin else slim_crossing(support,next(i for i,r in support if r==3))
    if p is None:
        return ()
    demands = tuple((i,left) for i,r in support
                    if (left := r-(not side(LINES[i],p))))
    assert sum(r for _,r in demands)==14
    return tuple(tuple(sorted((p,*fixed))) for fixed in placements(demands,{p}))


def candidate_groups():
    for dead in combinations(range(21),5):
        hard,rows = deletion_rows(dead)
        size = population(hard)
        if size!=10:
            continue
        kept = ((1 << len(OLD))-1)^bits(dead)
        old = tuple(p for j,p in enumerate(OLD) if j not in dead)
        origin_hard = hard_with_origin(rows,kept)
        rich,slim = role_options(rows,hard)
        for origin in (False,True):
            if origin:
                rich,_ = role_options(rows,origin_hard,True)
                if not any(t for _,role in rich for _,t,_,_ in role):
                    continue
                if not rich_incidences(rich,origin_hard,True,False):
                    continue
                if not (totals := rich_incidences(rich,origin_hard,True,True)):
                    continue
                assert totals==(17,)
                admissible = ()
                target = origin_hard
            else:
                full_five = sum(len(order)==5 for order,_ in rows.values())
                if size+8>14+2*full_five+2 or not slim_incidences(rich,slim,hard,False):
                    continue
                possible = slim_incidences(rich,slim,hard,True)
                if not possible:
                    continue
                assert {used for _,used in possible}=={14}
                allowed = {i for i,_ in possible}
                admissible = tuple((i,opts) for i,opts in slim if i in allowed)
                target = hard
            yield dead,old,origin,rich_vectors(rich,target,admissible)


def main():
    hist,roles,templates,minimum = (Counter() for _ in range(4))
    worst = []
    for dead,old,origin,supports in candidate_groups():
        hist[origin] += 1
        for support in supports:
            roles[origin] += 1
            for fixed in fixed_templates(support,origin):
                assert len(fixed)==len(set(fixed))==8
                assert all(sum(not side(LINES[i],p) for p in fixed)==r for i,r in support)
                templates[origin] += 1
                result = min_balance(old+fixed)
                minimum[origin,result] += 1
                if result>2:
                    worst.append((dead,support,fixed,result))
    print("deletion choices",dict(hist))
    print("support vectors",dict(roles))
    print("fixed templates",dict(templates))
    print("minimum imbalance",dict(minimum))
    print("survivors",worst[:10])
    assert not worst


if __name__ == "__main__":
    main()
