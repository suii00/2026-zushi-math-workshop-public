"""Joint old- and new-pivot incidence bounds for sixteen old and eight new points."""
from collections import Counter
from functools import cache
from itertools import combinations

from audit_low_usefulness import (BASE, LINES, OLD, OLD_SET, OLD_SIGNS, ON,
                                  RICH, bits, meet, population, side)


ORIGIN = (0,0,1)
ORIGIN_SIDES = tuple(side(line,ORIGIN) for line in LINES)
CENTRAL = [i for i in RICH if not ORIGIN_SIDES[i]]


@cache
def least_imbalance(score, r, fixed_side=0):
    outside = 8-r-bool(fixed_side)
    return min((abs(score+fixed_side+2*j-outside) for j in range(outside+1)
                if abs(score+fixed_side+2*j-outside) >= 3), default=24)


@cache
def pivot_masks(s, relevant, score, r):
    """Eligible hard old pivots and number of new pivots for one line."""
    total = s+r
    delta = least_imbalance(score,r)
    tails = {j for j in range(total) if abs(2*j+1-total)>delta}
    options = set()
    for new in combinations(range(total),r):
        old_positions = tuple(j for j in range(total) if j not in new)
        old_mask = bits(i for i,j in enumerate(old_positions)
                        if j in tails and relevant & (1 << i))
        new_count = sum(j in tails for j in new)
        options.add((old_mask,new_count))
    return tuple((a,b) for a,b in sorted(options) if not any(
        not a & ~c and d>=b and (c,d)!=(a,b) for c,d in options
    ))


@cache
def pivot_options(s, relevant, score, r):
    options = {(population(mask),new_count)
               for mask,new_count in pivot_masks(s,relevant,score,r)}
    return tuple((a,b) for a,b in sorted(options) if not any(
        c >= a and d >= b and (c,d)!=(a,b) for c,d in options
    ))


def before_origin(p):
    x,y,_ = OLD[p]
    return x<0 or (x==0 and y<0)


@cache
def pivot_masks_with_origin(s, relevant, score, r, fixed_side, origin_rank):
    """Eligible hard old pivots, number of other new pivots, and the origin."""
    total = s+r
    delta = least_imbalance(score,r,fixed_side)
    tails = {j for j in range(total) if abs(2*j+1-total)>delta}
    options = set()
    for new in combinations(range(total),r):
        old_positions = tuple(j for j in range(total) if j not in new)
        old_mask = bits(i for i,j in enumerate(old_positions)
                        if j in tails and relevant & (1 << i))
        new_count = sum(j in tails for j in new)
        if fixed_side:
            options.add((old_mask,new_count,False))
            continue
        for j in new:
            if sum(k<j for k in old_positions)==origin_rank:
                options.add((old_mask,new_count-(j in tails),j in tails))
    return tuple((a,b,c) for a,b,c in sorted(options) if not any(
        not a & ~i and j>=b and k>=c and (i,j,k)!=(a,b,c) for i,j,k in options
    ))


@cache
def pivot_options_with_origin(s,relevant,score,r,fixed_side,origin_rank):
    options = {(population(a),b,c) for a,b,c in
               pivot_masks_with_origin(s,relevant,score,r,fixed_side,origin_rank)}
    return tuple((a,b,c) for a,b,c in sorted(options) if not any(
        i>=a and j>=b and k>=c and (i,j,k)!=(a,b,c) for i,j,k in options
    ))


def deletion_rows(dead):
    kept = ((1 << 21)-1)^bits(dead)
    hard = kept
    rows = {}
    for i,base in enumerate(BASE):
        order = tuple(j for j in ON[i] if kept & (1 << j))
        if len(order)<2:
            continue
        score = base-sum(OLD_SIGNS[j][i] for j in dead)
        rows[i] = order,score
        for r in (0,1):
            delta = least_imbalance(score,r)
            hard &= ~bits(p for j,p in enumerate(order) if abs(2*j+1-len(order))+r>delta)
    return hard,rows


def hard_with_origin(rows,kept):
    """Find additional hard pivots after fixing the origin as a new point."""
    eligible = 0
    for i,(order,score) in rows.items():
        fixed_side = ORIGIN_SIDES[i]
        if fixed_side:
            for r in (0,1):
                delta = least_imbalance(score,r,fixed_side)
                eligible |= bits(p for j,p in enumerate(order)
                                 if abs(2*j+1-len(order))+r>delta)
        else:
            delta = least_imbalance(score,1)
            for j,p in enumerate(order):
                rank = j+(not before_origin(p))
                if abs(2*rank-len(order))>delta:
                    eligible |= 1 << p
    return kept & ~eligible


def coarse_limit(high_four, high_five, incidences):
    # t full five-old lines may serve up to four pivots on two incidences.
    # p one-new lines use different original five-old lines.
    return max(2*((incidences-p)//2)+p+2*t
               for t in range(high_five+1) for p in range(high_four-t+1))


def aggregate_limits(roles):
    dp = [-100]*18
    dp[0] = 0
    for role in roles:
        next_dp = dp[:]
        for r,values in enumerate(role,1):
            total = max(a+b for a,b in values)
            for i in range(r,18):
                next_dp[i] = max(next_dp[i],dp[i-r]+total)
        dp = next_dp
    return max(dp[:17]),max(dp)


def separate_limits(roles):
    """Maximize old-pivot capacity subject to at least eight new targets."""
    dp = {(0,0):0}
    for role in roles:
        next_dp = dp.copy()
        for r,values in enumerate(role,1):
            for (used,new_count),old_count in dp.items():
                if used+r>17:
                    continue
                for a,b in values:
                    state = used+r,min(8,new_count+b)
                    next_dp[state] = max(next_dp.get(state,-1),old_count+a)
        dp = next_dp
    return tuple(max((v for (i,n),v in dp.items() if i<=limit and n==8),default=-1)
                 for limit in (16,17))


def limit_with_origin(roles):
    """Charge every origin incidence and require an eligible origin pivot."""
    dp = {(0,0,False):0}
    for central,role in roles:
        next_dp = {}
        for (used,new_count,has_pivot),old_count in dp.items():
            state = used+central,new_count,has_pivot
            if state[0]<=17:
                next_dp[state] = max(next_dp.get(state,-1),old_count)
            for r,values in enumerate(role,1):
                if used+r>17:
                    continue
                for a,b,c in values:
                    state = used+r,min(7,new_count+b),has_pivot or c
                    next_dp[state] = max(next_dp.get(state,-1),old_count+a)
        dp = next_dp
    return max((v for (_,n,p),v in dp.items() if n==7 and p),default=-1)


def individual_roles(rows,hard):
    roles = []
    for line in RICH:
        if line not in rows:
            continue
        order,score = rows[line]
        s = len(order)
        relevant = bits(j for j,p in enumerate(order) if hard & (1 << p))
        role = [(0,0,0,0)]
        for r in (1,2):
            for local_mask,n in pivot_masks(s,relevant,score,r):
                global_mask = bits(p for j,p in enumerate(order) if local_mask & (1 << j))
                if global_mask or n:
                    role.append((r,n,global_mask,int(s==5 and r==2)))
        if len(role)>1:
            roles.append((line,role))
    return roles


def individual_old_limits(rows,hard):
    """Preserve old pivot identities and the possible exceptional-line counts."""
    roles = [role for _,role in individual_roles(rows,hard)]
    possible = [0]*(len(roles)+1)
    for i in reversed(range(len(roles))):
        possible[i] = possible[i+1]
        for _,_,m,_ in roles[i]:
            possible[i] |= m
    dp = {(0,0,0):1}
    for i,role in enumerate(roles):
        next_dp = {}
        mandatory = hard & ~possible[i+1]
        for (used,new_count,covered),exception_counts in dp.items():
            for r,n,m,b in role:
                union = covered | m
                if used+r>16 or mandatory & ~union:
                    continue
                state = used+r,min(8,new_count+n),union
                next_dp[state] = next_dp.get(state,0) | (exception_counts << b)
        dp = next_dp
    result = 0
    for (_,n,m),counts in dp.items():
        if n==8 and m==hard:
            result |= counts
    return tuple(j for j in range(4) if result & (1 << j))


def main():
    assert len(OLD)==len(OLD_SET)==21 and all(z>0 for _,_,z in OLD)
    assert all((x*w,y*w)<(u*z,v*z) for (x,y,z),(u,v,w) in zip(OLD,OLD[1:]))
    assert Counter(len(ON[i]) for i in RICH)=={3:15,5:3}
    assert ORIGIN not in OLD_SET and len(CENTRAL)==3
    assert all(i in CENTRAL for i,s in enumerate(ORIGIN_SIDES) if not s)
    for i in CENTRAL:
        coordinates = [OLD[j][0] or OLD[j][1] for j in ON[i]]
        assert len(coordinates)==3 and min(coordinates)<0<max(coordinates)
    intersections = {meet(LINES[i],LINES[j]) for i,j in combinations(RICH,2)}-{None}
    assert all(sum(side(LINES[i],p)==0 for i in RICH)<=2+(p==ORIGIN)
               for p in intersections)
    hard_counts, coarse, aggregate, separate, refined, individual = (Counter() for _ in range(6))
    for dead in combinations(range(21),5):
        hard,rows = deletion_rows(dead)
        size = population(hard)
        hard_counts[size] += 1
        high_four = sum(len(order)>=4 for order,_ in rows.values())
        high_five = sum(len(order)==5 for order,_ in rows.values())
        if size+8 > coarse_limit(high_four,high_five,17):
            continue
        coarse[size] += 1
        roles = []
        for line in RICH:
            if line not in rows:
                continue
            order,score = rows[line]
            relevant = bits(j for j,p in enumerate(order) if hard & (1 << p))
            options = tuple(pivot_options(len(order),relevant,score,r) for r in (1,2))
            assert all(a==0 for a,b in options[0])
            roles.append(options)
        if size+8 > aggregate_limits(roles)[1]:
            continue
        aggregate[size] += 1
        no_origin, may_origin = separate_limits(roles)
        if size > may_origin:
            continue
        separate[size,size>no_origin] += 1
        kept = ((1 << 21)-1)^bits(dead)
        origin_hard = hard_with_origin(rows,kept)
        assert hard & ~origin_hard == 0
        origin_roles = []
        for line in RICH:
            fixed_side = ORIGIN_SIDES[line]
            if line not in rows:
                if not fixed_side:
                    origin_roles.append((True,()))
                continue
            order,score = rows[line]
            relevant = bits(j for j,p in enumerate(order) if origin_hard & (1 << p))
            origin_rank = sum(map(before_origin,order))
            values = tuple(pivot_options_with_origin(len(order),relevant,score,r,
                                                    fixed_side,origin_rank)
                           for r in (1,2))
            assert all(a==0 for a,b,c in values[0])
            origin_roles.append((not fixed_side,values))
        may_use_origin = population(origin_hard) <= limit_with_origin(origin_roles)
        refined[size,size<=no_origin,may_use_origin] += 1
        if size<=no_origin:
            individual[individual_old_limits(rows,hard)] += 1
    print("all five-point deletions by hard pivot count",sorted(hard_counts.items()))
    print("passing coarse combined incidence bound",sorted(coarse.items()))
    print("passing per-line combined capacities",sorted(aggregate.items()))
    print("passing separate old/new capacities (hard, origin required)",sorted(separate.items()))
    print("after fixing the origin (hard, without origin, with origin)",sorted(refined.items()))
    print("old pivot identity covers without origin (possible special-line counts)",
          sorted(individual.items()))


if __name__ == "__main__":
    main()
