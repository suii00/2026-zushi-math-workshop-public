"""Find an exact k-point insertion on one rational line with a given minimum imbalance."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations

from four_triples import cross, dot, primitive, sign


def plus(u, v, left=1, right=1):
    return primitive(tuple(left*x + right*y for x, y in zip(u, v)))


def imbalance(points):
    lines = {cross(p, q) for p, q in combinations(points, 2)}
    return min(abs(sum(sign(dot(line, p)) for p in points)) for line in lines)


def insert(points, line, count, minimum):
    """Return one rational witness, or None after checking all real placements."""
    points = tuple(primitive(p) for p in points)
    if count < 1 or len(points)+count < 2 or len(set(points)) != len(points) or any(p is None or p[2] <= 0 for p in points):
        raise ValueError("need a nonempty insertion, distinct finite old points, and at least two final points")
    line = primitive(line)
    if line is None or line[:2] == (0, 0):
        raise ValueError("need an affine line")
    a, b, _ = line
    carrier_determined = count >= 2 or any(not dot(line,p) for p in points)
    if carrier_determined and abs(sum(sign(dot(line,p)) for p in points)) < minimum:
        return None
    direction = (b, -a, 0)
    if direction < (0,0,0):
        direction = tuple(-x for x in direction)
    anchor = primitive((-line[2], 0, a)) if a else primitive((0, -line[2], b))
    old = set(points)
    events = defaultdict(list)
    events[anchor]
    for p in old:
        if not dot(line,p):
            events[p]
    lines = {cross(p,q) for p,q in combinations(points,2)}
    for axis in lines:
        if axis == line:
            continue
        old_sum = sum(sign(dot(axis,p)) for p in points)
        # Even the worst possible placement keeps this determined line good.
        # Its cut is still needed to test new/old lines below.
        intersection = cross(axis,line)
        if not intersection[2]:
            if abs(old_sum + count*sign(dot(axis,anchor))) < minimum:
                return None
            continue
        constraints = events[intersection]
        if abs(old_sum) < minimum + count:
            constraints.append((old_sum, sign(dot(axis,direction))))
    ordered = sorted(events, key=lambda p:(Fraction(p[0],p[2]), Fraction(p[1],p[2])))
    cells = []
    prev = tuple(-x for x in direction)
    for event in ordered:
        cells.extend(((prev,event), (event,event)))
        prev = event
    cells.append((prev,direction))

    # Each possible rank is local to one cell. Coarse pass checks old lines
    # only, so an impossible old-side profile avoids unnecessary determinants.
    def run(full):
        progress = {0: ()}
        for left,right in cells:
            at_event = left == right
            sample = left if at_event else plus(left,right)
            if at_event and left in old:
                max_here = 0
            else:
                max_here = 1 if at_event else count
            rank_ok = [True] * (count + 1)
            if full and max_here:
                for q in points:
                    if not dot(line,q):
                        continue
                    through = cross(sample,q)
                    delta = sum(sign(dot(through,p)) for p in points)
                    toward = sign(dot(through,direction))
                    for rank in range(1,count + 1):
                        if abs(delta + toward*(count + 1 - 2*rank)) < minimum:
                            rank_ok[rank] = False
            next_step = {}
            for j,history in progress.items():
                for take in range(min(max_here,count-j) + 1):
                    if take and not rank_ok[j+take]:
                        break
                    if at_event and any(abs(d+s*(count-2*j-take)) < minimum for d,s in events[left]):
                        continue
                    if j+take not in next_step:
                        next_step[j+take] = history + (take,) if full else ()
            progress = next_step
            if not progress:
                return None
        return progress.get(count)
    if run(False) is None:
        return None
    selected = run(True)
    if selected is None:
        return None
    result = []
    for (u,v),k in zip(cells,selected):
        if not k:
            continue
        if u == v:
            assert k == 1
            result.append(u)
        else:
            result.extend(plus(u,v,k+1-i,i) for i in range(1,k+1))
    assert len(set(result)-old) == count and imbalance(points+tuple(result)) >= minimum
    return tuple(result)
