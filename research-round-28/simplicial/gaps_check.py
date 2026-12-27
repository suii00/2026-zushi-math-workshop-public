"""Alternative count on the same table, using the nearest subsequent overlap."""

from functools import cache
import sys

width = 1024
period = 6 * width
odd = range(1, width, 2)
evens = range(0, period, 2)
special = (4, 8, 12, 16, 32, 48, 64, 128, 192, 256, 512, 768)

table = {}
with open(sys.argv[1], encoding="ascii") as rows:
    for j, line in enumerate(rows):
        s = ((1 << 20) + 2*j + 1) % period
        values = tuple(map(int, line.split()))
        assert s not in table and len(values) == width
        table[s] = values
assert len(table) == period // 2


@cache
def low(s, a):
    # For b<s set t=s-b-1. The target appears at t or at the
    # first subsequent even argument sharing a bit with b.
    missing = set()
    for t in range(2, a, 2):
        b = s - t - 1 + period
        if b & t:
            next_hit = t+2 if (t+2) & b else t+2+(b & -b)
            if next_hit > a:
                missing.add(-1-t)
    return not missing.difference(table[s][:a+1])


@cache
def stop(s, u):
    try:
        direct = table[s].index(u+1)
    except ValueError:
        direct = width
    a = u+1
    if direct < a or not low(s, a):
        return direct
    if any(a < stop(s, v) for v in special if v < u):
        return direct
    return min(direct, a+1)


def allowed(d, a):
    s = (d+a) % period
    return low(s, a) and all(stop(s, u) <= a for u in special if u < a)


def verify():
    # For each marked position list candidate right endpoints. Empty
    # lists are the cases proved immediately.
    candidates = {}
    marked = {}
    for d in evens:
        limits = [(u, stop((d-u-1) % period, u)) for u in special]
        limits = [(u, r) for u, r in limits if r > u+1]
        cases = {a: tuple(u for u, r in limits if u < a < r)
                 for a in odd if a & d}
        candidates[d] = cases
        marked[d] = {a for a in cases if not cases[a]}
    groups = 0
    exceptions = []
    second = set()
    minima = []
    slack = []
    for d in evens:
        residue = d % width
        if not residue:
            continue
        groups += 1
        q = 1 << (residue.bit_length()-1)
        before = set()
        after = set()
        seen = set()
        count = 0
        for a, choices in candidates[d].items():
            left = {u for u in choices if a not in marked[(d-u-a-1) % period]}
            seen.update(left)
            if not (a % q & d) and allowed(d, a % q):
                count += 1
                before.update(choices)
                after.update(left)
        if count <= len(before):
            second.add(residue)
        slack.append(count-len(after))
        exceptions.append(len(seen))
        minima.append(len(candidates[d])-len(seen))
    print("cases, margin, classes, exceptions", groups, min(slack), min(minima),
          max(exceptions))
    print("second pass modulo 1024", *sorted(second))
    assert (groups, min(slack), min(minima), max(exceptions)) == (3066, 1, 252, 10)
    assert second == {638, 702, 734, 750, 758, 762, 766}


if __name__ == "__main__":
    verify()
