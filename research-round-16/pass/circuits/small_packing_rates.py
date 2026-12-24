"""Check upper potentials and integral primal packings in game rows 10, 27, 35."""

from collections import Counter
from fractions import Fraction
from heapq import heappop, heappush
from math import gcd
from pathlib import Path


def check(q, signed, target, minimum, periods, costs, groups):
    P = len(costs)
    powers = [pow(2, i, q) for i in range(P)]
    assert len(set(powers)) == P and pow(2, P, q) == 1
    distances = [None] * q
    distances[0] = 0
    queue = [(0, 0)]
    while queue:
        value, start = heappop(queue)
        if value != distances[start]:
            continue
        for power, cost in zip(powers, costs):
            assert cost > 0
            for sign in ((1, -1) if signed else (1,)):
                end = (start + sign*power) % q
                new = value + cost
                if distances[end] is None or new < distances[end]:
                    distances[end] = new
                    heappush(queue, (new, end))
    assert distances[target] == minimum
    used = Counter()
    count = 0
    for copies, *support in groups:
        assert copies > 0 and support and all(1 <= abs(x) <= P for x in support)
        assert signed or all(x > 0 for x in support)
        assert sum((1 if x > 0 else -1) * powers[abs(x)-1] for x in support) % q == target
        for x in support:
            used[abs(x)-1] += copies
        count += copies
    assert all(used[i] == periods for i in range(P))
    assert count * minimum == periods * sum(costs)
    orbit = {sign*power*target % q for sign in ((1, -1) if signed else (1,)) for power in powers}
    return orbit, Fraction(count, periods), P


def finite_prefix_optima(q, signed, limit):
    """Independent disjoint-subset search on the actual first limit bit positions."""
    maximum = [0] * (limit+1)
    reachable = [{0}]
    for i in range(limit):
        magnitude = pow(2, i, q)
        new = [{(r + sign*magnitude) % q for r in old
                for sign in ((1, -1) if signed else (1,))}
               for old in reachable]
        reachable.extend(new)
    for slope in range(1, q):
        if gcd(q, slope) != 1:
            continue
        best = [0] * (1 << limit)
        for mask in range(1, 1 << limit):
            pivot = mask & -mask
            best[mask] = best[mask ^ pivot]
            rest = mask ^ pivot
            sub = rest
            while True:
                portion = sub | pivot
                if slope in reachable[portion]:
                    best[mask] = max(best[mask], 1 + best[mask ^ portion])
                if not sub:
                    break
                sub = (sub-1) & rest
        for k in range(limit+1):
            maximum[k] = max(maximum[k], best[(1 << k)-1])
    return maximum


def main():
    path = Path(__file__).with_name('small-packing-certificates.txt')
    cases = {}
    for line in path.read_text().splitlines():
        label, *values = line.split()
        data = list(map(int, values))
        if label == 'case':
            key = tuple(data)
            cases[key] = ([], [])
        elif label == 'cost':
            cases[key][0].extend(data)
        else:
            assert label == 'group'
            cases[key][1].append(data)
    families = {}
    for (q, signed, target, minimum, periods), (costs, groups) in cases.items():
        orbit, count, length = check(q, signed, target, minimum, periods, costs, groups)
        rates = families.setdefault((q, signed), {})
        assert not orbit.intersection(rates)
        rates.update(dict.fromkeys(orbit, Fraction(length)/count))
    for (q, signed), rates in families.items():
        assert set(rates) == {u for u in range(q) if gcd(u,q) == 1}
        print(f'modulus {q}, signed={signed}, minimum columns per input {min(rates.values())}')

    for q, signed, formula in (
        (5, False, lambda k: (k + (k+3)//4)//2),
        (5, True, lambda k: (3*k + 1)//4),
        (15, True, lambda k: 2*(k//4) + int(k%4 != 0)),
        (15, False, lambda k: (30*(k//4) + (0, 16, 24, 28)[k%4])//16),
    ):
        observed = finite_prefix_optima(q, signed, 12)
        assert observed == [formula(k) for k in range(13)]
        print(f'modulus {q}, signed={int(signed)}, exact widths 0..12: {observed}')


if __name__ == '__main__':
    main()
