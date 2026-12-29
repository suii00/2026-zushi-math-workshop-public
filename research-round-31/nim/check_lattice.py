"""Periodic matching checks. Python 3.12, standard library only."""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random

import check_rotation


def orbit_lengths(width, allowed):
    # Actual occupied integer positions, no bit shifts.
    seen = set()
    cycles = Counter()
    for k in range(width + 1):
        for current in combinations(range(width), k):
            past = {}
            while current not in seen:
                seen.add(current)
                past[current] = len(past)
                occupied = set(current)
                for i, choices in enumerate(allowed):
                    if i in occupied:
                        continue
                    free = {i + d for d in choices} - occupied
                    if free:
                        occupied.add(min(free))
                p = len(allowed)
                current = tuple(sorted(j - p for j in occupied if j >= p))
            if current in past:
                cycles[len(past) - past[current]] += 1
    return cycles


def check_greedy():
    rng = Random(831)
    count = 0
    for width in range(5, 13):
        for _ in range(90):
            p = rng.randint(1, 18)
            choices = range(width + 1)
            d = [rng.sample(choices, rng.randrange(width + 2)) for _ in range(p)]
            masks = [sum(1 << shift for shift in row) for row in d]
            assert orbit_lengths(width, d) == Counter(check_rotation.rotations(masks)[-1])
            count += 1
    print("greedy", count)


def links(left, right):
    # Left offsets -1, 0, 1 or 2 (unmatched).
    # Three neighboring left choices determine the middle right's matching.
    for a, b, c in product((-1, 0, 1, 2), repeat=3):
        seq = (a, b, c)
        assigned = [i for i in range(3) if seq[i] == 1 - i]
        if len(assigned) > 1:
            continue
        mark = right.index(assigned[0] - 1) if assigned else 3
        for i in range(3):
            if seq[i] == 1 - i:
                continue
            if seq[i] == 2 or left[i].index(seq[i]) > left[i].index(1 - i):
                if mark > right.index(i - 1):
                    break
        else:
            yield 4 * (a + 1) + b + 1, 4 * (b + 1) + c + 1


def traces(edges):
    matrix = [[int(i == j) for j in range(16)] for i in range(16)]
    for _ in range(8):
        for transitions in edges:
            new = [[0] * 16 for _ in range(16)]
            for x, y in transitions:
                for j in range(16):
                    new[j][y] += matrix[j][x]
            matrix = new
        yield sum(matrix[j][j] for j in range(16))


def check_traces():
    prefs = tuple(permutations((-1, 0, 1)))
    for p in (1, 2):
        cases = Counter()
        for legs in product(prefs, repeat=2 * p):
            left, right = legs[:p], legs[p:]
            edges = [list(links((left[j-1], left[j], left[(j+1) % p]), right[j]))
                     for j in range(p)]
            a = tuple(traces(edges))
            if all(n >= 2**m for m, n in enumerate(a, 1)):
                cases[0] += 1
            elif len(set(a)) == 1:
                cases[1] += 1
            else:
                assert a == a[:2] * 4 and a[0] < a[1]
                cases[2] += 1
        assert cases == ({1: 26, 2: 10} if p == 1 else {0: 98, 1: 1198})
        print("traces", p, sorted(cases.items()))


def check_torus(m):
    # Bits X, Y, Z at each position. Y is constant along each row.
    # Nine possible implication types, enumerated by three masks a,b,c.
    n = m * m

    def neighbors(bits, mask):
        out = 0
        for i, j in product(range(m), repeat=2):
            if bits >> (i*m+j) & 1:
                for k, (di, dj) in enumerate(((0, 0), (0, 1), (1, 0))):
                    if mask >> k & 1:
                        out |= 1 << (((i+di) % m)*m + (j+dj) % m)
        return out

    images = [[neighbors(bits, mask) for bits in range(1 << n)]
              for mask in range(8)]
    rows = range(1 << m)
    fills = [sum(1 << (i*m+j) for i in range(m) if row >> i & 1
                 for j in range(m)) for row in rows]
    tests = strict = 0
    for a, b, c in product(range(8), repeat=3):
        counts = []
        for y in fills:
            # X must contain all implications from Y and Z. Sum over Z.
            counts.append(sum(1 << (n - (images[a][y] | images[c][z]).bit_count())
                              for z in range(1 << n) if not images[b][z] & ~y))
        for i, j in product(rows, repeat=2):
            assert counts[i] * counts[j] <= counts[i & j] * counts[i | j]
        for i in rows:
            k = i.bit_count()
            threshold = counts[-1]**k * counts[0]**(m-k)
            assert counts[i]**m <= threshold
            strict += counts[i]**m < threshold
            tests += 1
        if (a, b, c) == (1, 1, 4):
            # One Z-to-X edge runs to the next row.
            for i in rows:
                drops = sum((i >> j & 1) > (i >> ((j+1) % m) & 1)
                            for j in range(m))
                pairs = drops * m
                assert counts[i] == 3**pairs * 2**(n-2*pairs)
    print("torus", m, tests, strict)


if __name__ == "__main__":
    check_greedy()
    check_traces()
    for side in (2, 3):
        check_torus(side)
