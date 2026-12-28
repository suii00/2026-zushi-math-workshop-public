"""Exact optimal depth when the surviving directions have prescribed successors."""
from itertools import product
from random import Random

from face_cycles import power, split
from face_oracle import isometries
from face_small import groups, min_depth
from two_faces import random_table


def cycles(p):
    seen = set()
    for i in range(len(p)):
        trail = []
        while i not in seen:
            seen.add(i)
            trail.append(i)
            i = p[i]
        if i in trail:
            yield trail[trail.index(i):]


def formula(k, g, p):
    cost = 0
    for c in cycles(p):
        positive, mask, _ = split(k, power(g, len(c)))
        cost += len(c) if not k else 2*len(c)-1+len(positive)+bool(mask)
    return cost


def detect(k, g, p, ask):
    # ask(i,x) has already cancelled g on the output.
    # The high bit indicates survival into direction p[i].
    for c in cycles(p):
        pos, neg, s = split(k, power(g, len(c)))
        forward = [power(g, j) for j in range(len(c))]
        inverse = []
        for perm in forward:
            inv = list(perm)
            for a, b in enumerate(perm):
                inv[b] = a
            inverse.append(inv)

        def hit(j, x):
            y = ask(c[j], forward[j][x])
            if y >> k:
                return None
            return inverse[j][y]

        locked = 0
        for j in range(len(c)):
            while (t := hit(j, s)) is not None:
                bit = s ^ t
                if not bit or bit & (neg | locked):
                    break
                assert bit.bit_count() == 1
                block, = (b for b in pos if b & bit)
                locked |= block
                s ^= block
            else:
                continue
            break
        else:
            if not k:
                return False
            if all(hit(j, s ^ neg) is None for j in range(len(c)-int(not neg))):
                return False
    return True


def direct(k, g, p, tables):
    # Iterate from all distance-one points. A missing transition enters the face.
    done = set()
    for x in range(len(g)):
        for i in range(len(p)):
            path = set()
            state = i, x
            while state not in done:
                if state in path:
                    return False
                path.add(state)
                a, y = state
                if not tables[a][y] >> k:
                    break
                state = p[a], g[y]
            done.update(path)
    return True


def exercise(k, g, p, tables, budget):
    calls = 0

    def oracle(i, x):
        nonlocal calls
        calls += 1
        return tables[i][x]

    ans = detect(k, g, p, oracle)
    assert calls <= budget
    assert ans == direct(k, g, p, tables)
    return int(ans)


def exhaustive(k, m):
    # Images of a single normal direction, including all consistent miss answers.
    options = []
    for x in range(1 << k):
        options.append([x]+[x ^ (1 << j) for j in range(k+1)])
    def legal(row):
        return all((row[x] ^ row[x ^ (1 << j)]).bit_count() <= 1
                   for x in range(len(row)) for j in range(k))
    choices = [row for row in product(*options) if legal(row)]
    data = list(product(choices, repeat=m))
    partitions = groups([sum(tables, ()) for tables in data])
    cases = 0
    hist = {}
    for g in isometries(k):
        for p in product(range(m), repeat=m):
            budget = formula(k, g, p)
            yes = sum(exercise(k, g, p, tables, budget) << i for i, tables in enumerate(data))
            depth = min_depth(len(data), partitions, yes)
            assert depth == budget
            hist[depth] = hist.get(depth, 0)+1
            cases += 1
    print(k, m, "maps per choice", len(data), "choices", cases, "depths", sorted(hist.items()))


def random_check():
    rng = Random(280103)
    for _ in range(5000):
        k = rng.randint(1, 7)
        m = rng.randint(1, 11)
        perm = rng.sample(range(k), k)
        mask = rng.randrange(1 << k)
        g = [mask ^ sum(((x >> i) & 1) << j for i, j in enumerate(perm))
             for x in range(1 << k)]
        p = [rng.randrange(m) for _ in range(m)]
        tables = []
        for i in range(m):
            values = random_table(k, 0 if rng.randrange(5) else None, rng)
            tables.append([x | (int(dest is not None) << k) for x, dest in values])
        exercise(k, g, p, tables, formula(k, g, p))
    print("random", 5000)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for args in ((0, 4), (1, 3), (2, 2)):
        exhaustive(*args)
    random_check()
