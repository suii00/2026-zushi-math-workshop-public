"""Axis generators, congruence tests and the upper bound in Progressions.md."""
from collections import deque
from itertools import combinations_with_replacement, product
from math import comb, gcd, lcm, prod


def axis(bits, p, r, limit):
    # Coordinates: y, two places per bit, b permissions to load the chosen
    # places, b permissions to clean, and b permissions for offset digits.
    w = 1 << bits
    n = 5 * bits + 1
    y = 0
    edges = []

    def node(i, a):
        return 1 + 2 * i + a

    def move(needs, dst=None, amount=0):
        assert all(u in range(n) and c >= 0 for u, c in needs)
        assert (dst is None and amount == 0) or (dst in range(n) and amount > 0)
        edges.append((needs, dst, amount))

    for j in range(bits):
        load = 1 + 2 * bits + j
        clean = load + bits
        offset = clean + bits
        move([(load, 1)], node(j, (p >> j) & 1), 1)
        if r >> j & 1:
            move([(offset, 1)], y, 1 << j)
        else:
            move([(offset, 1)])
        for a in (0, 1):
            v = node(j, a)
            move([(clean, 1), (v, 1)])
            needs = [(v, 1), (y, (1-a) * (1 << j) + int(j == 0))]
            if not j:
                move(needs, v, 2)
            else:
                for old in (0, 1):
                    move(needs + [(node(j - 1, old), 1)], v, 2)
            if j == bits - 1:
                move([(v, 1)], y, w)

    start = (w,) + (0,) * (2 * bits) + (1,) * (3 * bits)
    dist = {start: 0}
    todo = deque([start])
    values = set()
    while todo:
        s = todo.popleft()
        if not any(s[1:]):
            values.add(s[0])
        if dist[s] == limit:
            continue
        for needs, dst, amount in edges:
            if any(s[u] < c for u, c in needs):
                continue
            t = list(s)
            for u, c in needs:
                t[u] -= c
            if dst is not None:
                t[dst] += amount
            t = tuple(t)
            if t not in dist:
                dist[t] = dist[s] + 1
                todo.append(t)
    expected = {w + r + k*p for k in range(limit + 1)
                if 3*bits + k*(bits+1) <= limit}
    assert values == expected
    return len(dist), len(values)


def test_axis():
    total = size = answers = 0
    for b, length in ((1, 17), (2, 15), (3, 13)):
        for p in range(1, 1 << b):
            for r in range(p):
                states, found = axis(b, p, r, length)
                size += states
                answers += found
                total += 1
    print("axis", total, size, answers)


def test_sat():
    # Each clause is a triple of (variable, sign). Require exactly the same
    # valid truth assignments, not merely equisatisfiability.
    q = [2, 3, 5]
    variables = range(len(q))
    clauses = list(combinations_with_replacement(product(variables, (0, 1)), 3))
    invalid = {(p, j) for p in q for j in range(2, p)}
    residue = {}
    for clause in clauses:
        p = prod({q[i] for i, _ in clause})
        residue[clause] = {(p, r) for r in range(p)
                           if all(r % q[i] == 1-sign for i, sign in clause)}
    count = unsat = 0
    for k in range(4):
        for formula in combinations_with_replacement(clauses, k):
            forbidden = invalid.union(*(residue[c] for c in formula))
            ok = {tuple(t % p for p in q) for t in range(prod(q))
                  if all(t % p != r for p, r in forbidden)}
            truth = {x for x in product((0, 1), repeat=len(q))
                     if all(any(x[i] == sign for i, sign in c) for c in formula)}
            assert truth == ok
            count += 1
            unsat += int(not truth)
    print("formulas", count, unsat)


def test_missing():
    for b in range(1, 11):
        w = 1 << b
        m = lcm(*range(1, w))
        assert m % comb(w-2, (w-2)//2) == 0
        if b <= 3:
            terms = [(p, r) for p in range(1, w) for r in range(p-1)]
            absent = [t for t in range(2*m) if all(t % p != r for p, r in terms)]
            assert absent == [m-1, 2*m-1]
        print("missing", b, m.bit_length())


def test_residues():
    count = 0
    limit = 10
    infinity = 10**6
    for mask in range(1, 1 << limit):
        gen = [i+1 for i in range(limit) if mask >> i & 1]
        q = min(gen)
        dist = [0] + [infinity] * (q-1)
        for _ in range(q-1):
            for a in range(q):
                for p in gen:
                    b = (a+p) % q
                    dist[b] = min(dist[b], dist[a] + p)
        present = {0}
        for x in range(1, 2*limit**2+1):
            if any(x-p in present for p in gen):
                present.add(x)
            assert (x in present) == (dist[x % q] <= x)
            if x >= limit**2:
                assert (x in present) == (x % gcd(*gen) == 0)
        count += 1
    print("residues", count)


if __name__ == "__main__":
    test_axis()
    test_sat()
    test_missing()
    test_residues()
