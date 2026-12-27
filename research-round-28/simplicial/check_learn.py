"""Brute comparisons and large symbolic examples for Learn.md."""
from math import prod
from random import Random

from learn import Learn
from perturb import maps
from profiles import random_circuit
from recurrent_small import periodic


def check(f, n, all_seeds, rng=None):
    r = periodic(f)
    runs = 0
    peak = 0
    for x in sorted(r) if all_seeds else [rng.choice(sorted(r))]:
        result = Learn(n, f.__getitem__, x)
        assert {y for y in range(1 << n) if result.contains(y)} == r
        assert all(f[y] == result.sigma(y) for y in r)
        runs += 1
        peak = max(peak, sum(result.counts))
    return runs, peak


def block_map(n, omit=0):
    lo = (1 << (n//2))-1

    def f(z):
        a, b = z & lo, z & ~lo
        q = (a if a.bit_count() == 1 else 0) | (b if b.bit_count() == 1 else 0)
        return 0 if q == omit else q

    return f


def witnesses():
    for n in range(2, 9):
        f = block_map(n)
        r = periodic([f(z) for z in range(1 << n)])
        for i in range(n//2):
            for j in range(n//2, n):
                key = (1 << i) | (1 << j)
                alt = block_map(n, key)
                table = [alt(z) for z in range(1 << n)]
                assert all((w ^ table[z ^ (1 << k)]).bit_count() <= 1
                           for z, w in enumerate(table) for k in range(n))
                assert periodic(table) == r-{key}

    n = 32
    r = Learn(n, block_map(n), 0)
    assert all(r.contains((1 << i) | (1 << j)) == (i//16 != j//16)
               for i in range(n) for j in range(i+1, n))
    assert sum(r.counts) >= n*n//4
    print("two blocks", n, r.counts, "needed", n*n//4)


def long_action():
    lengths = [2, 3, 5, 7, 11]
    n = sum(lengths)
    parts, seed, m = [], 0, 0
    for a in lengths:
        parts.append((m, a, (1 << a)-1))
        seed |= 1 << m
        m += a

    def f(z):
        y = 0
        for i, a, mask in parts:
            b = (z >> i) & mask
            y |= (((b << 1) & mask) | (b >> (a-1))) << i
        return y

    r = Learn(n, f, seed)
    assert all(v == (1 << (2*n))-1-(1 << (i ^ 1)) for i, v in enumerate(r.rel))
    assert all(r.sigma(x) == f(x) for x in [0]+[1 << i for i in range(n)])
    print("full cube", n, "orbit", prod(lengths), "queries", r.counts)


def main():
    for n in range(1, 4):
        runs = peak = 0
        for table in maps(n):
            t, h = check(table, n, True)
            runs += t
            peak = max(h, peak)
        print("all", n, runs, peak)
    rng = Random(28027)
    for n in range(4, 11):
        runs = peak = 0
        for _ in range(80):
            f = random_circuit(n, rng)
            t, h = check([f(z) for z in range(1 << n)], n, n <= 6, rng)
            runs += t
            peak = max(h, peak)
        print("sample", n, runs, peak)
    witnesses()
    long_action()


if __name__ == "__main__":
    main()
