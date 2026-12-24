"""Finite consistency tests for the prime-circle paper. Standard Python 3.9+.

The theorem is analytic. These tests audit the example, the local Fourier
identity in integer form, and the bookkeeping of the splices, not the theorem.
"""
from collections import Counter
from itertools import combinations, product
from math import prod
from random import Random

if not __debug__:
    raise SystemExit('Use Python without -O')


def example():
    order = [1, 3, 2, 7, 6, 5, 4, 9, 10, 11, 12, 13, 8]
    assert sorted(order) == list(range(1, 14))
    values = [a*b-1 for a, b in zip(order, order[1:]+order[:1])]
    assert values == [2, 5, 13, 41, 29, 19, 35, 89, 109, 131, 155, 103, 7]
    for value in values[1:]:
        n, primes = value, []
        for p in range(2, n+1):
            while n % p == 0:
                n //= p
                primes.append(p)
        assert 1 <= len(primes) <= 3 and len(set(primes)) == len(primes)
        assert min(primes)**2 > len(order)
    print('n = 13, cyclic edge values:', values)


def divisors(primes):
    for r in range(len(primes)+1):
        yield from combinations(primes, r)


def projections():
    """Use c_p(t)=p*[p divides t]-1, the prime Ramanujan sum."""
    rng = Random(903)
    primes = (3, 5, 7, 11)
    count = 0
    for _ in range(12):
        pi = {p: rng.sample(range(p), p) for p in primes}
        A = rng.sample(range(-72, 29), 23)
        B = rng.sample(range(18, 198), 29)
        T = {}
        for factors in divisors(primes):
            def kernel(x, y, permute):
                return prod(p * ((pi[p][x % p] if permute else x % p) == y % p)-1
                            for p in factors)
            # Norms of the primitive-frequency projections agree even for
            # nonlinear coordinate permutations. Evaluate both norms by CRT.
            before = sum(kernel(i, j, False) for i in A for j in A)
            after = sum(prod(p*(pi[p][i%p] == pi[p][j%p])-1 for p in factors)
                        for i in A for j in A)
            assert before == after and before >= 0
            T[factors] = sum(kernel(i, j, True) for i in A for j in B)
            C = sum(all(pi[p][i % p] == j % p for p in factors) for i in A for j in B)
            assert prod(factors)*C == sum(T[f] for f in divisors(factors))
            count += 1
    print('CRT projection identities:', count)


def splices():
    """Check both ends of (6), including coincidences of group labels."""
    count = 0
    for pp in [(3,), (3, 5), (3, 5, 7)]:
        M = prod(pp)
        for c, sign in [(1, -1), (2, -1), (2, 1)]:
            pi = [next(b for b in range(M)
                       if all(b%p == (0 if x%p == 0 else -sign*pow(c*x, -1, p)%p)
                              for p in pp)) for x in range(M)]
            assert len(set(pi)) == M
            def ok(x, t):
                return all((c*x*pi[t%M]+sign)%p for p in pp)
            sequence = [(2*i)%M for i in range(M)]
            assert len(set(sequence)) == M
            assert all(ok(x, x+1) and ok(x+2, x+1) for x in sequence)
            assert ok(1, 2) if c == 1 else ok(1, -1) and ok(1, 0)
            for u, v in product(range(M), repeat=2):
                walk = [0, v, 0, 1, -1, 1, -1, 0, u, 0]
                for i, (a, b) in enumerate(zip(walk, walk[1:])):
                    assert ok(b, a) if i%2 else ok(a, b)
                left = Counter(x%M for x in walk[::2])
                right = Counter((x-1)%M for x in walk[1::2])
                left[u] -= 1
                right[(v-1)%M] -= 1
                assert +left == +right == Counter({0:2, M-1:2})
                count += 1
    print('Splices checked, all three forms:', count)


if __name__ == '__main__':
    example()
    projections()
    splices()
