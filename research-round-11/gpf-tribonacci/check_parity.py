#!/usr/bin/env python3
"""Replay the parity-entry census and the longer GPF-Tribonacci witness."""

import json
from collections import Counter
from itertools import product


PRIME_BOUND = 1_000
WITNESS = (22_907, 109_073, 2)
SIEVE_LIMIT = 2**18


def largest_prime_factors(limit):
    factors = [0] * (limit + 1)
    for prime in range(2, limit + 1):
        if factors[prime] == 0:
            for multiple in range(prime, limit + 1, prime):
                factors[multiple] = prime
    return factors


def orbit_to_odd(seed, factors):
    terms = list(seed)
    seen = set()
    while 2 in terms[-3:]:
        state = tuple(terms[-3:])
        if state in seen:
            raise AssertionError(f"found a cycle containing 2 from {seed}")
        seen.add(state)
        total = sum(state)
        if total >= len(factors):
            raise ValueError(f"increase SIEVE_LIMIT to cover {total}")
        terms.append(factors[total])
    return terms


def main():
    factors = largest_prime_factors(SIEVE_LIMIT)
    primes = [prime for prime in range(2, PRIME_BOUND + 1) if factors[prime] == prime]
    counts = Counter()
    longest_seed = None
    longest_steps = -1
    for first, second in product(primes, repeat=2):
        seeds = [(2, first, second)]
        if first != 2:
            seeds.append((first, 2, second))
            if second != 2:
                seeds.append((first, second, 2))
        for seed in seeds:
            steps = len(orbit_to_odd(seed, factors)) - 3
            counts[steps] += 1
            if steps > longest_steps or (steps == longest_steps and seed < longest_seed):
                longest_steps = steps
                longest_seed = seed

    assert sum(counts.values()) == len(primes)**3 - (len(primes) - 1)**3
    assert all(factors[prime] == prime for prime in WITNESS)
    witness_terms = orbit_to_odd(WITNESS, factors)
    print(json.dumps({
        "prime_bound": PRIME_BOUND,
        "tested_seeds": sum(counts.values()),
        "steps_histogram": dict(sorted(counts.items())),
        "longest_steps": longest_steps,
        "longest_seed": longest_seed,
        "witness_steps": len(witness_terms) - 3,
        "witness_terms": witness_terms,
    }))


if __name__ == "__main__":
    main()
