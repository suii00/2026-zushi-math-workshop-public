"""Construct a circle whose adjacent products minus one pass a finite sieve."""

import argparse
import json
from collections import Counter
from math import gcd, isqrt, prod
from typing import Iterable


def _matching_multiplier(primes, modulus):
    """Choose c modulo M which is a quadratic nonresidue at every prime."""
    multiplier = 0
    for p in primes:
        nonresidue = next(
            a for a in range(2, p) if pow(a, (p - 1) // 2, p) == p - 1
        )
        cofactor = modulus // p
        multiplier += nonresidue * cofactor * pow(cofactor, -1, p)
    return multiplier % modulus


def _inverse_or_zero(a, modulus):
    """Invert each nonzero prime coordinate modulo squarefree M, keeping zeros."""
    zero_part = gcd(a, modulus)
    unit_part = modulus // zero_part
    if unit_part == 1:
        return 0
    return zero_part * pow(a * zero_part, -1, unit_part)


def _euler_circle(arcs):
    """Consume the balanced directed multigraph and return its cyclic vertex list."""
    stack = [0]
    circuit = []
    while stack:
        outgoing = arcs[stack[-1]]
        if outgoing:
            neighbor, count = outgoing.popitem()
            if count > 1:
                outgoing[neighbor] = count - 1
            stack.append(neighbor)
        else:
            circuit.append(stack.pop())
    circuit.pop()  # First and last vertices coincide.
    circuit.reverse()
    return circuit


def _insert_one(circle, modulus):
    """Use the reserved edge between the classes of 3 and I(2)."""
    three_index = circle.index(3)
    target_even = _inverse_or_zero(2, modulus)
    for i, a in enumerate(circle):
        j = (i + 1) % len(circle)
        odd_index, even_index = (i, j) if a % 2 else (j, i)
        odd, even = circle[odd_index], circle[even_index]
        if odd % modulus != 3 % modulus or even % modulus != target_even:
            continue
        if even == 2:
            other = circle.index(2 + 2 * modulus)
            circle[even_index], circle[other] = circle[other], 2
        circle[three_index], circle[odd_index] = circle[odd_index], 3
        circle.insert(i + 1, 1)
        return
    raise AssertionError("missing reserved edge for insertion of 1")


def _separate_one_and_two(circle, modulus):
    n = len(circle)
    one, two = circle.index(1), circle.index(2)
    if (one - two) % n not in (1, n - 1):
        return
    # Two slots of each residue class cannot have all four cross edges in
    # a single cycle of length > 4. Place the labels in a nonadjacent pair.
    odd_slots = (one, circle.index(1 + 2 * modulus))
    even_slots = (two, circle.index(2 + 2 * modulus))
    i, j = next(
        (i, j) for i in odd_slots for j in even_slots if (i - j) % n not in (1, n - 1)
    )
    circle[one], circle[i] = circle[i], 1
    circle[two], circle[j] = circle[j], 2


def construct_circle(n: int, odd_primes: Iterable[int]) -> list[int]:
    """Return a permutation starting at 1, for n >= max(6, 4 * M).

    M is the product of the distinct supplied odd primes. Every adjacent
    product minus one is > 1 and coprime to M. The circle alternates parity,
    except for a single 1--3 edge if n is odd.
    """
    primes = sorted(set(odd_primes))
    for p in primes:
        if not isinstance(p, int) or p < 3 or p % 2 == 0 or any(
            p % d == 0 for d in range(3, isqrt(p) + 1, 2)
        ):
            raise ValueError(f"expected an odd prime, got {p}")
    modulus = prod(primes)
    lower_bound = max(6, 4 * modulus)
    if n < lower_bound:
        raise ValueError(f"the construction requires n >= {lower_bound}")

    copies, extras = divmod(n // 2, modulus)
    multiplier = _matching_multiplier(primes, modulus)
    inverse_multiplier = pow(multiplier, -1, modulus)
    # Odd residues occupy 0..M-1, even residues occupy M..2M-1.
    arcs = [Counter() for _ in range(2 * modulus)]
    for odd in range(modulus):
        # L_x -> R_{I(x+1)} -> L_{x+2} is one spanning cycle since M is odd.
        middle = modulus + _inverse_or_zero(odd + 1, modulus)
        arcs[odd][middle] += 1
        arcs[middle][(odd + 2) % modulus] += 1
        even = modulus + multiplier * odd % modulus
        arcs[odd][even] += copies - 1
        arcs[even][odd] += copies - 1

    # For odd n, reserve 1 for insertion. Each side now contains n//2 labels.
    first_odd = 3 if n % 2 else 1
    for i in range(extras):
        odd = (first_odd + 2 * i) % modulus
        residue = (2 + 2 * i) % modulus
        even = modulus + residue
        pivot_residue = _inverse_or_zero(residue, modulus)
        pivot_odd = inverse_multiplier * pivot_residue % modulus
        pivot_even = modulus + pivot_residue
        # Replace one unused baseline pair by two pairs, giving precisely
        # the two surplus classes one extra visit. The pivots are distinct.
        for source, target in ((pivot_odd, pivot_even), (pivot_even, pivot_odd)):
            arcs[source][target] -= 1
            if arcs[source][target] == 0:
                del arcs[source][target]
        arcs[odd][pivot_even] += 1
        arcs[pivot_even][odd] += 1
        arcs[pivot_odd][even] += 1
        arcs[even][pivot_odd] += 1

    # Assign the labels in each residue class to its successive visits.
    next_label = [0] * (2 * modulus)
    for i in range(modulus):
        odd = first_odd + 2 * i
        even = 2 + 2 * i
        next_label[odd % modulus] = odd
        next_label[modulus + even % modulus] = even
    circle = _euler_circle(arcs)
    for i, vertex in enumerate(circle):
        circle[i] = next_label[vertex]
        next_label[vertex] += 2 * modulus

    if n % 2:
        _insert_one(circle, modulus)
    else:
        _separate_one_and_two(circle, modulus)

    one = circle.index(1)
    return circle[one:] + circle[:one]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="length of the circle")
    parser.add_argument("odd_primes", type=int, nargs="*", help="odd primes to exclude")
    args = parser.parse_args()
    try:
        circle = construct_circle(args.n, args.odd_primes)
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps(circle))


if __name__ == "__main__":
    main()
