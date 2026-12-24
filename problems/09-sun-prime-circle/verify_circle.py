"""Check the finite-prime avoidance theorem directly on the output circles."""

from collections.abc import Iterable, Sequence
from math import prod


def verify_circle(n: int, odd_primes: Iterable[int], circle: Sequence[int]) -> None:
    """Raise ValueError on an invalid certificate, allowing any cyclic rotation."""
    if n < 3 or len(circle) != n:
        raise ValueError("a circle must contain exactly n entries, with n >= 3")
    if any(type(a) is not int for a in circle) or set(circle) != set(range(1, n + 1)):
        raise ValueError("the circle is not a permutation of 1 through n")

    primes = tuple(odd_primes)
    same_parity_edges = []
    for i, a in enumerate(circle):
        b = circle[(i + 1) % n]
        value = a * b - 1
        if value <= 1:
            raise ValueError(f"edge ({a}, {b}) has value {value}")
        for p in primes:
            if value % p == 0:
                raise ValueError(f"{p} divides {value} on edge ({a}, {b})")
        if a % 2 == b % 2:
            same_parity_edges.append((min(a, b), max(a, b)))

    expected = [(1, 3)] if n % 2 else []
    if same_parity_edges != expected:
        raise ValueError(f"same-parity edges are {same_parity_edges}, expected {expected}")


def check_verifier() -> None:
    # In the odd example the unique exceptional edge closes the circle.
    verify_circle(6, (), [1, 4, 3, 2, 5, 6])
    verify_circle(7, (11, 13), [1, 6, 7, 4, 5, 2, 3])
    # The hand-checkable n=13 example in the note, below the sufficient bound.
    verify_circle(13, (3, 5), [1, 3, 4, 5, 10, 11, 12, 7, 2, 9, 6, 13, 8])
    invalid = [
        (6, (), [1, 4, 3, 2, 5], "exactly n"),
        (6, (), [1, 4, 3, 2, 5, 4], "permutation"),
        (6, (), [1, 4, 3, 2, 5, 8], "permutation"),
        (6, (), [1, 4, 3, 6, 5, 2], "edge (2, 1) has value 1"),
        (6, (), [1, 3, 2, 4, 5, 6], "same-parity"),
        (7, (), [1, 6, 3, 5, 2, 7, 4], "same-parity"),
        (7, (), [1, 3, 2, 4, 5, 7, 6], "same-parity"),
        # Only the closing edge is divisible by the second supplied prime.
        (8, (13, 7), [1, 4, 3, 2, 5, 6, 7, 8], "7 divides 7 on edge (8, 1)"),
    ]
    for n, primes, circle, reason in invalid:
        try:
            verify_circle(n, primes, circle)
        except ValueError as error:
            if reason not in str(error):
                raise AssertionError(f"expected {reason!r}, got {error!r}") from error
        else:
            raise AssertionError(f"accepted an invalid certificate: {circle}")


def main() -> None:
    from construct_circle import construct_circle

    check_verifier()
    verified = 0
    for primes in ((), (3,), (5,), (7,), (3, 5), (3, 7), (5, 7), (3, 5, 7), (3, 5, 11)):
        modulus = prod(primes)
        bound = max(6, 4 * modulus)
        # One complete set of residues modulo 2M, plus both parities farther out.
        cases = [*range(bound, bound + 2 * modulus), 2 * bound, 2 * bound + 1]
        for n in cases:
            # Supply the finite set out of order, with repeats, as a single-pass iterable.
            circle = construct_circle(n, iter(primes[::-1] + primes))
            verify_circle(n, primes, circle)
            if circle[0] != 1:
                raise AssertionError(f"constructor did not start at 1 for n={n}")
        verified += len(cases)
        print(f"M={modulus}: verified n={cases[0]}..{cases[-3]}, {cases[-2]}, {cases[-1]}")

    large_n = 217_801
    primes = (3, 5, 11)
    verify_circle(large_n, primes, construct_circle(large_n, primes))
    print(f"M={prod(primes)}: verified n={large_n}")
    print(f"Verified {verified + 1} constructed circles.")


if __name__ == "__main__":
    main()
