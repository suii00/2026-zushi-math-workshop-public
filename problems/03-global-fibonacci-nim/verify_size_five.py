"""Reproduce the finite checks for the size-five classification."""

from math import inf

from verify_cancellation import check_direct_outcomes, check_threshold, threshold, wins


def zeckendorf_first_two(maximum):
    fibonacci = [1, 2]
    while fibonacci[-1] < maximum:
        fibonacci.append(fibonacci[-1] + fibonacci[-2])

    yield inf, inf
    for number in range(1, maximum + 1):
        remainder = number
        smallest, second = inf, inf
        for term in reversed(fibonacci):
            if term <= remainder:
                smallest, second = term, smallest
                remainder -= term
                if remainder == 0:
                    break
        yield smallest, second


def check_losing(heaps, limit, direct):
    if threshold(tuple(sorted(heaps))) <= limit:
        raise AssertionError(f"{heaps} at limit {limit}: expected a losing position")
    if direct and wins(*heaps, limit):
        raise AssertionError(f"{heaps} at limit {limit}: direct solver disagrees")


def main():
    maximum = 1500
    direct_maximum = 60
    smaller_limit = [0, 0]
    auxiliary_checks = 0
    direct_checks = 0
    # Fixed piles, shift of the variable pile, initial limit, and minimum z_1(m).
    auxiliaries = (
        (4, 5, 7, 2, 13),
        (3, 5, 3, 4, 8),
        (4, 5, 4, 2, 8),
        (2, 5, 2, 4, 8),
        (3, 5, 6, 2, 13),
        (2, 3, 7, 4, 13),
        (1, 5, 1, 4, 8),
        (1, 3, 6, 4, 13),
    )

    for n, (least, second) in enumerate(zeckendorf_first_two(maximum)):
        direct = n <= direct_maximum
        expected = least
        if (least, second) == (2, 5):
            expected = 1
            smaller_limit[0] += 1
            check_losing((4, 5, n), 2, direct)
        elif least == 3:
            expected = 2
            smaller_limit[1] += 1
            check_losing((3, 5, n), 4, direct)
        elif (least, second) == (1, 3):
            check_losing((4, 5, n), 2, direct)

        check_threshold((5, 5, n), expected)
        if direct:
            direct_checks += check_direct_outcomes((5, 5, n), expected)

        for left, right, shift, limit, minimum in auxiliaries:
            if least >= minimum:
                check_losing((left, right, n + shift), limit, direct)
                auxiliary_checks += 1
        if least >= 8:
            check_threshold((1, 2, n + 4), least)
            if direct:
                direct_checks += check_direct_outcomes((1, 2, n + 4), least)
            auxiliary_checks += 1

    print(f"Size-five thresholds verified for 0 <= n <= {maximum}.")
    print(f"Threshold drops: {smaller_limit[0]} of type (2, 5); "
          f"{smaller_limit[1]} with least summand 3.")
    print(f"Auxiliary positions verified: {auxiliary_checks}.")
    print(f"Independent threshold outcome checks: {direct_checks}, including no limit.")


if __name__ == "__main__":
    main()
