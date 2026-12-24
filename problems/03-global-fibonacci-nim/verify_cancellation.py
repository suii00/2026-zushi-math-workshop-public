"""Reproduce the finite checks for equal-pile cancellation."""

from functools import lru_cache
from math import inf


@lru_cache(maxsize=None)
def threshold(heaps):
    """Return the least legal removal that leaves the opponent losing."""
    for removal in range(1, max(heaps) + 1):
        for index, heap in enumerate(heaps):
            if removal > heap:
                continue
            next_heaps = list(heaps)
            next_heaps[index] -= removal
            if threshold(tuple(sorted(next_heaps))) > 2 * removal:
                return removal
    return inf


@lru_cache(maxsize=None)
def wins(first, second, third, limit):
    """Solve the game directly, keeping the current limit in the state."""
    for removal in range(1, min(first, limit) + 1):
        if not wins(first - removal, second, third, 2 * removal):
            return True
    for removal in range(1, min(second, limit) + 1):
        if not wins(first, second - removal, third, 2 * removal):
            return True
    for removal in range(1, min(third, limit) + 1):
        if not wins(first, second, third - removal, 2 * removal):
            return True
    return False


def zeckendorf_minima(maximum):
    fibonacci = [1, 2]
    while fibonacci[-1] < maximum:
        fibonacci.append(fibonacci[-1] + fibonacci[-2])

    minima = [inf]
    for number in range(1, maximum + 1):
        remainder = number
        for term in reversed(fibonacci):
            if term <= remainder:
                remainder -= term
                if remainder == 0:
                    minima.append(term)
                    break
    return minima


def check_threshold(heaps, expected):
    actual = threshold(tuple(sorted(heaps)))
    if actual != expected:
        raise AssertionError(f"{heaps}: threshold {actual}, expected {expected}")


def check_direct_outcomes(heaps, expected):
    # The unrestricted first move has exactly the options at limit max(heaps).
    maximum = max(heaps)
    for limit in range(1, maximum + 2):
        actual = wins(*heaps, limit)
        if actual != (limit >= expected):
            raise AssertionError(
                f"{heaps} at limit {limit}: direct outcome disagrees with {expected}"
            )
    if wins(*heaps, inf) != (expected < inf):
        raise AssertionError(f"{heaps}: incorrect unrestricted outcome")
    return maximum + 2


def main():
    maximum = 1200
    direct_maximum = 60
    minima = zeckendorf_minima(maximum)
    exceptions = 0
    direct_checks = 0
    shifted_checks = 0

    for n, least in enumerate(minima):
        check_threshold((0, 0, n), least)
        for size in (2, 3, 4):
            expected = 1 if (size, least) == (3, 2) else least
            heaps = (size, size, n)
            check_threshold(heaps, expected)
            if n <= direct_maximum:
                direct_checks += check_direct_outcomes(heaps, expected)
        if least == 2:
            exceptions += 1
            after_removal = tuple(sorted((2, 3, n)))
            if threshold(after_removal) <= 2:
                raise AssertionError(f"{n}: removing one from a size-3 pile fails")
            if n <= direct_maximum and wins(2, 3, n, 2):
                raise AssertionError(f"{n}: direct recursion rejects the exception move")

        for heaps, lower_bound in (((2, 4, n + 1), 8), ((1, 4, n + 2), 13)):
            if least >= lower_bound:
                shifted_checks += 1
                check_threshold(heaps, least)
                if n <= direct_maximum:
                    direct_checks += check_direct_outcomes(heaps, least)

    print(f"Equal pairs of sizes 2, 3, and 4 checked for 0 <= n <= {maximum}.")
    print(f"Size-3 exceptions: {exceptions}; removing one wins in every case.")
    print(f"Shifted thresholds checked: {shifted_checks}.")
    print(f"Independent direct outcome checks: {direct_checks} (including no limit).")


if __name__ == "__main__":
    main()
