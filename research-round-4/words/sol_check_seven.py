"""Cross-check the seven-run bound by enumerating factors and endpoint pairs."""
from bisect import bisect_right
from collections import defaultdict
from itertools import accumulate, product
from random import Random

import seven_runs as candidate


def word(lengths, start=0):
    return "".join(str((start + i) % 2) * n for i, n in enumerate(lengths))


def is_square(s):
    h, odd = divmod(len(s), 2)
    return not odd and sorted(s[:h]) == sorted(s[h:])


def window_factors(lengths, start):
    """Construct each actual string before testing its two halves."""
    first, *interior, last = lengths
    k = len(lengths)
    for u, v in product(range(1, first + 1), range(1, last + 1)):
        trimmed = (u, *interior, v)
        s = word(trimmed, start)
        if not is_square(s):
            continue
        cut = bisect_right(tuple(accumulate(trimmed)), len(s) // 2)
        keep = 0 < cut < k - 1
        if k == 5 and interior[0] == interior[-1]:
            keep = abs(v - u) <= 2
        if k == 7 and keep and cut % 2 == 0:
            # Enumerate the permitted interval without using d, B or diagonal().
            baseline = len(s) // 2 - sum(trimmed[:cut])
            possible = range(v - u - 2 * baseline,
                             v - u + 2 * (trimmed[cut] - baseline), 2)
            center = min(possible, key=lambda x: abs(x - (v - u) % 2))
            keep = abs(v - u - center) <= 4
        yield s, keep


def audit(lengths):
    w = word(lengths)
    all_squares = {
        w[i:j] for i in range(len(w)) for j in range(i + 2, len(w) + 1, 2)
        if is_square(w[i:j])
    }
    covered = {s for s in all_squares if len(set(s)) == 1}
    groups = defaultdict(list)
    for k in range(3, 8):
        for i in range(8 - k):
            window = lengths[i:i + k]
            found = {s for s, keep in window_factors(window, i) if keep}
            count = candidate.short_window if k <= 5 else candidate.middle_count
            assert len(found) == count(window), (lengths, i, window, found)
            groups[k, i % 2, window[1:-1]].append(found)
    for windows in groups.values():
        chosen = max(windows, key=len)
        assert not covered.intersection(chosen)
        covered.update(chosen)
    actual_short = sum(s.count("01") + s.count("10") <= 4 for s in all_squares)
    assert covered <= all_squares
    assert sum(lengths) // 4 < len(covered) == candidate.bound(lengths)
    assert all_squares == {s.translate(str.maketrans("ab", "01"))
                           for s in candidate.literal(lengths)}
    return actual_short, len(covered), len(all_squares)


if __name__ == "__main__":
    grid = tuple(product(range(1, 4), repeat=7))
    rng = Random(20261126)
    random_cases = [tuple(rng.randint(1, 18) for _ in range(7)) for _ in range(120)]
    for case in (*grid, *random_cases):
        audit(case)
    witness = (25, 3, 31, 1, 2, 2, 28)
    assert audit((1,) * 7) == (2, 2, 2)
    assert audit(witness) == (21, 167, 398)
    print(f"{len(grid)} grid cases and {len(random_cases)} seeded random cases passed")
    print(witness, audit(witness))
