"""Finite certificate for the root/neighbor score bounds on height-two branches.

For independence number A >= 30 the inequalities a >= 3A/4 - 3/2 and
b >= 3A/4 - 5/4 give 3a - 2A >= 3 and 3b - 2A >= 3.
"""

from collections import defaultdict
from functools import lru_cache


def partitions(total, minimum=1):
    if total == 0:
        yield ()
        return
    for part in range(minimum, total + 1):
        for remainder in partitions(total - part, part):
            yield (part,) + remainder


@lru_cache(None)
def root_score(direct, stars):
    """Guaranteed final pegs from a root hole, maximizing over the spare star."""
    count = len(stars)
    leaves = sum(stars)
    singleton_stars = stars.count(1)
    if count % 2 == 0:
        # Each pair has one donor. Only a donor with >= 2 leaves costs a peg.
        lost = max(0, count // 2 - singleton_stars)
        return direct + leaves - lost

    possible = []
    for k in set(stars):
        other_singletons = singleton_stars - (k == 1)
        lost = max(0, (count - 1) // 2 - other_singletons)
        if direct:
            possible.append(direct - 1 + leaves - k - lost + max(1, k - 1))
        else:
            # Landing at the root costs one extra jump exactly when a
            # one-leaf donor of a previously processed pair retained its center.
            possible.append(leaves - lost - (other_singletons > 0))
    return max(possible)


def neighbor_score(direct, stars):
    """Guaranteed pegs after choosing the best star to detach through the root."""
    if not stars:
        return max(1, direct - 1)
    if len(stars) + direct == 1:
        return stars[0] + 1
    return max(k + root_score(direct, stars[:i] + stars[i + 1:])
               for i, k in enumerate(stars))


def cases(max_alpha=29):
    for alpha in range(1, max_alpha + 1):
        for direct in range(alpha + 1):
            for stars in partitions(alpha - max(direct, 1)):
                if direct or stars:
                    a = root_score(direct, stars)
                    b = neighbor_score(direct, stars)
                    yield direct, stars, alpha, a, b


def main():
    negative = defaultdict(list)
    low_sum_direct = set()
    count = 0
    for direct, stars, alpha, a, b in cases():
        count += 1
        assert 4 * a >= 3 * alpha - 6 and 4 * b >= 3 * alpha - 5
        x, y = 3 * a - 2 * alpha, 3 * b - 2 * alpha
        if min(x, y) < 0:
            negative[x, y].append((direct, stars))
        if direct and x + y <= 2:
            low_sum_direct.add((direct, stars))
    assert count == 104784
    assert {key: len(value) for key, value in negative.items()} == {
        (-3, 3): 1, (-2, 1): 1, (-2, 4): 3, (-1, 2): 4, (-1, 5): 6, (2, -1): 3,
    }
    assert negative[-2, 1] == [(0, (1, 1, 1))]
    assert negative[-3, 3] == [(1, (2,))]
    assert low_sum_direct == {
        (1, ()), (1, (1,)), (2, ()), (1, (2,)), (1, (3,)),
        (2, (2,)), (1, (2, 2)), (1, (2, 2, 2)),
    }
    for score, shapes in sorted(negative.items()):
        print(f"{score}: {shapes}")
    print(f"Checked {count} branch shapes with independence number <= 29.")


if __name__ == "__main__":
    main()
