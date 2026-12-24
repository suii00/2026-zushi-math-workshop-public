"""Independent upper check by splitting one pair of maximal values per step."""
from functools import lru_cache
from itertools import groupby


def audit(n, calls):
    scale = 1 << (n.bit_length() - 1)
    # Sum the successive, non-increasing slopes, starting at zero for size 1.
    mass = [0, 0]
    for previous in range(1, n):
        mass.append(mass[-1] + scale // (1 << (previous.bit_length() - 1)))
    target = 2 * scale * calls
    finals = []

    @lru_cache(None)
    def split(sizes, steps):
        if not steps:
            return sizes[-1] == 1
        if sum(mass[s] for s in sizes) < 2 * scale * steps:
            return False
        high = sizes[-1]
        if high == 1 or sizes[-2] != high:
            return False
        for a in range(1, high // 2 + 1):
            before = tuple(sorted((*sizes[:-2], a, high - a)))
            if split(before, steps - 1):
                return True
        return False

    # Enumerate nonincreasing terminal values; once they equal n, they
    # contribute nothing to the loss budget. Each vector is generated once.
    def choose(fixed, ceiling, budget):
        count = n - len(fixed)
        if not count:
            if split(tuple(reversed(fixed)), calls):
                finals.append(fixed)
            return
        for x in range(ceiling, 0, -1):
            loss = mass[n] - mass[x]
            if count * loss > budget:
                break
            choose(fixed + (x,), x, budget - loss)

    choose((), n, n * mass[n] - target)
    return [tuple((x, len(list(g))) for x, g in groupby(s)) for s in finals]


if __name__ == "__main__":
    for n, target in [(17, 34), (21, 45), (23, 51), (27, 63), (35, 89)]:
        states = audit(n, target)
        if n == 17:
            assert set(states) == {((17, 14), (16, 2), (j, 1)) for j in (11, 12)}
        else:
            assert not states
        print(n, target, states, flush=True)
