"""Wide arcs on cycles. Check all rotations with root fixed at zero."""
from collections import Counter
from itertools import combinations

from check_cactus_apex_small import direct


def checks():
    for n in range(12, 17):
        cycle = [(i, i+1) for i in range(n-1)] + [(0, n-1)]
        for k in range(3, 6):
            for marks in combinations(range(1, n), k):
                gaps = [v-u for u, v in zip(marks, marks[1:])]
                if min(gaps + [n+marks[0]-marks[-1]]) < 2:
                    continue
                biggest = max([marks[0], n-marks[-1], *gaps])
                if biggest < 8:
                    continue
                alpha, cost, _ = direct(n+1, cycle + [(i,n) for i in marks])
                if alpha == n//2+1:
                    assert 5*(cost+alpha-n-1) <= n+1
                    yield n, k, biggest


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    counts = Counter(checks())
    print(sorted(counts.items()))
    print("all", sum(counts.values()), "seven inner", sum(
        v for (_, _, gap), v in counts.items() if gap == 8))
