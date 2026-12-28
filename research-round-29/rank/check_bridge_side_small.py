"""A direct shortest-path check of the new before/after insertion."""
from collections import Counter
from functools import cache
from itertools import permutations

from check_distance_small import boards, numbers


def opening(n, edges):
    near = [set() for _ in range(n)]
    for i, j in edges:
        near[i].add(j)
        near[j].add(i)
    jumps = [(1 << i | 1 << j, 1 << k)
             for j in range(n) for i, k in permutations(near[j], 2)]

    @cache
    def remain(s):
        return max((remain(s ^ a ^ b) for a, b in jumps if s & (a | b) == a),
                   default=s.bit_count())

    return remain((1 << n)-2)


def main():
    cases = Counter()
    for i in range(2, 6):
        for a in boards(i):
            alpha, _, d = numbers(i, a, 0)
            base = i-5*d
            first = numbers(i+1, a+[(0, i)], i)[2]
            second = numbers(i+2, a+[(0, i), (0, i+1)], i+1)[2]
            for j in range(1, min(5, 8-i)+1):
                for b in boards(j):
                    g = a+[(u+i, v+i) for u, v in b]+[(0, i)]
                    beta, _, _ = numbers(j, b, 0)
                    top, _, val = numbers(i+j, g, 0)
                    result = i+j-5*val
                    bound = base+j+5*(opening(j, b)-beta)+5*(alpha+beta-top)
                    assert result >= bound
                    if len(b) == j-1 and base >= 0 and 5*first <= i+1 and 5*second <= i+2:
                        assert result >= 0
                        cases["tree"] += 1
                    cases["all"] += 1
                    if result == bound:
                        cases["tight"] += 1
    print(sorted(cases.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    main()
