"""Read the checked differences of the eight phase seeds (Python 3.12)."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from re import fullmatch
import sys


def seeds():
    path = Path(__file__).with_name("eight.cpp")
    states = [set() for _ in range(8)]
    for line in path.read_text(encoding="utf8").splitlines():
        m = fullmatch(r"\s*\{(\d+),(\d+),(\d+)\},", line)
        if m:
            j, b, i = map(int, m.groups())
            assert 0 < j < 8 and 516 <= b <= 525 and 0 <= i < b
            states[j].symmetric_difference_update({(b, i)})
    return states


def main():
    states = seeds()
    mandatory = set()
    for j in range(4):
        pair = states[j] ^ states[j+4]
        assert len(pair) == 1
        b, i = next(iter(pair))
        print("pair", j, j+4, "height", b, "bit", i)
        mandatory |= pair
    assert mandatory == {(524, i) for i in (247, 182, 237)}
    by_pattern = defaultdict(list)
    for j, state in enumerate(states):
        by_pattern[frozenset(state & mandatory)].append(j)
        u = int((516, 104) in state)
        v = int((518, 101) in state)
        adjust = int((522, 32) in state)
        assert adjust == u*(1-v)
        w = (len(state & mandatory) + adjust) % 2
        assert u + 2*v + 4*w == j
    print("classes", sorted(by_pattern.values()))
    same = [(i, j) for i, j in combinations(range(8), 2)
            if all(b != 524 for b, k in states[i] ^ states[j])]
    assert same == [(3, 5)]
    print("height 524 identical", same)

    # Independently minimise over all different nonconstant columns.
    columns = {tuple(place in state for state in states)
               for place in set.union(*states)}
    def size(available, goal):
        for n in range(1, len(available)+1):
            for use in combinations(available, n):
                rows = list(zip(*use))
                if all(rows[i] != rows[j] or goal[i] == goal[j]
                       for i, j in combinations(range(8), 2)):
                    return n
        raise AssertionError("indistinguishable phases")
    result = (size(columns, [j >> 2 for j in range(8)]), size(columns, range(8)))
    assert result == (4, 5)
    print("columns", len(columns), "minimum high bit and phase", *result)

    # At rows after the start, the C++ replay reports one mask per
    # distinct nonconstant column, stopping at height 524.
    output = Path(sys.argv[1]).read_text(encoding="utf8").splitlines()
    assert output[-1] == "lower period verified and phases connected"
    answers = {}
    for line in output:
        if not line.startswith("columns "):
            continue
        r, *values = map(int, line.split()[1:])
        assert all(0 < value < 256 and not value & 1 for value in values)
        local = {tuple(bool(mask >> i & 1) for i in range(8)) for mask in values}
        if r == 0:
            assert local == {tuple(place in state for state in states)
                             for place in set.union(*states) if place[0] <= 524}
        answers[r] = size(local, range(8))
        print("offset", r, "patterns", len(local), "minimum", answers[r])
    assert answers == {0: 5, 11: 6, 2469: 4, 16311: 7, 205479: 3}


if __name__ == "__main__":
    main()
