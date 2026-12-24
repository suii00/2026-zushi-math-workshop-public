"""Exclude 23 calls on 13 people, keeping just the first pair of items."""
from functools import cache


def value(s):
    j = s.bit_length() - 1
    return 8 * (j - 1) + s * (8 >> j)


# Each record gives the total size and whether the first pair is present.
types = [(s, p) for s in range(1, 14) for p in (0, 1) if 0 <= s - 2*p <= 11]
start = ((1, 0),)*11 + ((2, 1),)*2


def finals(state=(), budget=9):
    if len(state) == 13:
        yield state
        return
    for item in types:
        if state and item < state[-1]:
            continue
        left = budget - (13 - item[0])
        if left >= 0:
            yield from finals(state + (item,), left)


@cache
def possible(state, t):
    if t == 1:
        return state == start
    if sum(value(s) for s, _ in state) < 16*t:
        return False
    # A marked pair of size two is already an initial item at time 1.
    head = max((x for x in state if x[0] - x[1] >= 2), default=None)
    if head is None or state.count(head) < 2:
        return False
    rest = list(state)
    rest.remove(head)
    rest.remove(head)
    for a in types:
        b = (head[0] - a[0], head[1] - a[1])
        if a <= b and b in types and possible(tuple(sorted(rest + [a, b])), t-1):
            return True
    return False


if __name__ == "__main__":
    ends = list(finals())
    survivors = sum(possible(x, 23) for x in ends)
    print("terminal multisets", len(ends), "survivors", survivors)
    if survivors:
        raise AssertionError("inconclusive")
