"""CN(6,2) with five or six between the heights. Python 3.12, no packages."""

from functools import cache
from itertools import product
import sys

CAP = 66
W = CAP + 3
START = 4643
PERIOD = 1536
END = START + PERIOD
EMPTY = (0,) * 8
SWAP = (0, 2, 1, 3, 4, 6, 5, 7)  # interchange a and c


def complete(up, left):
    """Each entry is a bit set of b. Answer: a singleton or the empty set."""
    result = []
    for m in range(8):
        bad = up[m] | left[m]
        if m & 1:  # take a and optionally reduce b or v
            bad |= -result[m-1] | left[m-1]
        if m & 2:  # take c and optionally reduce b or u
            bad |= -result[m-2] | up[m-2]
        if m & 4:  # take e and optionally reduce u or v
            bad |= result[m-4] | up[m-4] | left[m-4]
        # Least missing b, since a larger b can move to it in the same mask.
        result.append((bad + 1) & ~bad & ((1 << (CAP + 1)) - 1))
    return result


def observation(q):
    # t: first b accessible by lowering b and optionally a or c
    # f: first b at mask 7 itself (-1 if there is none)
    choices = q[5] | q[6] | q[7]
    assert choices
    t = (choices & -choices).bit_length() - 1
    f = q[7].bit_length() - 1
    assert f in (-1, t)
    return t, f


def truncate(state, cap):
    return [[x & ((1 << (cap + 1)) - 1) for x in line]
            for line in state[:cap + 4]]


def rows():
    state = [EMPTY] * (W + 2)
    saved = {}
    table = {5: [], 6: []}
    for h in range(END + 1):
        left = [state[1][m] for m in SWAP]
        for d in range(W + 1):
            up = state[d + 1]
            q = complete(up, left)
            if h <= 9 and d <= 9:
                check_small(h, d, q)
            if d in table:
                table[d].append(observation(q))
            left = [x | y for x, y in zip(left, q)]
            state[d] = [x | y for x, y in zip(up, q)]
        if h == START:
            saved = {cap: truncate(state, cap) for cap in (42, 33)}
    for d, cap in [(5, 42), (6, 33)]:
        assert saved[cap] == truncate(state, cap)
        r = table[d]
        assert r[START] == r[END]
        assert max(t for t, f in r[START:END]) == cap
        assert max(f for t, f in r[START:END]) == cap
        print('gap', d, 'cutoff', cap, 'exceptions',
              [(h, t, f) for h, (t, f) in enumerate(r) if t > cap])
    return table


@cache
def literal(position):
    """Ordinary moves, no width bound, completion algorithm or reflection."""
    for i in range(6):
        j = (i + 1) % 6
        for x, y in product(range(position[i]+1), range(position[j]+1)):
            if (x, y) == (position[i], position[j]):
                continue
            child = list(position)
            child[i], child[j] = x, y
            if literal(tuple(child)):
                return False
    return True


def check_small(h, d, q):
    for m, values in enumerate(q):
        for b in range(13):
            p = (m & 1, b, (m >> 1) & 1, h, m >> 2, h+d)
            assert literal(p) == bool(values & (1 << b))


def check(d, data, start, peak, at):
    values = [f for t, f in data]
    assert max(values) == peak == values[at]
    assert max(t for t, f in data) == peak
    assert values[start - 1] != values[start - 1 + 256]
    assert any(values[h] != values[h+128] for h in range(start, start + 128))
    for h, f in enumerate(values):
        absent = (h in (0, 7, 9, 10, 15, 30) if d == 5 else
                  (h % 8 in (3, 5, 7)) != (h in (0, 5, 9, 13, 44, 46)))
        assert (f == -1) == absent
        if h >= start:
            assert f == values[start + (h - start) % 256]
    print('gap', d, 'start', start, 'period 256 max', peak, 'at', at)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    data = rows()
    check(5, data[5], 4290, 66, 2241)
    check(6, data[6], 1826, 40, 1313)
    if sys.argv[1:] == ['--table']:
        print('h d5 d6')
        for h in range(4290 + 256):
            print(h, data[5][h][1], data[6][h][1])
