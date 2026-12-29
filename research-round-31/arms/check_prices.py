"""Problem 13. Check the five prices using exact distances and all legal moves."""

from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations, combinations_with_replacement, product
from math import ceil


def pairs(words):
    return [(int(i), int(j)) for i, j in words.split()]


ARMS = {
    'J': pairs('01'),
    'R': pairs('01 02 03 04 16 26 35 45'),
    'S': pairs('01 12 13 24'),
    'Y': [(i, j) for i in [0, 6] for j in range(1, 6)] + list(combinations(range(1, 5), 2)),
    'T': pairs('01 12 23 34 45 36'),
    'U': pairs('01 12 23 34 45 16'),
    'V': list(combinations(range(6), 2)),
    'W': pairs('01 12 23 34 41'),
}
PRICES = [Fraction(0), Fraction(1, 4), Fraction(1, 3), Fraction(2, 5), Fraction(1, 2)]


def join(word):
    ans = []
    start = 1
    for name in word:
        ans.append((0, start))
        ans.extend((i + start, j + start) for i, j in ARMS[name])
        start += 1 + max(max(edge) for edge in ARMS[name])
    return ans


def search(edges, t=None, cap=None):
    """Find F(t) locally, or a(cap) on a joined graph when t is None."""
    n = 1 + max(max(edge) for edge in edges)
    full = (1 << n) - 1
    nb = [set() for _ in range(n)]
    checks = []
    for i, j in edges:
        nb[i].add(j)
        nb[j].add(i)
        checks.append(1 << i | 1 << j)
    # Each triple records two input and one output bit plus a crossing flag.
    jumps = [(1 << i | 1 << j, 1 << k, int(j == 0 and cap is not None))
             for j in range(n) for i in nb[j] for k in nb[j] if i != k]
    if t is None:
        # O,C,D,U,L
        o, c, d, u, l = 1, 0, 0, 2, 0
        potential = 0
    else:
        a, b = t.numerator, t.denominator
        o, c, d, u, l = b, -a, b + a, b, b
        potential = a
    dist = {(full, 0): 0}
    todo = [(0, full, 0)]
    best = 10**6

    def relax(target, move_cost, count):
        if cap is not None and count > cap:
            return
        weight = move_cost + potential * ((target & 1) - (state & 1))
        assert weight >= 0
        key = (target, count)
        if cost + weight < dist.get(key, best):
            dist[key] = cost + weight
            heappush(todo, (cost + weight, target, count))

    while todo:
        cost, state, used = heappop(todo)
        if cost >= best:
            break
        if cost != dist[state, used]:
            continue
        if all(state & e != e for e in checks):
            best = min(best, cost + potential * (1 - (state & 1)))
        relax(state ^ 1, d if state & 1 else c, used)
        if state & 1:
            for i in nb[0]:
                bit = 1 << i
                relax(state ^ 1 ^ bit, u if state & bit else l, used)
        for take, put, crossing in jumps:
            if state & take == take and state & put == 0:
                relax(state ^ take ^ put, o, used + crossing)
    assert best < 10**6
    return best if t is None else Fraction(best, t.denominator)


def plays():
    """Build explicit full-board plays for the three- and five-price examples."""
    for word, switched, goal in [('TTT', 2, 11), ('TTTTT', 3, 18), ('YTTT', 0, 14)]:
        edges = {frozenset(e) for e in join(word)}
        start = {0, *(v for e in edges for v in e)}
        state = start.copy()
        count = 0
        sources = iter(1 + 7*i for i, name in enumerate(word)
                       if name == 'T' and i >= switched)

        def jump(a, b, c):
            nonlocal count
            assert len({a, b, c}) == 3 and {a, b} in edges and {b, c} in edges
            assert a in state and b in state and c not in state
            state.difference_update({a, b})
            state.add(c)
            count += 1

        def finish(p):
            jump(p+2, p+1, p)
            jump(p+4, p+3, p+2)

        def receive(p):
            assert 0 in state and p not in state
            donor = next(sources, None)
            if donor is None:
                assert {0, p} in edges
                state.remove(0)  # L
                state.add(p)
            else:
                jump(donor, 0, p)
                finish(donor)

        for i, name in enumerate(word):
            p = 1 + 7*i
            if name == 'Y':
                for j in range(1, 6):
                    state.discard(0)  # D if necessary
                    jump(p+j, p, 0)
                    receive(p)
            elif i < switched:
                state.discard(0)
                jump(p+1, p, 0)
                receive(p)
                state.add(0)  # C
                jump(0, p, p+1)
                finish(p)
        state.discard(0)
        assert next(sources, None) is None and count == goal
        assert all(not e <= state for e in edges)
        print('play', word, len(start), count, len(state))


def extra(r, other3, y, v, weak, w, cap):
    s, c = v + weak, v + other3
    z = s - w
    u = 0 if cap is None else max(0, s - cap)
    b = max(0, u - v)
    return max(u, (z + u + b + 3) // 4, (z - r + b + 2) // 3,
               (2*z - 3*r - c + b + 4) // 5, (z - 2*r - c - y + 1) // 2)


def check_counts():
    """Compare (6) with exhaustive choices of rows in the finite table."""
    total = 0
    for data in product(range(4), repeat=6):
        r, other3, y, v, weak, w = data
        s = weak + v
        best = [s + 1] * (s + 1)
        for i, j, k, l, h in product(*(range(c + 1) for c in data[:5])):
            sends = s - l - h
            if sends <= w + 4*i + 3*j + 5*k + 2*l + h:
                best[sends] = min(best[sends], i+j+2*k+l+h)
        for cap in range(s + 1):
            assert extra(*data, cap) == min(best[:cap+1]), (data, cap)
            total += 1
    print('bounded counts', total)


def check_actual():
    rows = {arm: [search(edges, t) for t in PRICES] for arm, edges in ARMS.items()}
    for arm, values in rows.items():
        print(arm, *values)
    for ind, word in enumerate(['JJJJ', 'RS', 'SSSS', 'YTTT', 'TTTTT']):
        values = [sum(rows[i][j] - rows[i][0] for i in word) for j in range(5)]
        assert ceil(values[ind]) > ceil(max(values[:ind] + values[ind+1:]))
        print(word, *values)
    total = 0
    for size in (1, 2):
        for word in combinations_with_replacement(ARMS, size):
            base = sum(rows[name][0] for name in word)
            data = (word.count('R'), word.count('V'), word.count('Y'),
                    word.count('S') + word.count('U'), word.count('T'),
                    word.count('J') + 2 * word.count('W'))
            for cap in [None, *range(data[3] + data[4] + 1)]:
                actual = search(join(word), cap=cap)
                assert actual == base + extra(*data, cap), (word, cap, actual)
                if cap is None:
                    assert actual == ceil(max(map(sum, zip(*(rows[i] for i in word)))))
                total += 1
    print('joined graphs with caps', total)


if __name__ == '__main__':
    check_actual()
    plays()
    check_counts()
