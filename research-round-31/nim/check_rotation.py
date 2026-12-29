"""Periodic greedy matching by stable marriage on one period.

All offsets are signed differences from the current vertex to its partner.
A missing partner is denoted by None.  Python 3.12, standard library only.
"""
from collections import deque
from itertools import product
from math import gcd, lcm
from pathlib import Path
import sys


def prefs(masks):
    p = len(masks)
    choices = [set() for _ in masks]
    for i, mask in enumerate(masks):
        for d in range(mask.bit_length()):
            if mask >> d & 1:
                choices[i].add(d)
                choices[(i + d) % p].add(-d)
    return [sorted(row) for row in choices]


def invert(lst):
    p = len(lst)
    inv = [None] * p
    for i, d in enumerate(lst):
        if d is not None:
            j = (i + d) % p
            assert inv[j] is None
            inv[j] = -d
    return inv


def stable(rows, left):
    p = len(rows)
    right = invert(left)
    for i, row in enumerate(rows):
        if left[i] is not None and left[i] not in row:
            return False
        for d in row:
            if left[i] is not None and d >= left[i]:
                break
            mate = right[(i + d) % p]
            if mate is None or -d < mate:
                return False
    return True


def optimal(rows):
    p = len(rows)
    cursor = [0] * p
    right = [None] * p
    todo = deque(range(p))
    while todo:
        i = todo.popleft()
        while cursor[i] < len(rows[i]):
            d = rows[i][cursor[i]]
            cursor[i] += 1
            j = (i + d) % p
            if right[j] is None or -d < right[j]:
                if right[j] is not None:
                    todo.append((j + right[j]) % p)
                right[j] = -d
                break
    ans = invert(right)
    assert stable(rows, ans)
    return ans


def chain(rows):
    p = len(rows)
    first = optimal(rows)
    last = invert(first)
    seq = [first]
    while seq[-1] != last:
        old = seq[-1]
        right = invert(old)
        i = next(i for i in range(p) if old[i] != last[i])
        step = {}
        while i not in step:
            assert old[i] < last[i]
            for d in rows[i]:
                j = (i + d) % p
                if d > old[i] and (right[j] is None or -d < right[j]):
                    break
            else:
                raise AssertionError("missing successor")
            assert d <= last[i] and right[j] is not None
            k = (j + right[j]) % p
            step[i] = (d, k)
            i = k
        new = old.copy()
        while i in step:
            new[i], i = step.pop(i)
        assert stable(rows, new)
        seq.append(new)
    return seq


def rotation_order(rows, seq):
    # A phase c of cycle k contains the change at left row i in period
    # c + lshift[i]. Likewise for the right endpoint.
    p = len(rows)
    incidence = {}
    events, reverse, widths = {}, {}, []
    left = [[] for _ in rows]
    right = [[] for _ in rows]
    for k, (a, b) in enumerate(zip(seq, seq[1:])):
        inv = invert(a)
        x = next(i for i in range(p) if a[i] != b[i])
        initial = x
        while True:
            ls, i = divmod(x, p)
            assert a[i] < b[i]
            rs, j = divmod(x + b[i], p)
            y = x + b[i] + inv[j]
            assert y > x
            events[(i, a[i], b[i])] = k, ls
            reverse[(j, -b[i], inv[j])] = k, rs
            left[i].append((k, ls, b[i]))
            right[j].append((k, rs, -b[i]))
            x = y
            if x % p == initial:
                break
        w = (x - initial) // p
        assert w > 0
        widths.append(w)
    assert events.keys() == reverse.keys()
    ident = {}
    group = []
    for k, w in enumerate(widths):
        group.append(len(ident))
        for c in range(w):
            ident[k, c] = len(ident)

    def var(k, h):
        return ident[k, h % widths[k]]

    dual = [None] * len(ident)
    for e, (k, ls) in events.items():
        l, rs = reverse[e]
        assert widths[k] == widths[l]
        for h in range(widths[k]):
            a, b = var(k, h - ls), var(l, h - rs)
            assert dual[a] is None or dual[a] == b
            dual[a] = b
    assert all(dual[b] == a and a != b for a, b in enumerate(dual))
    reach = [1 << a for a in range(len(ident))]

    def imply(u, v, delta):
        k, s, _ = u
        l, t, _ = v
        if k == l and (delta + s - t) % widths[k] == 0:
            return
        key = k, l, (delta + s - t) % gcd(widths[k], widths[l])
        if key in incidence:
            return
        incidence[key] = True
        for h in range(lcm(widths[k], widths[l])):
            a, b = var(k, h - s), var(l, h + delta - t)
            reach[a] |= 1 << b

    for hist in left + right:
        for before, after in zip(hist, hist[1:]):
            imply(after, before, 0)
    first, last = seq[0], seq[-1]
    for i, row in enumerate(rows):
        for d in row:
            # L_i matched strictly later than i+d implies acceptance
            # of a partner no later than i by R_{i+d}.
            if first[i] is None or not first[i] <= d < last[i]:
                continue
            delta, j = divmod(i + d, p)
            if last[j] is None or last[j] <= -d:
                continue
            u = next(t for t in left[i] if t[2] > d)
            v = next(t for t in right[j] if t[2] <= -d)
            imply(u, v, delta)
    for a in range(len(ident)):
        for b, word in enumerate(reach):
            if word >> a & 1:
                reach[b] |= reach[a]
    for a in range(len(ident)):
        for b in range(len(ident)):
            assert (reach[a] >> b & 1) == (reach[dual[b]] >> dual[a] & 1)
            if a != b:
                assert not (reach[a] >> b & 1 and reach[b] >> a & 1)

    def free(a):
        b = dual[a]
        return not (reach[a] >> b & 1 or reach[b] >> a & 1)

    paired = [k for k, (a, w) in enumerate(zip(group, widths)) if a <= dual[a] < a + w]
    forced = max((widths[k] & -widths[k] for k in paired), default=1)
    live = [w for a, w in zip(group, widths) if free(a)]

    # Optional small-case verification. Enumerate the ideals after imposing
    # the complementary pairs. This enumeration is not part of either formula.
    shift = [var(k, c+1) for k, c in ident]
    full = (1 << len(ident)) - 1
    solutions = set()

    def extend(chosen, excluded):
        if chosen & excluded:
            return
        todo = full ^ (chosen | excluded)
        if not todo:
            solutions.add(chosen)
            return
        a = (todo & -todo).bit_length() - 1
        for b in (a, dual[a]):
            cone = reach[b]
            complement = sum(1 << dual[i] for i in range(len(ident)) if cone >> i & 1)
            extend(chosen | cone, excluded | complement)

    extend(0, 0)
    cycles = []
    while solutions:
        x = start = next(iter(solutions))
        length = 0
        while True:
            solutions.remove(x)
            length += 1
            x = sum(1 << shift[i] for i in range(len(shift)) if x >> i & 1)
            if x == start:
                break
        cycles.append(length)
    assert forced == min(cycles) == gcd(*cycles)
    assert lcm(*live) == lcm(*cycles)
    return forced, lcm(*live), widths, live, sorted(cycles)


def rotations(masks):
    rows = prefs(masks)
    return rotation_order(rows, chain(rows))


def direct(masks):
    # Enumerate all 2^B boundary states and their cycles.
    b = max(0, max(masks).bit_length() - 1)

    def advance(x):
        for mask in masks:
            if not (x & 1):
                available = mask & ~x
                x |= available & -available
            x >>= 1
        return x

    periods = []
    seen = set()
    for start in range(1 << b):
        x = start
        path = {}
        while x not in seen:
            seen.add(x)
            path[x] = len(path)
            x = advance(x)
        if x in path:
            periods.append(len(path) - path[x])
    return sorted(periods)


def small():
    count = 0
    for b, pmax in ((1, 6), (2, 5), (3, 3), (4, 2)):
        for p in range(1, pmax + 1):
            for masks in product(range(1 << (b + 1)), repeat=p):
                q, t, width, live, cycles = rotations(masks)
                assert sum(width) <= 2 * b
                periods = direct(masks)
                assert min(periods) == gcd(*periods) == q
                assert cycles == periods and t == lcm(*periods)
                count += 1
    assert direct([34, 32]) == rotations([34, 32])[-1] == [1, 1, 1, 2, 3, 3]
    print("small inputs", count)


def period(seq):
    n = len(seq)
    return next(k for k in range(1, n+1)
                if n % k == 0 and seq[k:] == seq[:-k])


def nim():
    # The eight-mask recurrence and legality test follow ThirdOrbit.md §3.
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]
                           / "research-round-26" / "simplicial"))
    import tail

    cap, start, interval = 42, 8192, 1536
    tail.CAP = cap
    state = [tail.EMPTY] * (cap + 6)
    layers = range(2, cap + 1)
    masks = {b: [] for b in layers}
    out = {b: [] for b in layers}
    for h in range(start + interval):
        if h == start:
            saved = state.copy()
        left = tuple(state[1][m] for m in tail.SWAP)
        for b in layers:
            masks[b].append(0)
            out[b].append(-1)
        for d in range(cap + 4):
            up = state[d + 1]
            values = tail.complete(up, left)
            if h >= start:
                denied = left[6] | up[5] | left[3] | up[3] | values[3]
                for b in range(max(2, d), cap + 1):
                    blocked = (denied & (1 << b) or
                               (values[5] | values[6]) & ((2 << b) - 1) or
                               values[7] & ((1 << b) - 1))
                    if not blocked:
                        masks[b][-1] |= 1 << d
                    if values[7] & (1 << b):
                        assert not blocked and out[b][-1] == -1
                        out[b][-1] = d
            left = tuple(a | v for a, v in zip(left, values))
            state[d] = tuple(a | v for a, v in zip(up, values))
    assert state == saved
    for b in layers:
        rows = masks[b][start:]
        p = period(rows)
        q, t, width, live, cycles = rotations(rows[:p])
        observed = lcm(period(out[b][start:]), p) // p
        assert observed % q == t % observed == 0
        if b == 35:
            # The displacement sums count even the rotations fixed by symmetry.
            seq = chain(prefs(rows[:p]))
            steps = [sum(j-i for i, j in zip(a, c) if i != j)
                     for a, c in zip(seq, seq[1:])]
            assert steps == [p*w for w in width]
            assert width.count(2) == 4 and live == [2, 2]
        if t != 1 or b in [2, 26]:
            print(b, p, observed, q, t, lcm(*width), live, cycles)


if __name__ == "__main__":
    small()
    nim()
