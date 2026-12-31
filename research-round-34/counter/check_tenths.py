"""Verify both constructions on disjoint triangles and outside representatives."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random

from check_third import graph, vertices


STAT = Counter()


def play(q, r, old, hood, initial=None):
    t, n, u = 3 * q, 3 * q + r, q + old
    full = (1 << n) - 1
    triangles = (1 << t) - 1
    reps = full ^ triangles
    free = reps if initial is None else initial
    assert not (free & ~reps)
    groups = [7 << (3 * i) for i in range(q)]
    black = graph(n, (edge for g in groups for edge in combinations(vertices(g), 2)))
    assert len(hood) == n + old
    row = list(black) + hood
    for w, near in enumerate(hood):
        assert 0 <= near <= full and (near & triangles).bit_count() <= 1
        assert near >> w & 1 if w < n else not (near & free)
        for v in vertices(near):
            row[v] |= 1 << (n + w)
    white = [row[v] >> n for v in range(n)]

    def replay(start, moves):
        for a, b, c in moves:
            assert len({a, b, c}) == 3 and row[a] >> b & 1 and row[b] >> c & 1
            assert start >> a & 1 and start >> b & 1 and not (start >> c & 1)
            start ^= (1 << a) | (1 << b) | (1 << c)
            STAT["moves"] += 1
        assert all(not (row[v] & start) for v in vertices(start))
        return start.bit_count()

    # Each witness is (a,b,x,w,y) with y=-1 in the one-representative case.
    def choices(g, h, pool):
        for a in vertices(g):
            for b in vertices(h & ~(1 << a)):
                for x in vertices(hood[a] & pool):
                    for w in vertices(white[x] & white[b]):
                        yield (a, b, x, w, -1)
                    for y in vertices(hood[b] & pool & ~(1 << x)):
                        for w in vertices(white[x] & white[y] & ~((1 << a) | (1 << b))):
                            yield (a, b, x, w, y)

    def support(witness):
        _, _, x, _, y = witness
        return (1 << x) | ((1 << y) if y >= 0 else 0)

    witnesses = {}
    for i in range(q):
        for j in range(i + 1, q):
            data = {}
            for a, b in [(i, j), (j, i)]:
                for p in choices(groups[a], groups[b], reps):
                    data.setdefault(support(p), p)
            witnesses[i, j] = sorted(data.items(), key=lambda item: item[0].bit_count())

    @cache
    def best(left, pool):
        if left.bit_count() < 2 or not pool:
            return ()
        i = next(vertices(left))
        rest = left ^ (1 << i)
        result = ()
        for j in vertices(rest):
            for used, p in witnesses[i, j]:
                if used & ~pool:
                    continue
                trial = (p,) + best(rest ^ (1 << j), pool ^ used)
                if len(trial) > len(result):
                    result = trial
                if len(result) == min(left.bit_count() // 2, pool.bit_count()):
                    return result
        return max(result, best(rest, pool), key=len)

    pairs = best((1 << q) - 1, reps)
    size = len(pairs)
    ordinary = {}
    unused = reps
    vacancies = {}
    plan = []
    for p in pairs:
        a, b, x, w, y = p
        i, j = a // 3, b // 3
        assert i != j and i not in ordinary and j not in ordinary
        ordinary[i] = a, x
        ordinary[j] = b, y
        assert not support(p) & ~unused
        unused ^= support(p)
        if y < 0:
            c, d = vertices(groups[j] ^ (1 << b))
            plan.extend([(c, b, n + w), (x, n + w, b), (d, b, c)])
            vacancies[x] = a
            STAT["one"] += 1
        else:
            c = next(vertices(groups[i] ^ (1 << a)))
            plan.extend([(c, a, n + a), (n + a, x, n + w), (y, n + w, x)])
            vacancies[y] = b
            STAT["two"] += 1
    others = [i for i in range(q) if i not in ordinary]
    for a in list(vacancies.values()) + [3 * i for i in others]:
        c = next(vertices(groups[a // 3] ^ (1 << a)))
        plan.append((c, a, n + a))

    # The black targets are the remaining tokens and the reserved vacancies.
    black_now = full
    for a, b, c in plan:
        black_now ^= (1 << a) | (1 << b) | (1 << c)
    active = black_now >> n
    black_now &= full
    goals = black_now | sum(1 << v for v in vacancies)
    assigned = {v: vacancies.get(v, v) for v in vertices(goals)}
    inverse = {w: v for v, w in assigned.items()}
    assert len(assigned) == len(inverse)
    assert all(hood[w] >> v & 1 for v, w in assigned.items())
    assert all(not (black[v] & goals) for v in vertices(goals))
    assert black_now.bit_count() == q + r - size
    assert (active & ~sum(1 << v for v in inverse)).bit_count() == q - 2 * size
    while True:
        bad = next((w for w in vertices(active) if hood[w] & black_now), None)
        if bad is None:
            break
        v = next(vertices(hood[bad] & black_now))
        if bad in inverse:
            dest = inverse[bad]
            plan.append((v, n + bad, dest))
            black_now |= 1 << dest
        else:
            dest = assigned[v]
            plan.append((n + bad, v, n + dest))
            active |= 1 << dest
        active ^= 1 << bad
        black_now ^= 1 << v
    assert replay(full, plan) >= r + size

    # Directed contacts and the extra groups in the first phase.
    domains = {}
    arrows = {i: set() for i in ordinary}
    for i in others:
        locations = 0
        for v in vertices(groups[i]):
            locations |= hood[v] & unused
        for j in domains:
            assert not (locations & domains[j])
            assert not any(h & locations and h & domains[j] for h in hood)
        domains[i] = locations
        for v in vertices(locations):
            for b in vertices(hood[v] & triangles & ~groups[i]):
                assert b // 3 in ordinary
                arrows[b // 3].add(i)
    promoted = set()
    for a, b, *_ in pairs:
        left, right = arrows[a // 3], arrows[b // 3]
        if left and right:
            assert len(left | right) == 1
            promoted |= left
    for i in sorted(promoted):
        ordinary[i] = 3 * i, -1
    STAT["promote"] += len(promoted)
    later = [i for i in others if i not in promoted]
    alert = {i for i, a in arrows.items() if a - promoted}
    assert len(ordinary) + len(alert) <= 3 * size

    # Plan all white transfers before choosing the surviving ordinary vertices.
    state = ((1 << old) - 1) << n
    start = triangles | free | (state << n)
    moves = []
    keep = {}

    def hits(v):
        return (white[v] & state).bit_count()

    def forward(w, first=-1):
        nonlocal free, state
        assert not state >> w & 1
        while hood[w] & free:
            x = first if first >= 0 and free >> first & 1 else next(vertices(hood[w] & free))
            first = -1
            moves.append((n + w, x, n + x))
            free ^= 1 << x
            w = x
        state |= 1 << w

    candidates = {}
    for i, (a, x) in ordinary.items():
        forward(a, x)
        candidates[i] = groups[i] ^ (1 << a)
    assert not (free & ~unused)
    assert state.bit_count() == u - q + len(ordinary)

    losses = 0
    for early in (True, False):
        while True:
            pick = None
            for i, pair in candidates.items():
                a, b = sorted(vertices(pair), key=hits)
                if hits(a) and (not early or i in alert or hits(a) >= 2):
                    pick = i, a
                    break
            if pick is None:
                break
            i, v = pick
            del candidates[i]
            keep[i] = v
            w = next(vertices(white[v] & state))
            moves.append((n + w, v, n + v))
            state ^= 1 << w
            losses += 1
            if early:
                forward(v)
                STAT["surrender"] += 1
            elif hood[v] & free:
                x = next(vertices(hood[v] & free))
                moves.append((x, n + v, v))
                free ^= 1 << x
                STAT["restore"] += 1
            else:
                state |= 1 << v
    saved = state
    initial_hits = {i: sum(hits(v) for v in vertices(groups[i])) for i in later}
    excluded = u - q + len(ordinary) - sum(initial_hits.values())
    assert all(min(hits(v) for v in vertices(pair)) == 0 for pair in candidates.values())

    # A transfer has length at most two, including the possible return.
    delayed = 0
    count = 0
    paid = 0
    early_area = sum(groups[i] for i in ordinary)

    def source(a):
        nonlocal free, state, delayed
        if not (hood[a] & free):
            state |= 1 << a
            return
        x = next(vertices(hood[a] & free))
        free ^= 1 << x
        moves.append((n + a, x, n + x))
        if hood[x] & free:
            z = next(vertices(hood[x] & free))
            moves.append((z, n + x, x))
            free ^= 1 << z
            STAT["outside"] += 1
        else:
            state |= 1 << x
            if hood[x] & early_area:
                delayed |= 1 << x

    for i in later:
        g = groups[i]
        h = initial_hits[i]
        assert sum(hits(v) for v in vertices(g)) == h
        before = delayed.bit_count()
        loss = 0
        p = next(choices(g, g, free), None)
        if h <= 1:
            a = max(vertices(g), key=hits)
            index = len(moves)
            source(a)
            v, c = sorted(vertices(g ^ (1 << a)), key=hits)
            assert not hits(v)
            moves.insert(index, (c, a, n + a))
        elif p is not None:
            a, b, x, w, y = p
            c = next(vertices(g ^ (1 << a) ^ (1 << b)))
            moves.extend([(c, a, n + a), (n + a, x, n + w)])
            if y < 0:
                moves.append((b, n + w, x))
                STAT["self_one"] += 1
            else:
                moves.extend([(n + w, y, n + b), (b, n + b, y)])
                STAT["self_two"] += 1
            free ^= support(p)
            loss = 1
        else:
            b, a, c = sorted(vertices(g), key=hits)
            moves.append((c, a, n + a))
            if hits(b):
                w = next(vertices(white[b] & saved))
                moves.append((n + w, b, n + b))
                state ^= 1 << w
                source(b)
                loss = 1
                STAT["double"] += 1
            source(a)
        d = delayed.bit_count() - before
        assert 6 * loss + d <= 2 * h + 2
        count += d
        paid += loss

    for i, pair in candidates.items():
        v = min((w for w in vertices(pair) if not (white[w] & saved)), key=hits)
        keep[i] = v
        if hits(v):
            assert i in alert
            x = next(vertices(white[v] & delayed))
            moves.append((v, n + x, x))
            losses += 1
            STAT["late"] += 1
            if not any(white[w] & saved for w in vertices(pair)):
                STAT["two_hits"] += 1
    leading = []
    for i, (a, _) in ordinary.items():
        c = next(vertices(groups[i] ^ (1 << a) ^ (1 << keep[i])))
        leading.append((c, a, n + a))
    assert 6 * losses <= 2 * (len(ordinary) + len(alert) + excluded) + count
    assert 3 * (losses + paid) <= u + 3 * size
    score = replay(start, leading + moves)
    assert score >= u + q - paid - losses and 3 * score >= 2 * u + 3 * q - 3 * size
    STAT["boards"] += 1


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for q, r, k in [(1, 2, 2), (2, 1, 2)]:
        STAT.clear()
        t = 3 * q
        private = [[(1 << j) | (a << t) for a in range(1 << r)] for j in range(t)]
        contacts = [0] + [1 << j for j in range(t)]
        other = [[c | (a << t) for c in contacts for a in range(1 << r) if a >> j & 1]
                 for j in range(r)]
        for hood in product(*private, *other, *([contacts] * k)):
            play(q, r, k, list(hood))
        print("all", q, r, k, STAT["boards"], STAT["moves"])
    STAT.clear()

    def example(q, r, key, links, old=()):
        h = [1 << i for i in range(3 * q + r)]
        for i, j in links:
            h[i] |= 1 << j
        before = STAT[key]
        play(q, r, len(old), h + [1 << j for j in old])
        assert STAT[key] > before

    # In the first two examples 0 and 3 share the first representative.
    # The remaining two contacts either point to both groups or to 1 and 2.
    example(3, 3, "promote", [(0, 9), (3, 9), (6, 10), (7, 11),
                               (10, 0), (11, 3)])
    example(3, 3, "two_hits", [(0, 9), (3, 9), (6, 10), (7, 11),
                                (10, 1), (11, 2)], (6, 7, 8))
    example(1, 2, "self_two", [(0, 3), (1, 4), (4, 3)], (1, 2))
    example(2, 2, "two", [(0, 6), (3, 7), (7, 6)])
    example(2, 2, "restore", [(0, 6), (3, 6), (1, 7)], (1, 2))
    rng = Random(31417)
    for q in range(1, 9):
        t = 3 * q
        for _ in range(250):
            k, r = rng.randrange(5 * q + 1), rng.randrange(12)
            rate = rng.randrange(2, 9)
            free = rng.randrange(1 << r) << t
            h = []
            for w in range(t + r + k):
                bit = (1 << w) if w < t + r else 0
                black = sum(1 << (t + i) for i in range(r) if rng.randrange(rate) == 0)
                if w >= t + r:
                    black &= ~free
                if w >= t and rng.randrange(5):
                    black |= 1 << rng.randrange(t)
                h.append(bit | black)
            play(q, r, k, h, free)
    keys = ["boards", "moves", "one", "two", "promote", "surrender", "restore",
            "outside", "self_one", "self_two", "double", "late", "two_hits"]
    assert all(STAT[k] for k in keys)
    print("sample", *(STAT[k] for k in keys))


if __name__ == "__main__":
    main()
