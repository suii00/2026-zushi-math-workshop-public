"""Weighted contact balance for chains of arbitrary length."""
from itertools import combinations_with_replacement, permutations, product
from collections import defaultdict
from check_six_squares import board, replay


def rule_sets(h):
    """Charge each jump to the square of its middle point, root actions to square 0."""
    adj = board(h)
    rules = [set() for _ in range(h)]

    def charge(i, taken, filled, opening=False):
        a = 4*i

        def change(v):
            return int(v in filled) - int(v in taken)

        assert (taken | filled) <= {a-3, a, a+1, a+2, a+3, a+5}
        rules[i].add((change(a)+change(a+2), change(a+3),
                      change(a-3), change(a+1), change(a+5), opening))

    for y, row in enumerate(adj):
        for x, z in permutations(row, 2):
            charge(y//4, {x, y}, {z})
    charge(0, {1}, set(), True)  # D
    for z in adj[1]:
        charge(0, {1, z}, set(), True)  # U
        charge(0, {1}, {z})  # L
    return [tuple(sorted(g)) for g in rules]


def profiles(rules, first):
    # Rule entries: change of even count, c, previous b, own b, next b, possible first.
    by_price = defaultdict(list)
    for move in rules:
        by_price[2+sum(move[2:5])].append(move)
    if first:
        by_price[1].append((0, 0, 0, 1, 0, False))  # C
    assert min(by_price) == 0
    limit = 4 if first else 6
    paying = [x for w in by_price if w > 0 for x in by_price[w]]
    prices = {x: w for w in by_price for x in by_price[w]}
    zero = by_price[0]
    assert all(t[:2] == (1, 0) or first and t[:2] == (0, 0) for t in zero)
    best = {}
    for length in range(1, limit+1):
        for positive in combinations_with_replacement(paying, length):
            weight = sum(map(prices.get, positive))
            if weight > limit or not any(t[0] == -1 for t in positive):
                continue
            c = 1+sum(t[1] for t in positive)
            if not 0 <= c <= 1:
                continue
            er = 2+sum(t[0] for t in positive)
            # Free weight: jumps filling an even vertex, or U on the first bridge.
            # The first kind can raise er only to 2, the second occurs at most 11 times.
            for counts in product(*(range(3-er if t[0] else 12) for t in zero)):
                whole = positive + tuple(t for t,x in zip(zero, counts) for _ in range(x))
                e = 2+sum(t[0] for t in whole)
                if not 0 <= e <= 2 or (e and c):
                    continue
                if first and not any(t[5] for t in whole):
                    continue
                left, own, right = zip(*(t[2:5] for t in whole))
                for b in ([0] if e else [0, 1]):
                    deficit = b - 1 - sum(own)
                    key = sum(left), deficit, sum(right), b, any(left), any(right)
                    slack = weight - 3 - b
                    assert slack >= (-2 if first else 0)
                    if slack > (0 if first else 2):
                        continue
                    best[key] = min(slack, best.get(key, 3))
    grouped = defaultdict(list)
    for (left, deficit, right, b, used_left, used_right), cost in best.items():
        grouped[left].append((deficit, right, b, used_left, used_right, cost))
    return dict(grouped)


def step(states, options):
    new = {}
    for (needed, previous, occupied, bridge), paid in states.items():
        for deficit, right, b, used_left, used_right, cost in options.get(needed, ()):
            if (occupied and b) or not (bridge or used_left):
                continue
            total = paid + cost
            if total > 0:
                continue
            key = deficit-previous, right, b, used_right
            new[key] = min(total, new.get(key, 1))
    return new


def small(h):
    # An ordered pair denotes a root U, a triple an ordinary jump.
    if h == 1:
        moves = [(1, 0), (2, 3, 0)]
    elif h == 2:
        moves = [(1, 5), (3, 0, 1), (7, 4, 5), (5, 1, 0)]
    else:
        moves = [(1, 0), (4, 5, 1), (1, 2), (8, 9, 5), (6, 5, 1)]
        if h == 3:
            moves.append((10, 11, 8))
        else:
            assert h == 4
            moves.extend([(12, 13, 9), (10, 9, 13), (14, 13, 9)])
    adj = board(h)
    pegs = set(range(4*h))
    for x, y, *landing in moves:
        assert x in pegs and y in pegs and y in adj[x]
        if landing:
            z, = landing
            assert z not in pegs and z in adj[y]
            pegs.add(z)
        else:
            assert x == 1
        pegs.difference_update((x, y))
    assert all(not (adj[x] & pegs) for x in pegs)
    assert len(moves) == 2*h
    return sorted(pegs)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for h in range(1, 5):
        print("small", h, small(h))
    assert replay(6)[0] == 13
    head, middle, tail = [profiles(rules, i == 0) for i, rules in enumerate(rule_sets(3))]
    print("profiles", *(sum(map(len, group.values())) for group in [head, middle, tail]))
    states = step({(0, 0, 0, True): 0}, head)
    for size in range(2, 7):
        closed = step(states, tail)
        solutions = [v for k, v in closed.items() if k[0] == 0]
        print(size, len(states), len(solutions), min(solutions, default=None))
        assert min(solutions, default=None) == (0 if size <= 4 else None)
        states = step(states, middle)
    print("remaining", len(states))
    assert not states
