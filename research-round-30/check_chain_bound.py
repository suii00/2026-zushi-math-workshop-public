"""Rule out a short play on a chain using local move counts and bridge usage."""
from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement, permutations

from check_six_squares import board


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


@cache
def local(rules, first, budget, limit):
    """Per-square count vectors. Ignore order and all intermediate occupancies."""
    best = {}
    for cost in range(1, limit+1):
        for group in combinations_with_replacement(rules, cost):
            de, dc, left, own, right, opening = zip(*group)
            # Each square must first open one of its two even vertices.
            if -1 not in de or (first and not any(opening)):
                continue
            e, c = 2+sum(de), 1+sum(dc)
            if not (0 <= e <= 2 and 0 <= c <= 1) or (e and c):
                continue
            for b in ([0] if e else [0, 1]):
                # Every free C needs a preceding paid removal of the root.
                for free in range(budget+1 if first else 1):
                    deficit = b - 1 - sum(own) - free
                    key = sum(left), deficit, sum(right), b, any(left), any(right)
                    best.setdefault(key, cost)  # costs are visited in increasing order
    grouped = defaultdict(list)
    for (left, deficit, right, b, used_left, used_right), cost in best.items():
        grouped[left].append((deficit, right, b, used_left, used_right, cost))
    return dict(grouped)


def relax(h, budget):
    # Required change at the previous contact, previous contribution to this
    # contact, previous final bit, and whether the previous square used this bridge.
    states = {(0, 0, 0, True): 0}
    counts = []
    for i, rules in enumerate(rule_sets(h)):
        options = local(rules, i == 0, budget, budget-h+1)
        new = {}
        for (needed, previous, occupied, bridge), paid in states.items():
            for deficit, right, b, used_left, used_right, cost in options.get(needed, ()):
                if (occupied and b) or not (bridge or used_left):
                    continue
                total = paid + cost
                if total + h-i-1 > budget:
                    continue
                key = deficit-previous, right, b, used_right
                new[key] = min(total, new.get(key, budget+1))
        states = new
        counts.append(len(states))
    return counts, min((v for k, v in states.items() if k[0] == 0), default=None)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for budget in [12, 13]:
        counts, best = relax(6, budget)
        print(budget, counts, best)
        assert best == (None if budget == 12 else 13)
