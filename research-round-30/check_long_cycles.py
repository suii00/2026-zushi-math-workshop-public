"""Problem 13: local schedules for alternating cycles. See also check_hexagons.py."""
from functools import cache
from itertools import combinations_with_replacement, product


WORDS = (("D", "U", "UC", "DUC", "DC"), ("D", "U", "UC", "UL", "UCL"))
FIRST = (-1, -1, -1, -1, 4)
TABLES = (
    (FIRST, (-2, 3, 3, 3, 3), (3, -2, 3, -2, 3), (2, 2, 2, 2, 2)),
    (FIRST, (-2, 3, 3, -2, 3), (3, -2, 3, 3, 3),
     (2, 7, 7, -3, 2), (2, 2, 2, 2, 2)),
)
NEG = -1000


def wire_options(u):
    return [(), (FIRST, FIRST)] + [(t,) for t in TABLES[1 - u % 2]]


def options(u):
    if u % 2:
        return wire_options(u)
    rows = TABLES[1]
    return [(), (FIRST,) * 3] + [(t,) for t in rows] + list(combinations_with_replacement(rows, 2))


def moves(n, root, ports):
    """Each move lists bits taken, bits filled, boundary letters, and use of edge 2-3.

    The path case has root=None and ignores the last field. On the square a use
    of 2-3 can be lifted precisely in the allowed cases marked 1. Mark 2 excludes
    the move from the restricted search.
    """
    square_board = root is not None
    arcs = [(u, u + 1) for u in range(n-1)]
    if square_board:
        arcs.append((n-1, 0))
    arcs += [(v, u) for u, v in arcs]
    for a, b in arcs:
        for u, z in arcs:
            if b == u and a != z:
                mark = 0
                if 2 in (a, b, z) and 3 in (a, b, z):
                    mark = 1 if b == 3 else 2
                yield (1 << a) | (1 << b), 1 << z, (), mark
        if a == root:
            yield (1 << a) | (1 << b), 0, ((0, "U"),), 0
            yield 1 << a, 1 << b, ((0, "L"),), 0
    if square_board:
        yield 1 << root, 0, ((0, "D"),), 0
        yield 0, 1 << root, ((0, "C"),), 0
    for j, u in enumerate(ports, int(square_board)):
        yield 0, 1 << u, ((j, "U"),), 0
        yield 1 << u, 0, ((j, "L"),), 0
        if u == root:
            yield 1 << u, 0, ((0, "U"), (j, "D")), 0
            yield 1 << u, 0, ((0, "L"), (j, "C")), 0
        for a, v in arcs:
            if a == u:
                mark = 1 if (u, v) == (3, 2) else 2 if (u, v) == (2, 3) else 0
                yield 1 << u, 1 << v, ((j, "D"),), mark
                yield (1 << u) | (1 << v), 0, ((j, "C"),), mark
        for k, v in enumerate(ports, int(square_board)):
            if j != k and u == v:
                yield 1 << u, 0, ((j, "D"), (k, "C")), 0


@cache
def schedules(n, root, ports, gate, touch):
    choices = ([WORDS[root]] if root is not None else []) + [WORDS[1 - u % 2] for u in ports]
    prefixes = [{w[:j] for w in ws for j in range(1, len(w)+1)} for ws in choices]
    rules = list(moves(n, root, ports))
    if not gate:
        rules = [(take, fill, actions, 0) for take, fill, actions, _ in rules]
    # Occupancy, prefixes, points of I still to be emptied, special edge usage.
    targets = sum(1 << u for u in range(0, n-1, 2))
    initial = ((1 << n) - 1 - int(root is None), ("",) * len(choices), touch, 0)
    seen, stack, out = {initial}, [initial], {}
    while stack:
        mask, words, pending, used = stack.pop()
        good = not pending and not mask & ~targets
        if root is None:
            good = good and mask & 1
        if gate and not used:
            good = good and not mask & 4
        if good and all(w in ws for w, ws in zip(words, choices)):
            key = tuple(ws.index(w) for w, ws in zip(words, choices))
            score = 2 * (n // 2) - 5 * (n // 2 - mask.bit_count())
            out[key] = max(out.get(key, NEG), score)
        for take, fill, actions, mark in rules:
            if mask & take != take or mask & fill or used + mark > 1:
                continue
            nxt = list(words)
            for j, letter in actions:
                nxt[j] += letter
                if nxt[j] not in prefixes[j]:
                    break
            else:
                state = (mask ^ take ^ fill, tuple(nxt), pending & ~take, used + mark)
                if state not in seen:
                    seen.add(state)
                    stack.append(state)
    return tuple(out.items())


@cache
def retain(u, group):
    """Groups left active and lower bound contributed by the other children."""
    yield_list = [(group, 0)]
    if len(group) == 2:
        if u % 2:
            yield_list.append(((), -2))
        else:
            yield_list.extend([((group[0],), group[1][3]), ((group[1],), group[0][3])])
    if len(group) == 3:
        yield_list.extend([(group[:2], -1), (group[:1], -2), ((), 2)])
    return tuple(yield_list)


@cache
def active_bound(root, groups, gate, touch):
    contacts = tuple(i for i, g in enumerate(groups) for _ in g)
    rows = [t for g in groups for t in g]
    best = [NEG] * 5
    for (word, *indexes), score in schedules(4, root, contacts, gate, touch):
        value = score + sum(row[j] for row, j in zip(rows, indexes))
        best[word] = max(best[word], value)
    return tuple(best)


def square(root, groups, gate=False):
    best = [NEG] * 5
    for choice in product(*[retain(i, g) for i, g in enumerate(groups)]):
        active = tuple(g for g, _ in choice)
        if sum(map(len, active)) > 4:
            continue
        touch = 5 if any(len(g) == 3 and not active[j] for j, g in enumerate(groups)) else 0
        lower = active_bound(root, active, gate, touch)
        bonus = sum(score for _, score in choice)
        best = [max(x, y + bonus) for x, y in zip(best, lower)]
    return tuple(best)


@cache
def wire(groups):
    n = len(groups)
    assert n >= 3 and n % 2
    ports = tuple(i for i, g in enumerate(groups) for _ in g)
    rows = [t for g in groups for t in g]
    touch = sum(1 << i for i in range(2, n, 2))
    return max((v + sum(t[j] for t, j in zip(rows, idx))
                for idx, v in schedules(n, None, ports, False, touch)), default=NEG)


def covers(root, scores):
    return any(all(x <= y for x, y in zip(row, scores)) for row in TABLES[root])


def check_squares():
    for root in range(2):
        total = short = 0
        for groups in product(*[options(u) for u in range(4)]):
            total += 1
            assert covers(root, square(root, groups)), (root, groups)
            limited = square(root, groups, gate=True)
            short += int(not covers(root, limited))
            assert covers(root, [x + 1 for x in limited]), (root, groups, limited)
        print("IB"[root], total, "need one", short)


def check_wires():
    for forward in (True, False):
        cells = list(product(wire_options(1), wire_options(0)))

        def evaluate(*seq):
            # Each cell is given by (B-group, I-group), in traversal order.
            groups = [()] if forward else []
            for cell in seq:
                groups.extend(cell if forward else reversed(cell))
            if not forward:
                groups.append(())
            return wire(tuple(groups))

        one = {a: evaluate(a) for a in cells}
        two = {}
        joined2 = joined3 = 0
        for a, b in product(cells, repeat=2):
            value = one[a] + one[b]
            if value < 1:
                value = evaluate(a, b)
                joined2 += 1
            assert value >= 1, (forward, a, b, value)
            two[a, b] = value
        for a, b, c in product(cells, repeat=3):
            value = max(two[a, b] + one[c], one[a] + two[b, c])
            if value < 1:
                value = evaluate(a, b, c)
                joined3 += 1
            assert value >= 1, (forward, a, b, c, value)
        print("forward" if forward else "backward", len(one), len(two), len(cells)**3,
              "joined", joined2, joined3)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for rows in TABLES:
        for row in rows:
            assert row[0] >= -2 and row[1] >= -2
            assert row == FIRST or row[2] >= 2
    check_wires()
    check_squares()
