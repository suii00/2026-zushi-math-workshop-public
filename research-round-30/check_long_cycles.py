"""Problem 13: finite induction on squares and even cycles of length at least eight."""
from functools import cache
from itertools import combinations_with_replacement, product


WORDS = (("D", "U", "UC", "DUC", "DC"), ("D", "U", "UC", "UL", "UCL"))
FIRST = (-1, -1, -1, -1, 4)
TABLES = (
    (FIRST, (-2, 3, 3, 3, 3), (3, -2, 3, -2, 3), (1, 1, 1, 1, 1)),
    (FIRST, (-2, 3, 3, -2, 3), (3, -2, 3, 3, 3),
     (2, 7, 7, -3, 2), (1, 1, 1, 1, 1)),
)
NEG = -1000


# A child is represented by the index of its root side (I=0 or B=1)
# and its row number, starting at zero.
I_FIRST, B_FIRST = (0, 0), (1, 0)


def table(child):
    side, row = child
    return TABLES[side][row]


def wire_options(u):
    if u % 2:
        # At a B contact either kind of child can occur. A single B child
        # with nonnegative UL can always be processed separately.
        pairs = list(combinations_with_replacement([I_FIRST, B_FIRST], 2))
        singles = [((s, j),) for s, rows in enumerate(TABLES)
                   for j, t in enumerate(rows) if s == 0 or t[3] < 0]
        return [()] + pairs + singles
    return [(), (B_FIRST, B_FIRST)] + [((1, j),) for j in range(len(TABLES[1]))]


def options(u):
    if u % 2:
        return wire_options(u)
    children = [(1, j) for j in range(len(TABLES[1]))]
    return ([(), (B_FIRST,) * 3] + [(t,) for t in children]
            + list(combinations_with_replacement(children, 2)))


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
def schedules(n, root, ports, gate, touch, styles):
    choices = ([WORDS[root]] if root is not None else []) + [WORDS[s] for s in styles]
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
    choices = [(group, 0)]
    if len(group) == 2:
        if u % 2:
            choices.append(((), -2))
        else:
            choices.extend([((group[0],), table(group[1])[3]),
                            ((group[1],), table(group[0])[3])])
    if len(group) == 3:
        choices.extend([(group[:2], -1), (group[:1], -2), ((), 2)])
    return tuple(choices)


@cache
def active_bound(root, groups, gate, touch):
    contacts = tuple(i for i, g in enumerate(groups) for _ in g)
    rows = [table(t) for g in groups for t in g]
    styles = tuple(t[0] for g in groups for t in g)
    best = [NEG] * 5
    for (word, *indexes), score in schedules(4, root, contacts, gate, touch, styles):
        value = score + sum(row[j] for row, j in zip(rows, indexes))
        best[word] = max(best[word], value)
    return tuple(best)


@cache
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
    rows = [table(t) for g in groups for t in g]
    styles = tuple(t[0] for g in groups for t in g)
    touch = sum(1 << i for i in range(2, n, 2))
    return max((v + sum(t[j] for t, j in zip(rows, idx))
                for idx, v in schedules(n, None, ports, False, touch, styles)), default=NEG)


def covers(root, scores):
    return any(all(x <= y for x, y in zip(row, scores)) for row in TABLES[root])


def check_reductions():
    rows = sum(TABLES, ())
    for t, u in product(rows, repeat=2):
        assert t[0] >= -2 and t[1] >= -2
        if t != FIRST or u != FIRST:
            assert max(t[2] + u[0], u[2] + t[0]) >= 0
    assert FIRST[4] + FIRST[1] + FIRST[0] == 2
    assert FIRST[4] + FIRST[1] + FIRST[1] == 2
    assert [len(options(u)) for u in (0, 1)] == [22, 11]
    assert [len(wire_options(u)) for u in (0, 1)] == [7, 11]


def check_squares():
    for root in (0, 1):
        total = short = 0
        for groups in product(*(options(i) for i in range(4))):
            total += 1
            limited = square(root, groups, gate=True)
            if covers(root, limited):
                continue
            short += 1
            assert covers(root, [x + 1 for x in limited]), (root, groups, limited)
            assert covers(root, square(root, groups)), (root, groups)
        print("IB"[root], total, "need one", short)


def check_wires():
    # Physical order, from vertex 2 toward vertex 3.
    left, right = ((B_FIRST, B_FIRST), ()), ((), (B_FIRST, B_FIRST))
    cells = list(product(wire_options(1), wire_options(0)))
    for forward in (True, False):
        def evaluate(*seq):
            # The arguments are in traversal order. Each cell lists the
            # group at B first, then the group at I.
            groups = [()] if forward else []
            for cell in seq:
                groups.extend(cell if forward else reversed(cell))
            if not forward:
                groups.append(())
            return wire(tuple(groups))

        one = {a: evaluate(a) for a in cells}
        assert one[left] >= 0 and one[right] >= 0
        two = {}
        joined2 = joined3 = 0
        for a, b in product(cells, repeat=2):
            value = one[a] + one[b]
            if value < 1:
                value = evaluate(a, b)
                joined2 += 1
            special = (a, b) == ((left, right) if forward else (right, left))
            assert value >= 1 - int(special), (forward, a, b, value)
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
    check_reductions()
    check_wires()
    check_squares()
