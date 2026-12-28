"""Cross-check the mixed-cycle induction using moves on a graph with attached paths."""
from functools import cache
from itertools import combinations_with_replacement, permutations, product

import check_long_cycles as mixed
import check_hexagons as hexagons


def physical(n, root, ports):
    """Project actual jumps on the parent and two-vertex stubs to boundary letters.

    A child has just one link to the parent. A jump meeting both sides never
    looks farther into the child than one neighbor of the child root.
    """
    adj = [set() for _ in range(n + 2*len(ports))]

    def join(i, j):
        adj[i].add(j)
        adj[j].add(i)

    for i in range(1, n):
        join(i-1, i)
    if root is not None:
        join(n-1, 0)
    for j, p in enumerate(ports):
        u = n + 2*j
        join(p, u)
        join(u, u+1)

    def actions():
        for b, row in enumerate(adj):
            for a, c in permutations(row, 2):
                yield {a, b}, {c}, None, b
        if root is not None:
            yield {root}, set(), "D", None
            yield set(), {root}, "C", None
            for u in adj[root]:
                yield {root, u}, set(), "U", None
                yield {root}, {u}, "L", None

    def bits(nodes):
        return sum(1 << i for i in nodes)

    # A two-bit mask within a stub has weight 1 at its root, 2 at its neighbor.
    letter = {(1, 0): "D", (0, 1): "C", (3, 0): "U", (1, 2): "L"}
    parent = set(range(n))
    result = set()
    for take, fill, outer, middle in actions():
        if not (take | fill) & parent:
            continue
        a, b = bits(take), bits(fill)
        labels = [(0, outer)] if outer else []
        for j in range(len(ports)):
            pair = ((a >> (n+2*j)) & 3, (b >> (n+2*j)) & 3)
            if pair != (0, 0):
                labels.append((j + int(root is not None), letter[pair]))
        gate = 0
        if n == 4 and {2, 3} <= take | fill:
            gate = 1 if middle == 3 else 2
        result.add((bits(take & parent), bits(fill & parent), tuple(labels), gate))
    return result


def check_alphabet():
    count = cases = 0
    for n in range(3, 8):
        for root in ([None] if n % 2 else [0, 1]):
            for size in range(5):
                for ports in combinations_with_replacement(range(n), size):
                    expected = physical(n, root, ports)
                    actual = {(take, fill, tuple(sorted(labels)), gate if n == 4 else 0)
                              for take, fill, labels, gate in mixed.moves(n, root, ports)}
                    assert expected == actual, (n, root, ports, expected ^ actual)
                    cases += 1
                    count += len(expected)
    print("projections", cases, count, flush=True)


WORDS = (("D", "U", "UC", "DUC", "DC"), ("D", "U", "UC", "UL", "UCL"))


def automaton(words):
    """Prefix 0 is empty. Prefixes 1 to 5 correspond to completed words."""
    prefixes = [""] + list(words)
    for w in words:
        for i in range(1, len(w)):
            if w[:i] not in prefixes:
                prefixes.append(w[:i])
    assert len(prefixes) <= 8
    return {a: tuple(prefixes.index(w+a) if w+a in prefixes else -1 for w in prefixes)
            for a in "DCUL"}


MACHINE = tuple(map(automaton, WORDS))


@cache
def direct_scores(root, ports, styles, touch):
    """All attainable words on a six-cycle, using the separately projected moves."""
    sides = (root,) + styles
    valid = [[] for _ in range(64)]
    for take, fill, labels, _ in physical(6, root, ports):
        changes = tuple((3*j, MACHINE[sides[j]][a]) for j, a in labels)
        for mask in range(64):
            if mask & take == take and not (mask & fill):
                valid[mask].append((mask-take+fill, changes))

    # Three bits per prefix. Track I vertices that HAVE been empty, starting full.
    initial = (63, 0, 0)
    seen, todo, scores = {initial}, [initial], {}
    while todo:
        mask, prefixes, empty = todo.pop()
        if not mask & 42 and empty == touch:
            indices = tuple(((prefixes >> (3*j)) & 7)-1 for j in range(len(sides)))
            if all(0 <= k < 5 for k in indices):
                scores[indices] = max(scores.get(indices, -10), 5*mask.bit_count()-9)
        for after, changes in valid[mask]:
            code = prefixes
            for shift, transition in changes:
                old = (code >> shift) & 7
                new = transition[old]
                if new < 0:
                    break
                code += (new-old) << shift
            else:
                state = after, code, empty | (touch & ~after)
                if state not in seen:
                    seen.add(state)
                    todo.append(state)
    return tuple(scores.items())

FIRST_B = (1, 0)


def omissions(site, group):
    """Active children, and the contribution of those to be inserted later."""
    yield group, 0
    if group == (FIRST_B,):
        yield (), -1
    if len(group) == 2:
        if not site % 2:
            for child, omitted in permutations(group):
                assert child[0] == omitted[0] == 1
                yield (child,), mixed.TABLES[1][omitted[1]][3]
        if all(row == 0 for _, row in group):
            yield (), -2
    if len(group) == 3:
        assert not site % 2 and group == (FIRST_B,)*3
        for size, offset in enumerate((2, -2, -1)):
            yield group[:size], offset


def direct(root, groups):
    best = [-1000]*5
    for selection in product(*(omissions(i, group) for i, group in enumerate(groups))):
        active = [(i, s, j) for i, (group, _) in enumerate(selection) for s, j in group]
        if len(active) > 4:
            continue
        touch = sum(1 << i for i in (0, 2, 4) if groups[i] and not selection[i][0])
        ports = tuple(i for i, _, _ in active)
        styles = tuple(s for _, s, _ in active)
        rows = [mixed.TABLES[s][j] for _, s, j in active]
        extra = sum(points for _, points in selection)
        for key, value in direct_scores(root, ports, styles, touch):
            total = extra + value + sum(row[k] for row, k in zip(rows, key[1:]))
            best[key[0]] = max(best[key[0]], total)
    return best


def unresolved(root):
    """Reuse the primary square and wire values, sorted by wire contribution."""
    options = [mixed.options(i) for i in range(6)]
    wires = sorted((hexagons.step(d, e), d, e) for d, e in product(*options[3:5]))
    for a, b, c, f in product(options[0], options[1], options[2], options[5]):
        square = hexagons.constrained(root, a, b, c, f)
        for extra, d, e in wires:
            scores = [x+extra for x in square]
            if mixed.covers(root, scores):
                break  # Every later wire adds at least this much to every column.
            groups = (a, b, c, d, e, f)
            # Reversed cyclic order, with the designated root in the same position.
            reflected = groups[:1] + groups[:0:-1] if root == 0 else groups[2::-1] + groups[:2:-1]
            u, v, w, h, k, z = reflected
            second = hexagons.constrained(root, u, v, w, z)
            gain = hexagons.step(h, k)
            if not mixed.covers(root, [max(x, y+gain) for x, y in zip(scores, second)]):
                yield groups


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check_alphabet()
    for side in (0, 1):
        tests = list(unresolved(side))
        for groups in tests:
            scores = direct(side, groups)
            assert scores == hexagons.direct(side, groups), (side, groups, scores)
            assert mixed.covers(side, scores)
        print("IB"[side], "direct", len(tests), "columns", 5*len(tests), flush=True)
        for func in (hexagons.constrained, hexagons.step, mixed.square, mixed.wire,
                     mixed.active_bound, mixed.schedules, direct_scores):
            func.cache_clear()
