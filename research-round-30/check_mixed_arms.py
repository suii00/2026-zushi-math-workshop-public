"""Local prices and a separate shortest-path check on labelled stars."""

from functools import cache
from heapq import heappop, heappush
from itertools import combinations, combinations_with_replacement


# Order of the rows in MixedArmPrice.md. The third field is max(C-D)
# over minimum-m plays. The special sending type has value -1.
CATALOG = (
    ("", 0, 0),
    ("01", 1, 1),
    ("01 12", 1, 1),
    ("01 02", 1, 0),
    ("01 12 23", 2, 0),
    ("01 12 13", 1, 1),
    ("01 02 13", 1, 0),
    ("01 02 03", 1, 0),
    ("01 12 23 34", 2, 0),
    ("01 12 23 24", 2, 0),
    ("01 12 13 24", 2, -1),
    ("01 02 13 34", 2, 0),
    ("01 12 13 14", 1, 1),
    ("01 02 13 14", 1, 0),
    ("01 02 13 24", 2, 2),
    ("01 02 03 14", 1, 0),
    ("01 02 03 04", 1, 0),
    ("01 03 12 23", 2, 2),
)


def parse(row):
    return tuple((int(i), int(j)) for i, j in row[0].split())


def order(edges):
    return 1 + max((j for i, j in edges), default=0)


def graph(n, edges):
    neighbors = [set() for _ in range(n)]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    return neighbors


def connected(n, edges):
    reached = {0}
    for _ in range(n - 1):
        for u, v in edges:
            if u in reached or v in reached:
                reached.update((u, v))
    return len(reached) == n


def tree_code(edges):
    adj = graph(order(edges), edges)

    def visit(v, parent):
        return tuple(sorted(visit(u, v) for u in adj[v] if u != parent))

    return visit(0, -1)


def moves(edges):
    # Both local and global roots have label zero.
    adj = graph(order(edges), edges)
    yield 0, 1, "C", 0
    yield 1, 0, "D", 0
    for u in adj[0]:
        yield 1 | (1 << u), 0, "U", 0
        yield 1, 1 << u, "L", 0
    for v, neighbors in enumerate(adj):
        for u in neighbors:
            for w in neighbors - {u}:
                yield (1 << u) | (1 << v), 1 << w, "O", int(v == 0)


@cache
def local(edges):
    # Reweight by the change in root occupancy so all arc lengths are
    # nonnegative. The first search gives m with a price tie-break.
    # The second search minimizes the price without this restriction.
    start = (1 << order(edges)) - 1
    pairs = [(1 << i) | (1 << j) for i, j in edges]
    steps = []
    for take, put, op, _ in moves(edges):
        h = int(op != "C")
        price = 3 * h + (op == "D") - (op == "C")
        price += (put & 1) - (take & 1)
        assert price >= 0
        steps.append((take, put, h, price))

    def distance(primary):
        costs = {start: (0, 0)}
        todo = [(0, 0, start)]
        best = (10**6, 10**6)
        while todo:
            h, p, s = heappop(todo)
            if (h, p) != costs[s] or (h, p) >= best:
                continue
            if not any(s & pair == pair for pair in pairs):
                best = min(best, (h, p + 1 - (s & 1)))
            for take, put, dh, dp in steps:
                if s & (take | put) != take:
                    continue
                target = s ^ take ^ put
                cost = (h + primary * dh, p + dp)
                if cost < costs.get(target, best):
                    costs[target] = cost
                    heappush(todo, (*cost, target))
        return best

    m, p = distance(1)
    return m, 3 * m - p, distance(0)[1]


def labelled(arms):
    edges = []
    first = 1
    for arm in arms:
        edges.append((0, first))
        edges.extend((first + i, first + j) for i, j in arm)
        first += order(arm)
    start = (1 << first) - 1
    pairs = [(1 << i) | (1 << j) for i, j in edges]
    rules = [(take, put, int(op == "O") + 2 * int(op == "U"), crossing)
             for take, put, op, crossing in moves(edges)]
    # Minimize A and, for ties, the number of crossings. There is no
    # restriction on U or L and no identification of isomorphic states.
    costs = {start: (0, 0)}
    todo = [(0, 0, start)]
    while todo:
        a, count, s = heappop(todo)
        if (a, count) != costs[s]:
            continue
        if not any(s & pair == pair for pair in pairs):
            return a, count
        for take, put, fee, crossing in rules:
            if s & (take | put) != take:
                continue
            target = s ^ take ^ put
            cost = (a + fee, count + crossing)
            if target not in costs or cost < costs[target]:
                costs[target] = cost
                heappush(todo, (*cost, target))
    raise AssertionError("unreachable")


def check():
    catalogue = [parse(row) for row in CATALOG]
    seen = set()
    count = small = send = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = tuple(e for i, e in enumerate(pairs) if mask >> i & 1)
            if not connected(n, edges):
                continue
            count += 1
            if len(edges) == n - 1:
                seen.add(tree_code(edges))
            m, w, price = local(edges)
            if m <= 2:
                small += 1
                assert price == 3 * m - w
                assert w in (-1, 0, 1, 2)
                send += w == -1
                assert w != -1 or n >= 5
    assert seen == {tree_code(arm) for arm in catalogue[:-1]}
    assert len(seen) == 17
    print("labelled", count, "m<=2", small, "sending", send)
    for arm, (_, m, w) in zip(catalogue, CATALOG):
        assert local(arm) == (m, w, 3 * m - w)
    print("catalogue", len(catalogue), "trees", len(seen))
    for r in range(1, 4):
        tested = 0
        for arms in combinations_with_replacement(catalogue, r):
            values = [local(arm) for arm in arms]
            base = sum(m for m, _, _ in values)
            s = sum(w == -1 for _, w, _ in values)
            w = sum(max(0, w) for _, w, _ in values)
            extra = (max(0, s - w) + 2) // 3
            assert labelled(arms) == (base + extra, s - extra)
            tested += 1
        print("arms", r, "cases", tested, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check()
