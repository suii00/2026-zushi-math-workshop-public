"""黒い一点から始める反復構成。局所手順を探索し、本来の操作で照合する。"""

from collections import deque

from check_arms import edges, independent, jump


def arms(lengths):
    chains = []
    last = 0
    for k in lengths:
        chains.append([0, *range(last + 1, last + k + 1)])
        last += k
    return chains


def solve(chains, root=None, transfer=False):
    graph = edges(*chains)
    n = len(set().union(*graph))
    black = {0} | {v for chain in chains for v in chain[2::2]}
    assert set().union(*graph) == set(range(n))
    assert len(graph) == n - 1
    assert all(c[0] == 0 and len(c) % 2 == 0 for c in chains)
    assert all(len(e & black) == 1 for e in graph)
    adj = [[] for _ in range(n)]
    for i, j in graph:
        adj[i].append(j)
        adj[j].append(i)
    for row in adj:
        row.sort()
    triples = [(x, y, z) for y, row in enumerate(adj) for x in row for z in row if x != z]
    clear = set(black)
    if transfer:
        assert root and root < n
        # 外部点 n を使えるのは旧 U に対応する一手のみ。
        triples += [(n, 0, x) for x in adj[0]]
        clear.add(n)
    masks = [((1 << x) | (1 << y), 1 << z, (x, y, z)) for x, y, z in triples]
    holes = sum(1 << i for i in clear)
    full = (1 << (n + int(transfer))) - 1
    queue = deque()
    seen = set()

    def add(s, path):
        if s not in seen:
            seen.add(s)
            queue.append((s, path))

    if root is None:
        add(full ^ 1, [])
    else:
        if root not in black:
            add(full ^ (1 << root), [("D", root)])
        for v in adj[root]:
            add(full ^ (1 << root) ^ (1 << v), [("U", root, v)])
    while queue:
        state, path = queue.popleft()
        if not state & holes:
            return path
        for a, b, step in masks:
            if state & a == a and not state & b:
                add(state ^ a ^ b, path + [step])
    raise AssertionError((chains, root, transfer))


def replay(chains, path, root=None, transfer=False):
    graph = edges(*chains)
    state = set().union(*graph)
    n = len(state)
    white = {v for chain in chains for v in chain[1::2]}
    if transfer:
        graph |= edges([0, n])
        state.add(n)
    if root is None:
        state.remove(0)
        rest = path
    else:
        first, *rest = path
        assert first[1] == root and n not in first
        if first[0] == "D":
            assert root in white and len(first) == 2
        else:
            assert first[0] == "U" and len(first) == 3 and frozenset(first[1:]) in graph
        state -= set(first[1:])
    used = 0
    for step in rest:
        if n in step:
            assert step[:2] == (n, 0)
            used += 1
        state = jump(graph, state, *step)
    assert used == int(transfer)
    assert state <= white and independent(graph, state)


def check(chains, bound, top=True):
    white = {v for chain in chains for v in chain[1::2]}
    black = {v for chain in chains for v in chain[2::2]}
    assert white.isdisjoint(black)
    groups = [[None], [0], sorted(black), sorted(white), sorted(black), sorted(white)]
    caps = [bound, bound + 1, bound, bound + 1, bound + 1, bound + 2]
    counts = []
    for i, roots in enumerate(groups):
        if not top and i in (1, 2, 3):
            counts.append("-")
            continue
        costs = []
        for r in roots:
            path = solve(chains, r, i >= 4)
            replay(chains, path, r, i >= 4)
            costs.append(len(path))
            assert len(path) <= caps[i], (i, r, path)
        counts.append(max(costs))
    return counts


def check_table():
    chains = arms((3, 3))
    rows = [
        (None, False, "210 401 654"),
        (0, False, "U01 321 540 104"),
        (1, False, "U12 401 654"),
        (2, False, "U21 401 654"),
        (3, False, "D3 123 401 654"),
        (1, True, "U10 321 540 704"),
        (2, True, "U21 701 540 104"),
        (3, True, "D3 123 701 540 104"),
    ]
    for root, transfer, row in rows:
        path = [tuple(int(v) if v.isnumeric() else v for v in s) for s in row.split()]
        assert len(path) <= 3 + int(root not in (None, 2)) + int(transfer)
        replay(chains, path, root, transfer)
    print("table", len(rows))


def main():
    check_table()
    for group, bound in [((3, 3), 3), ((5, 5), 6), ((3, 5, 7), 9),
                         ((5, 5, 5), 9), ((3, 3, 5), 6)]:
        print("+".join(map(str, group)), *check(arms(group), bound, group != (3, 3, 5)))
    for a, b in ((1, 3), (2, 2), (1, 4)):
        fork = [[0, 1 if i < a else 2, 2*i+3, 2*i+4] for i in range(a+b)]
        print("fork", a, b, *check(fork, a+b+2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
