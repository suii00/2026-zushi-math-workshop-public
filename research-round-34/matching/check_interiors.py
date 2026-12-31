"""白と黒の内点への付け足し。初期穴を指定する列も元の操作で再生する。"""

from collections import deque

from check_arms import edges, independent, jump
from check_branches import arms


# 組の形、中心に付けるときの損失（不可なら None）、中心以外での損失。
BLACK = [
    ((3, 3), 1, 0),
    ((5, 5), 2, 1),
    ((3, 5, 7), 1, 1),
    ((5, 5, 5), 1, 1),
    ((3, 3, 3, 3, 3), 0, 0),
    ((3, 3, 5), None, 1),
    ((3, 3, 9), None, 2),
    ((3, 3, 3, 7), None, 1),
]
FORKS = [(1, 3, 1, 0), (2, 2, 1, 0), (1, 4, 1, 0)]
WHITE = [
    ((2, 2, 2), 0),
    ((2, 2, 6), 1),
    ((2, 2, 2, 4), 1),
    ((2, 2, 4, 4), 1),
    ((2, 4, 4, 4), 1),
    ((6, 10), 3),
    ((2, 4, 10), 2),
    ((2, 6, 8), 1),
    ((4, 4, 8), 1),
    ((4, 6, 6), 0),
    ((2, 2, 6, 6), 1),
    ((2, 4, 4, 6), 1),
    ((2, 2, 2, 4, 6), 1),
    ((2, 2, 4, 4, 4), 1),
    ((2, 2, 2, 2, 4, 4), 1),
]


def search(adj, black, root, letter, external, limit):
    n = len(adj)
    triples = [(x, y, z) for y, row in enumerate(adj) for x in row for z in row if x != z]
    if external:
        triples += [(n, 0, v) for v in adj[0]]
    jumps = [((1 << x) | (1 << y), 1 << z, (x, y, z)) for x, y, z in triples]
    holes = sum(1 << i for i in black | {0}) | (int(external) << n)
    full = (1 << (n + int(external))) - 1
    required = sum(1 << i for i, row in enumerate(adj) if len(row) > 1)
    queue = deque()
    seen = set()

    def add(state, pending, path):
        key = state, pending & state
        if key not in seen:
            seen.add(key)
            queue.append((*key, path))

    if letter == "A":
        add(full ^ 1, required, [])
    elif letter == "D":
        add(full ^ (1 << root), required, [("D", root)])
    else:
        for v in adj[root]:
            add(full ^ (1 << root) ^ (1 << v), required, [("U", root, v)])
    while queue:
        s, pending, path = queue.popleft()
        if not s & holes and not pending:
            return path
        if len(path) == limit:
            continue
        for a, b, step in jumps:
            if s & a == a and not s & b:
                add(s ^ a ^ b, pending, path + [step])
    raise AssertionError((adj, root, letter, external, limit))


def replay(chains, root, letter, external, path):
    graph = edges(*chains)
    state = set().union(*graph)
    n = len(state)
    pending = {v for c in chains for v in c[1:-1]}
    white = {v for c in chains for v in c[(len(c)+1) % 2::2]} - {0}
    if external:
        graph |= edges([0, n])
        state.add(n)
    if letter == "A":
        state.remove(0)
        rest = path
    else:
        first, *rest = path
        assert first[:2] == (letter, root) and n not in first
        if letter == "U":
            assert len(first) == 3 and frozenset(first[1:]) in graph
        else:
            assert letter == "D" and len(first) == 2
        state -= set(first[1:])
    pending &= state
    used = 0
    for step in rest:
        if n in step:
            assert step[:2] == (n, 0)
            used += 1
        state = jump(graph, state, *step)
        pending &= state
    assert used == int(external) and not pending
    assert state <= white and independent(graph, state)


def check(chains, at_black, top, other):
    graph = edges(*chains)
    points = set().union(*graph)
    n = len(points)
    assert points == set(range(n)) and len(graph) == n - 1
    assert all(c[0] == 0 and len(c) % 2 == int(not at_black) for c in chains)
    adj = [[] for _ in range(n)]
    for i, j in graph:
        adj[i].append(j)
        adj[j].append(i)
    for row in adj:
        row.sort()
    black = {v for c in chains for v in c[int(not at_black)::2]}
    assert all(len(e & black) == 1 for e in graph)
    assert all(v == 0 or len(adj[v]) >= 2 for v in black)
    t = len(black - {0})
    cost = t + (n - 1) // 5
    count = 0

    def run(root, letter, external, cap):
        nonlocal count
        path = search(adj, black, root, letter, external, cap)
        assert len(path) <= cap
        replay(chains, root, letter, external, path)
        count += 1

    run(None, "A", False, cost)
    if top is not None:
        assert at_black
        run(0, "U", False, cost + 1)
    for external, loss in ((False, top), (True, other)):
        if loss is None:
            continue
        limit = cost + int(external)
        for r in range(1, n):
            inside = len(adj[r]) > 1
            if inside:
                run(r, "U", external, limit)
            run(r, "D", external, limit + 1 + int(inside) * loss)
    return count


def main():
    total = 0
    for lengths, top, other in BLACK:
        total += check(arms(lengths), True, top, other)
    print("black", len(BLACK), total)
    for a, d, top, other in FORKS:
        paths = [[0, 1 if i < a else 2, 2 * i + 3, 2 * i + 4] for i in range(a + d)]
        total += check(paths, True, top, other)
    print("forks", len(FORKS), total)
    for lengths, other in WHITE:
        total += check(arms(lengths), False, None, other)
    print("white", len(WHITE), total)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
