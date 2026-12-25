"""One arbitrary new vertex: head certificates, free-end paths, and two S moves."""

from collections import deque


T = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (2, 6), (6, 7), (7, 8),
     (0, 9), (9, 10), (10, 11)]
C = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 2),
     (0, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 7)]


def jump(occupied, adj, a, b, c):
    assert c in adj[b] and a in adj[b] and a != c
    assert a in occupied and b in occupied and c not in occupied
    occupied.symmetric_difference_update((a, b, c))


def head_certificate(edges, chosen, deleted, cost, lower):
    adj = {x: set() for e in edges for x in e}
    for a, b in edges:
        if (a, b) != deleted:
            adj[a].add(b)
            adj[b].add(a)
    component = {0}
    while (added := set().union(*(adj[x] for x in component)) - component):
        component |= added
    if deleted is None or len(component) == len(adj):
        assert lower == len(chosen) - (3 - cost)
    else:
        assert cost == 1 and lower == len(component & chosen) - 1
    target = lambda s: len(s) >= lower and 0 not in s and all(
        not (adj[x] & s) for x in s)
    queue = deque((frozenset(component - {hole}), cost, [hole])
                  for hole in sorted(component))
    seen = set()
    while queue:
        s, left, history = queue.popleft()
        if (s, left) in seen:
            continue
        seen.add((s, left))
        if not left and target(s):
            break
        for b in sorted(s):
            for a in sorted(adj[b] & s):
                for c in sorted(adj[b] - s):
                    queue.append((s ^ {a, b, c}, left, history + [(a, b, c)]))
        if left and 0 in s:
            for c in sorted(adj[0] - s):
                queue.append((s ^ {0, c}, left - 1, history + [(-1, 0, c)]))
    else:
        raise AssertionError((edges, deleted, lower, cost))
    # Replay, supplying t_1 = -1 just before each S.
    occupied = component - {history[0]}
    adj[0].add(-1)
    used = 0
    for a, b, c in history[1:]:
        if a == -1:
            used += 1
            assert -1 not in occupied and b == 0
            occupied.add(-1)
        jump(occupied, adj, a, b, c)
    assert used == cost and target(occupied) and -1 not in occupied


def heads():
    bridges = cycles = count = 0
    for edges, chosen in [(T, {1, 3, 5, 6, 8, 9, 11}),
                          (C, {1, 3, 5, 6, 8, 10})]:
        vertices = {x for e in edges for x in e}
        for deleted in [None] + edges:
            component = {0}
            for _ in vertices:
                for e in edges:
                    if e != deleted and set(e) & component:
                        component.update(e)
            if component != vertices:
                bridges += 1
                head_certificate(edges, chosen, deleted, 1,
                                 len(chosen & component) - 1)
                count += 1
            else:
                cycles += int(deleted is not None)
                for cost in (1, 2):
                    head_certificate(edges, chosen, deleted, cost,
                                     len(chosen) + cost - 3)
                    count += 1
    print("bridges", bridges, "cycle edges", cycles, "head certificates", count)


def free_end(length, selected, fringe):
    # Final three vertices in this linear model belong to the dense part.
    core = length + fringe
    vertices = set(range(core + 3))
    adj = {v: {v - 1, v + 1} & vertices for v in vertices}
    occupied = vertices - {0 if selected else 2}
    a = 0
    if not selected:
        jump(occupied, adj, 0, 1, 2)
        a = 1
    while a < length:
        jump(occupied, adj, a + 2, a + 1, a)
        a += 2
    assert {x for x in range(length) if x in occupied} == set(
        range(0 if selected else 1, length, 2))
    while (hole := max(vertices - occupied)) < core:
        assert hole >= length
        jump(occupied, adj, hole + 2, hole + 1, hole)


def costs():
    fib = [0, 1]
    for _ in range(30):
        fib.append(sum(fib[-2:]))
    for i in range(3, 26):
        # Path 1..i,z of length i+1. Outside it, q is the sole gateway.
        # Count pairs and singles. Recharge q even on its first use
        # in the upper bound only.
        path = set(range(1, i + 2))
        pair = single = 0

        def fill(t):
            nonlocal pair, single
            if t in path:
                return
            if t == i + 1:
                pair += 1
            else:
                fill(t + 1)
                if t == i:
                    single += 1
                else:
                    fill(t + 2)
                    path.remove(t + 2)
                path.remove(t + 1)
            path.add(t)

        for _ in range(2):
            fill(1)
            path.remove(1)
        for t in range(1, i + 1, 2):
            fill(t)
        # If i is even, fill the last odd position z before restoring it.
        if i % 2 == 0:
            fill(i + 1)
        assert path == set(range(1, i + 2, 2))
        u = 2 * pair + single
        v = 3 * pair + 2 * single
        assert u == fib[i + 3] + 2 - (i % 2)
        assert v == fib[i + 4] + 3 - (i % 2)
        assert u + v == fib[i + 5] + 5 - 2 * (i % 2)
    print("free-end paths", (90 - 4) * 2 * 12, "cost checks", 23)


if __name__ == "__main__":
    heads()
    for length in range(4, 90):
        for selected in [True, False]:
            for fringe in range(12):
                free_end(length, selected, fringe)
    costs()
