"""Check the preparation in General.md. Python 3.12, standard library."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from random import Random


events = Counter()


def prepare(adj, independent, preferred=(), seed=0, *, depth=None, t=2):
    """Replay the preparation. Every jump is checked on the original board."""
    rng = Random(seed)
    choose = lambda items: rng.choice(sorted(items))
    vertices = set(range(len(adj)))
    M = set(independent)
    C = vertices - M
    assert not any(adj[m] & M for m in M)
    if depth is None:
        assert all(adj[c] & M for c in C)
        V, Z = C, set()
    else:
        assert t >= 2
        V = {x for x in C if depth[x] >= t}
        Z = {x for x in C if depth[x] == t - 1}
    parts = {x: {x} for x in Z}
    unseen = set(V)
    while unseen:
        u = min(unseen)
        reach = {u}
        pending = [u]
        while pending:
            more = (adj[pending.pop()] & V) - reach
            reach.update(more)
            pending.extend(more)
        parts[u] = reach
        unseen -= reach
    targets = {u for u, part in parts.items() if len(part) > 1}
    if not targets and depth is None:
        events["no edges"] += 1
        return
    owner = {x: u for u, part in parts.items() for x in part}
    nodes = M | parts.keys()
    tree = {v: set() for v in nodes}
    label = {}
    if depth is None:
        rep = {v: v for v in nodes}

        def find(x):
            while rep[x] != x:
                x = rep[x]
            return x

        edges = [(c, m) for c in sorted(C) for m in sorted(M & adj[c])]
        for c, m in [*preferred, *edges]:
            u = owner[c]
            assert m in adj[c]
            if find(u) == find(m):
                continue
            rep[find(u)] = find(m)
            tree[u].add(m)
            tree[m].add(u)
            label[u, m] = c
        assert len({find(v) for v in nodes}) == 1
        leaves = [u for u in nodes - targets if len(tree[u]) == 1]
        while leaves:
            u = leaves.pop()
            v = tree[u].pop()
            tree[v].remove(u)
            if v not in targets and len(tree[v]) == 1:
                leaves.append(v)
        D = min(u for u in targets if len(tree[u]) <= 1)
        U = C - parts[D]
        parent = {}
        queue = [D]
        for v in queue:
            for u in sorted(tree[v] - {parent.get(v)}):
                parent[u] = v
                queue.append(u)

    else:
        U = V | Z
        D = None
        parent = {}
        for c in sorted(U):
            u = owner[c]
            for m in adj[c] & M:
                tree[u].add(m)
                tree[m].add(u)
                label[u, m] = c
        queue = sorted({owner[c] for c in U if depth[c] <= t})
        visited = set(queue)
        for u in queue:
            for v in sorted(tree[u] - visited):
                visited.add(v)
                parent[v] = u
                queue.append(v)
        assert targets <= visited

    @cache
    def matching(subset):
        if not subset:
            return 0
        x = min(subset)
        value = matching(subset - {x})
        for y in adj[x] & subset:
            value = max(value, 1 + matching(subset - {x, y}))
        return value

    pegs = set(vertices)
    opened = set()
    R, W, L, f = set(), set(), set(), {}

    def jump(a, b, c):
        assert a in pegs and b in pegs and c not in pegs
        assert b in adj[a] and c in adj[b]
        pegs.remove(a)
        pegs.remove(b)
        pegs.add(c)
        events["jumps"] += 1

    def partner(b, occupied):
        size = matching(frozenset(occupied))
        return choose(a for a in occupied & adj[b]
                      if 1 + matching(frozenset(occupied - {a, b})) >= size)

    def clean(components):
        for u in sorted(components):
            part = parts[u]
            assert part - pegs
            while True:
                occupied = part & pegs
                boundary = [(b, c) for b in occupied if adj[b] & occupied
                            for c in (adj[b] & part) - occupied]
                if not boundary:
                    assert not any(adj[x] & occupied for x in occupied)
                    break
                b, c = choose(boundary)
                jump(partner(b, occupied), b, c)

    def forest():
        children = defaultdict(set)
        for d in targets - opened:
            while d not in opened:
                children[parent[d]].add(d)
                d = parent[d]
        return children

    def sweep(m, d, children):
        while len(parts[d]) == 1:
            nxt = choose(children[d])
            jump(nxt, d, m)
            opened.add(d)
            m, d = nxt, choose(children[nxt])
            events["singleton passed"] += 1
        u = label[d, m]
        jump(choose(adj[u] & parts[d]), u, m)
        opened.add(d)

    def two(c, m, d, e, children):
        y = label[d, m]
        jump(y, m, c)
        sweep(m, e, children)
        jump(c, m, y)
        sweep(m, d, children)

    if depth is None:
        if tree[D]:
            m = next(iter(tree[D]))
            c = label[D, m]
        else:
            c = choose(parts[D])
            m = choose(adj[c] & M)
        a = partner(c, parts[D])
        opened.add(D)
        children = forest()
        roots = sorted(children[m])
        if len(roots) % 2:
            events["odd root"] += 1
            pegs.remove(c)
        else:
            events["even root" if roots else "one component"] += 1
            pegs.remove(m)
            jump(a, c, m)
        while len(roots) >= 2:
            two(c, m, roots.pop(), roots.pop(), children)
        if roots:
            d = roots.pop()
            jump(label[d, m], m, c)
            jump(a, c, m)
            opened.add(d)
        clean(opened)
        assert len(parts[D] - pegs) >= matching(frozenset(parts[D])) + 1
    else:
        pegs = M | {x for x in V if depth[x] > t}
        opened = {owner[c] for c in U if depth[c] <= t}
        clean(opened)

    while True:
        children = forest()
        ready = {x for d in opened - {D} for x in parts[d]}
        J = (pegs & ready) - L
        T = set(f.values())
        assert M - pegs == R and R.isdisjoint(children)
        assert L <= W <= ready and W & pegs == L and len(R) == len(W)
        assert not any(adj[x] & ((M - R) | L) for x in L)
        assert not any(adj[x] & J for x in J)
        assert J <= V and T <= V
        assert all(len(parts[owner[x]]) > 1 for x in J)
        assert f.keys() <= J and len(f) == len(T) and T <= ready - pegs - W
        assert all(y in adj[x] for x, y in f.items())
        assert all((adj[x] & J) <= f.keys() for x in W | T)
        branches = defaultdict(list)
        for d in opened:
            for m in children.get(d, ()):
                for e in children[m]:
                    branches[label[d, m]].append((m, e))
        assert W.isdisjoint(branches)
        if not branches:
            assert targets <= opened
            break
        old = set(opened)
        c = choose(branches)
        m, d = choose(branches[c])
        y = label[d, m]
        if c in pegs:
            b = c
            if b in f:
                events["A assigned"] += 1
                c = f[b]
            else:
                c = choose(adj[b] & parts[owner[b]])
            jump(m, b, c)
            sweep(m, d, children)
            others = (adj[c] & J) - {b}
            if others:
                events["A restore"] += 1
                i = choose(others)
                jump(i, c, b)
                f.pop(i, None)
            else:
                events["A move"] += 1
                f.pop(b, None)
                f[c] = b
        elif adj[c] & ready & pegs:
            b = choose(adj[c] & ready & pegs)
            jump(y, m, c)
            jump(b, c, m)
            events["B L" if b in L else "B J"] += 1
            f.pop(b, None)
            L.discard(b)
            opened.add(d)
        elif len(branches[c]) >= 2:
            other, e = choose(set(branches[c]) - {(m, d)})
            if other == m:
                events["C same"] += 1
                two(c, m, d, e, children)
            else:
                events["C distinct"] += 1
                jump(y, m, c)
                jump(other, c, m)
                opened.add(d)
                sweep(other, e, children)
        else:
            jump(y, m, c)
            opened.add(d)
            if adj[c] & M & pegs:
                x = choose(adj[c] & M & pegs)
                jump(x, c, m)
                current = forest()
                if x in current:
                    events["C recover"] += 1
                    sweep(x, choose(current[x]), current)
                else:
                    events["C spend"] += 1
                    R.add(x)
                    W.add(c)
            else:
                events["C promote"] += 1
                R.add(m)
                W.add(c)
                L.add(c)
        assert old < opened
        clean(opened - old)

    J = (pegs & C) - L
    cover = (U - J - W - T) | f.keys()
    assert len(cover) == len(U - J) - len(R)
    assert all(x in cover or (adj[x] & U) <= cover for x in U & J)
    assert all(len(parts[d]) == 1 for d in parts.keys() - opened)
    if depth is None:
        assert len(J) + matching(frozenset(parts[D])) + len(cover) + len(R) <= len(C) - 1
    else:
        assert J <= V and all((adj[x] & C) <= U for x in J)
        assert len(J) + len(cover) + len(R) <= len(U)


def exhaustive(n):
    """Compute F directly on every connected labelled graph of order n."""
    all_edges = list(combinations(range(n), 2))
    count = choices = 0
    full = (1 << n) - 1
    for mask in range(1 << len(all_edges)):
        adj = [set() for _ in range(n)]
        for i, (a, b) in enumerate(all_edges):
            if (mask >> i) & 1:
                adj[a].add(b)
                adj[b].add(a)
        reach = {0}
        for _ in range(n):
            more = set().union(*(adj[x] for x in reach)) - reach
            if not more:
                break
            reach.update(more)
        if len(reach) != n:
            continue
        count += 1
        for alpha in range(n - 1, 0, -1):
            candidates = [M for M in combinations(range(n), alpha)
                          if all(y not in adj[x] for x, y in combinations(M, 2))]
            if candidates:
                break
        jumps = [(1 << a | 1 << b, 1 << c)
                 for b in range(n) for a in adj[b] for c in adj[b] if c != a]

        @cache
        def score(p):
            return max((score(p ^ ab ^ c) for ab, c in jumps
                        if p & ab == ab and not p & c), default=p.bit_count())

        value = max(score(full ^ (1 << i)) for i in range(n))
        assert value >= 2 * alpha - n + 1
        for M in candidates:
            prepare(adj, M, seed=mask)
            choices += 1
    return count, choices


def sample(seed, *, deep=False):
    """Generate a rooted tree on components, then add arbitrary extra contacts."""
    rng = Random(seed)
    sizes = [rng.randint(2, 6)] + [rng.randint(1, 5) for _ in range(rng.randint(3, 12))]
    if max(sizes[1:]) == 1:
        sizes[-1] = 2
    C = set(range(sum(sizes)))
    adj = [set() for _ in C]

    def edge(a, b):
        adj[a].add(b)
        adj[b].add(a)

    def center():
        adj.append(set())
        return len(adj) - 1

    groups = []
    start = 0
    for size in sizes:
        group = list(range(start, start + size))
        groups.append(group)
        for v in group[1:]:
            edge(v, rng.randrange(start, v))
        for a, b in combinations(group, 2):
            if rng.random() < 0.15:
                edge(a, b)
        start += size
    first = center()
    contacts = [(rng.choice(groups[0]), first)]
    for i in range(1, len(groups)):
        if i == 1 or rng.random() < 0.15:
            m = first
        elif rng.random() < 0.25:
            m = rng.choice(contacts)[1]
        else:
            m = center()
            contacts.append((rng.choice(rng.choice(groups[1:i])), m))
        contacts.append((rng.choice(groups[i]), m))
    for c, m in contacts:
        edge(c, m)
    # Distinct partners in M for all of C certify maximal cardinality.
    taken = set()
    order = sorted(C)
    rng.shuffle(order)
    for c in order:
        available = sorted(adj[c] - C - taken)
        if available and rng.random() < 0.7:
            m = rng.choice(available)
        else:
            m = center()
            edge(c, m)
        taken.add(m)
    for _ in range(rng.randrange(len(C) + 1)):
        edge(rng.randrange(len(C)), rng.randrange(len(C), len(adj)))
    M = set(range(len(C), len(adj)))
    if not deep:
        prepare(adj, M, contacts, seed)
        return
    depth = {0: 0}
    queue = [0]
    for a in queue:
        for b in adj[a] - depth.keys():
            depth[b] = depth[a] + 1
            queue.append(b)
    for t in (2, 3):
        prepare(adj, M, seed=seed, depth=depth, t=t)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in range(2, 7):
        print(n, *exhaustive(n), flush=True)
    events.clear()
    for seed in range(1000):
        sample(seed)
    print(dict(sorted(events.items())))
