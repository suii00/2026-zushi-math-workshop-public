"""Check the fixed-hole bound in Complement.md. Python 3.12 standard library."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
from random import Random
from sys import argv


KEEP_PAIRS = __name__ == '__main__' and argv[1:] == ['--keep-pairs']
THROUGH = __name__ == '__main__' and argv[1:] == ['--through']


def prepare(adj, independent, hole, stats, seed=0):
    """Replay the construction for a prescribed hole and an independent set."""
    rng = Random(seed)

    def choose(items):
        return rng.choice(sorted(items))

    vertices = set(range(len(adj)))
    M = set(independent)
    C = vertices - M
    assert not any(adj[m] & M for m in M)
    parts = {}
    unseen = set(C)
    while unseen:
        u = min(unseen)
        reach, todo = {u}, [u]
        while todo:
            more = (adj[todo.pop()] & C) - reach
            reach.update(more)
            todo.extend(more)
        parts[u] = reach
        unseen -= reach
    owner = {x: u for u, comp in parts.items() for x in comp}
    targets = {u for u, comp in parts.items() if len(comp) > 1}
    root = owner.get(hole, hole)
    tree = defaultdict(list)
    for c in C:
        for m in adj[c] & M:
            tree[owner[c]].append((m, c))
            tree[m].append((owner[c], c))
    queue, seen, parent, label = [root], {root}, {}, {}
    for u in queue:
        rng.shuffle(tree[u])
        for v, c in tree[u]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
                parent[v] = u
                label[v] = c
    assert seen == M | parts.keys()

    pegs = vertices - {hole}
    opened, finished = set(), set()
    J, X = set(), set()
    pending = {}
    spent = set()

    def jump(a, b, c):
        assert len({a, b, c}) == 3 and b in adj[a] and c in adj[b]
        assert a in pegs and b in pegs and c not in pegs
        pegs.remove(a)
        pegs.remove(b)
        pegs.add(c)
        stats['jumps'] += 1

    def forest():
        children = defaultdict(set)
        for u in targets - opened:
            while u not in opened and u != root:
                children[parent[u]].add(u)
                u = parent[u]
        return children

    def sweep(m, d, children):
        while True:
            u = label[d]
            options = [w for w in children[d] if label[w] == u]
            if len(parts[d]) != 1:
                if not THROUGH or not options:
                    break
                stats['through'] += 1
            nxt = choose(options)
            jump(nxt, u, m)
            opened.add(d)
            m, d = nxt, choose(children[nxt])
        u = label[d]
        jump(choose(adj[u] & parts[d]), u, m)
        opened.add(d)
        stats['sweep'] += 1

    if hole in M:
        if not targets:
            c = choose(adj[hole])
            pending[c] = hole
            X.add(c)
        else:
            children = forest()
            first = choose(children[hole])
            sweep(hole, first, children)
            parent[hole] = first
            label[hole] = label.pop(first)
            del parent[first]
            root = first
    else:
        opened.add(root)

    while opened - finished:
        d = choose(opened - finished)
        comp = parts[d]
        initial = comp - pegs
        assert 1 <= len(initial) <= 2
        assert len(initial) == 1 or initial <= adj[min(initial)] | {min(initial)}
        assert not (M - pegs) - set(pending.values()) - spent
        children = forest()
        branches = defaultdict(list)
        for m in children[d]:
            for e in children[m]:
                branches[label[m]].append((m, e))

        def use_pair(c):
            (m, e), (w, f) = branches[c].pop(), branches[c].pop()
            y = label[e]
            jump(y, m, c)
            if m == w:
                stats['same'] += 1
                sweep(m, f, children)
                jump(c, m, y)
                sweep(m, e, children)
            else:
                stats['distinct'] += 1
                jump(w, c, m)
                opened.add(e)
                sweep(w, f, children)

        def fill(c):
            m, e = branches[c].pop()
            jump(label[e], m, c)
            opened.add(e)
            return m

        while True:
            live = comp & pegs
            holes = comp - live
            active = {c for c in comp if branches[c]}
            assert all(c in initial and z in initial
                       for c in holes & active for z in adj[c] & holes & active)
            first = [c for c in active & live if adj[c] & holes]
            if first:
                c = choose(first)
                b = choose(adj[c] & holes)
                m, e = branches[c].pop()
                jump(m, c, b)
                sweep(m, e, children)
                while len(branches[c]) >= 2:
                    use_pair(c)
                if branches[c]:
                    stats['A even'] += 1
                    m = fill(c)
                    jump(b, c, m)
                else:
                    stats['A odd'] += 1
                continue
            second = [c for c in active & holes if adj[c] & live]
            if second:
                c = choose(second)
                b = choose(adj[c] & live)
                while len(branches[c]) >= 2:
                    use_pair(c)
                if branches[c]:
                    m = fill(c)
                    jump(b, c, m)
                stats['B'] += 1
                continue
            inside = [(a, b, c) for b in live for a in adj[b] & live
                      for c in adj[b] & holes]
            if inside:
                jump(*choose(inside))
                stats['internal'] += 1
                continue
            break

        assert not (active & live)
        assert not any(adj[j] & (live | active) for j in live)
        J.update(live)
        X.update(live)
        for c in active:
            while len(branches[c]) >= 2:
                use_pair(c)
        singles = {c for c in active if branches[c]}
        pairs = [(c, z) for c in singles for z in adj[c] & singles if c < z]
        assert len(pairs) <= 1
        if pairs and KEEP_PAIRS:
            stats['kept'] += 1
        if pairs and not KEEP_PAIRS:
            if THROUGH:
                assert d == root and hole in M
            c, z = pairs[0]
            spent.add(fill(c))
            m = fill(z)
            jump(c, z, m)
            singles -= {c, z}
            X.add(c)
            stats['edge'] += 1
        for c in singles:
            pending[c] = fill(c)
            X.add(c)
            stats['single'] += 1
        assert not any(branches.values())
        finished.add(d)
        assert not any(forest()[u] for u in finished)

    assert targets <= opened
    isolated = (C & pegs) - J - pending.keys()
    assert all(len(parts[owner[x]]) == 1 for x in isolated)
    J.update(isolated)
    X.update(isolated)
    if KEEP_PAIRS:
        assert C & pegs == X == J | pending.keys()
        assert set(pending.values()) == M - pegs
        assert len(pending) == len(set(pending.values()))
        assert all(c in adj[m] for c, m in pending.items())
        assert all(len(adj[x] & X) <= 1 for x in X)
        assert not any(adj[x] & X for x in J)
        return pegs, J, X
    assert not any(adj[x] & X for x in X)
    assert J <= X <= C
    assert (C & pegs) == J | pending.keys()
    assert len(pending) == len(set(pending.values()))
    assert all(c in adj[m] for c, m in pending.items())
    if THROUGH:
        assert set(pending.values()) <= M - pegs
        assert len(M) == len(pegs & M) + len(pending) + len(spent)
        assert len(spent) <= int(hole in M)
        assert not any(adj[x] & C & pegs for x in pegs & C)
    while True:
        free = [(c, x) for c in pending for x in adj[c] & M & pegs]
        if not free:
            break
        c, x = choose(free)
        jump(x, c, pending.pop(c))
        stats['reuse'] += 1
    assert not any(adj[c] & pegs for c in pending)
    assert len(M - pegs) == len(X - J)
    assert pegs - J == (pegs & M) | pending.keys()
    return pegs, J, X


def exhaustive(n):
    """Compare with all plays, independently evaluating b(C) by brute force."""
    edges = tuple(combinations(range(n), 2))
    V = set(range(n))
    allbits = (1 << n) - 1
    graphs = sets = cases = tight = 0
    stats = Counter()

    def bits(A):
        return sum(1 << i for i in A)

    for mask in range(1 << len(edges)):
        adj = [set() for _ in V]
        for k, (a, b) in enumerate(edges):
            if mask >> k & 1:
                adj[a].add(b)
                adj[b].add(a)
        reach = {0}
        for _ in V:
            reach |= set().union(*(adj[x] for x in reach))
        if reach != V:
            continue
        graphs += 1
        moves = [(1 << a | 1 << b, 1 << c)
                 for b in V for a, c in permutations(adj[b], 2)]

        @cache
        def best(state):
            return max((best(state ^ p ^ h) for p, h in moves
                        if state & p == p and not state & h), default=state.bit_count())

        def match(C, X):
            if not C:
                return 0
            x = min(C)
            return max([match(C - {x}, X)] +
                       [1 + match(C - {x, y}, X)
                        for y in adj[x] & C if x in X or y in X])

        indep = [set(I) for k in range(n + 1) for I in combinations(V, k)
                 if all(b not in adj[a] for a, b in combinations(I, 2))]
        for M in indep:
            if n == 6 and len(M) != len(indep[-1]):
                continue
            C = V - M
            bound = max(len(I) + match(C, I) for I in indep if I <= C)
            assert bound <= min(len(C), 2 * max(len(I) for I in indep if I <= C))
            sets += 1
            for h in V:
                cases += 1
                pegs, J, X = prepare(adj, M, h, stats, mask + h)
                if KEEP_PAIRS:
                    optimum = best(allbits ^ (1 << h))
                    val = best(bits(pegs))
                    assert len(M) <= 3 * val <= 3 * optimum
                    tight += 3 * val == len(M)
                    continue
                estimate = len(pegs & M) - len(J) - match(C, J)
                goal = len(M) - bound
                optimum = best(allbits ^ (1 << h))
                assert goal <= estimate <= best(bits(pegs)) <= optimum
                assert estimate == len(M) - len(X) - match(C, J)
                tight += optimum == goal
    print(n, graphs, sets, cases, tight, flush=True)
    if THROUGH:
        print("steps", stats['through'], "exceptions", stats['edge'], flush=True)


def sample(seed, stats):
    """Large connected graphs with prescribed attachments and variable degrees."""
    rng = Random(seed)
    sizes = [rng.randrange(1, 8) for _ in range(12)]
    adj = [set() for _ in range(sum(sizes))]
    M = set()

    def edge(a, b):
        adj[a].add(b)
        adj[b].add(a)

    start, previous = 0, []
    for size in sizes:
        D = list(range(start, start + size))
        for j, v in enumerate(D):
            if j:
                edge(rng.choice(D[:j]), v)
        for a, b in combinations(D, 2):
            if rng.random() < .18:
                edge(a, b)
        if previous:
            if M and rng.random() < .27:
                m = rng.choice(sorted(M))
            else:
                m = len(adj)
                M.add(m)
                adj.append(set())
                edge(rng.choice(previous), m)
            edge(rng.choice(D), m)
        previous.extend(D)
        start += size
    for c in previous:
        if rng.random() < .75:
            m = len(adj)
            M.add(m)
            adj.append(set())
            edge(c, m)
    for _ in range(rng.randrange(8)):
        edge(rng.choice(previous), rng.choice(sorted(M)))
    prepare(adj, M, rng.randrange(len(adj)), stats, seed)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for n in range(2, 7):
        exhaustive(n)
    totals = Counter()
    for i in range(2000):
        sample(i, totals)
    print(dict(sorted(totals.items())))
