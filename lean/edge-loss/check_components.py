"""Check the occupied-component construction and both distance bounds."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product


def connected(adj, v):
    if not v:
        return False
    done, waiting = set(), [min(v)]
    while waiting:
        x = waiting.pop()
        if x in done:
            continue
        done.add(x)
        waiting.extend(adj[x] & v - done)
    return done == v


def component_count(adj, part):
    remaining = set(part)
    count = 0
    while remaining:
        count += 1
        stack = [min(remaining)]
        while stack:
            x = stack.pop()
            if x in remaining:
                remaining.remove(x)
                stack.extend(adj[x] & remaining)
    return count


def finish(adj, start, stats, special=None):
    """special=(c,d,m,n) marks two provisionally isolated pegs."""
    p = set(start)
    holes = set(range(len(adj))) - p
    assert holes

    def jump(a, b, c):
        assert len({a, b, c}) == 3 and a in adj[b] and c in adj[b]
        assert a in p and b in p and c not in p
        p.remove(a)
        p.remove(b)
        p.add(c)
        stats["jumps"] += 1

    def inside(domain):
        assert connected(adj, domain) and domain - p
        while True:
            move = next(((min(adj[b] & p & domain), b, min(adj[b] & domain - p))
                         for b in sorted(p & domain)
                         if adj[b] & p & domain and adj[b] & domain - p), None)
            if move is None:
                assert not any(adj[b] & p & domain for b in domain & p)
                return
            jump(*move)

    unseen = set(p)
    parts = []
    if special:
        c, d, m, n = special
        assert {c, d} <= p and {m, n} <= holes and m != n
        assert m in adj[c] and n in adj[d] and adj[c] & p == {d} and adj[d] & p == {c}
        assert not adj[m] & adj[n]
        unseen -= {c, d}
        parts.extend(({c}, {d}))
    while unseen:
        todo, comp = [min(unseen)], set()
        while todo:
            x = todo.pop()
            if x in unseen:
                comp.add(x)
                unseen.remove(x)
                todo.extend(adj[x] & unseen)
        if special and len(comp) > 1:
            assert not comp & (adj[m] | adj[n])
        parts.append(comp)
    k = len(parts)
    active = {i for i, part in enumerate(parts) if len(part) > 1}
    contacts = {i: {z for v in parts[i] for z in adj[v] & holes} for i in active}
    reserve = set()
    owner = set()
    for part in parts:
        if len(part) == 1:
            reserve.update(part)
    for i in sorted(active):
        assert contacts[i]

    def entry(i, z):
        v = min(adj[z] & parts[i])
        s = min(adj[v] & parts[i])
        return s, v, z

    for i, j in combinations(sorted(active), 2):
        both = contacts[i] & contacts[j]
        if i not in active or j not in active or not both:
            continue
        active -= {i, j}
        z = min(both)
        a, v, _ = entry(i, z)
        _, w, _ = entry(j, z)
        jump(a, v, z)
        jump(w, z, v)
        for r in [i, j]:
            inside(parts[r])
            assert parts[r] & p
            reserve.update(parts[r] & p)
        stats["common"] += 1

    dest = {i: min(contacts[i]) for i in active}
    for i, j in combinations(sorted(active), 2):
        if i not in active or j not in active or dest[i] not in adj[dest[j]]:
            continue
        active -= {i, j}
        if len(parts[i]) < len(parts[j]):
            i, j = j, i
        jump(*entry(i, dest[i]))
        _, w, _ = entry(j, dest[j])
        jump(*entry(j, dest[j]))
        jump(dest[i], dest[j], w)
        inside(parts[i])
        inside(parts[j])
        assert parts[j] & p
        stats["adjacent"] += 1

    for i in sorted(active):
        z = dest[i]
        s, v, _ = entry(i, z)
        others = (adj[z] & p) - parts[i]
        assert others <= reserve
        jump(s, v, z)
        if others:
            x = min(others)
            jump(x, z, v)
            reserve.remove(x)
            inside(parts[i])
            assert parts[i] & p
            stats["external"] += 1
        else:
            inside(parts[i] | {z})
            assert (parts[i] | {z}) & p
            owner.add(z)
            stats["free"] += 1

    if special:
        assert {m, n} <= holes - p
        if not {c, d} <= p:
            stats["pair used"] += 1
        elif adj[m] & p == {c}:
            assert 2*len(p) >= k+2
            jump(d, c, m)
            stats["one"] += 1
        elif adj[n] & p == {d}:
            assert 2*len(p) >= k+2
            jump(c, d, n)
            stats["one"] += 1
        else:
            assert (adj[m] | adj[n]) & p <= reserve | owner
            assert 2*len(p) >= k+4
            z = min((adj[m] & p) - {c})
            jump(d, c, m)
            jump(z, m, c)
            stats["two"] += 1

    assert not any(adj[x] & p for x in p)
    assert 2*len(p) >= k
    stats["equality"] += 2*len(p) == k
    return len(p)


def exhaustive(n, stats):
    v = set(range(n))
    edges = list(combinations(range(n), 2))
    total = states = tests = 0
    for mask in range(1 << len(edges)):
        adj = [set() for _ in v]
        for i, (x, y) in enumerate(edges):
            if mask >> i & 1:
                adj[x].add(y)
                adj[y].add(x)
        if not connected(adj, v):
            continue
        total += 1
        moves = [(1 << a | 1 << b, 1 << c)
                 for b in v for a, c in permutations(adj[b], 2)]

        @cache
        def best(state):
            return max((best(state ^ x ^ z) for x, z in moves
                        if state & x == x and not state & z), default=state.bit_count())

        full = (1 << n)-1
        indep = []
        for state in range(1, full):
            p = {x for x in v if state >> x & 1}
            if any(adj[x] & p for x in p):
                score = finish(adj, p, stats)
                assert score <= best(state)
                states += 1
            else:
                indep.append(p)
        for target in indep:
            outside = v - target
            bound = min(component_count(adj, target | x) for x in indep if x <= outside)
            bound = min(len(target), bound)
            for h in v:
                assert 2*best(full ^ (1 << h)) >= bound
                tests += 1
    print(n, total, states, tests, dict(stats), flush=True)


def special_test(n, stats):
    """Fixed c,d,m,n plus all remaining edges and at most two new holes."""
    extras = set(range(4, n))
    vertices = set(range(n))
    cases = 0
    for r in range(min(len(extras), 2) + 1):
        vacant = set(range(n-r, n))
        start = vertices - vacant - {2, 3}
        optional = list(combinations(extras, 2)) + list(product((0, 1), vacant))
        for mask in range(1 << len(optional)):
            base = [{1, 2}, {0, 3}, {0}, {1}] + [set() for _ in extras]
            for i, (a, b) in enumerate(optional):
                if mask >> i & 1:
                    base[a].add(b)
                    base[b].add(a)
            eligible = sorted(x for x in extras if x in vacant or not base[x] & start)
            for assignments in product((None, 2, 3), repeat=len(eligible)):
                adj = [p.copy() for p in base]
                for x, y in zip(eligible, assignments):
                    if y is not None:
                        adj[x].add(y)
                        adj[y].add(x)
                if connected(adj, vertices):
                    finish(adj, start, stats, (0, 1, 2, 3))
                    cases += 1
    print("pair", n, cases, dict(stats), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    totals = Counter()
    for size in range(2, 7):
        exhaustive(size, totals)
    special_stats = Counter()
    for size in range(4, 9):
        special_test(size, special_stats)
