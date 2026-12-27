"""Verification of StarMatching.md, using Python 3.12 only."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from random import Random


def deficiency(g, s, k):
    return max(sum(s[i]-2*k[i] for i in a)-sum(s[i] for i in b)
               for m in range(1 << len(g))
               for a in [{i for i in range(len(g)) if m >> i & 1}]
               for b in [set().union(*(g[i] for i in a))] if not a & b)


def pairing(g, s, k, stats):
    # Directed flow on two layers; indices on the right are shifted by n.
    n = len(g)
    cap = Counter()
    links = [set() for _ in range(2*n+2)]
    source, sink = 2*n, 2*n+1

    def arc(i, j, v):
        links[i].add(j)
        links[j].add(i)
        cap[i, j] = v

    for i in range(n):
        arc(source, i, s[i])
        arc(n+i, sink, s[i])
        arc(i, n+i, 2*k[i])
        for j in g[i]:
            arc(i, n+j, sum(s)+1)

    def augment(i, seen, f):
        if i == sink:
            return f
        seen.add(i)
        for j in links[i]:
            if j not in seen and cap[i, j]:
                x = augment(j, seen, min(f, cap[i, j]))
                if x:
                    cap[i, j] -= x
                    cap[j, i] += x
                    return x
        return 0

    while augment(source, set(), sum(s)):
        pass
    z = [cap[source, i]+cap[n+i, sink] for i in range(n)]
    d = deficiency(g, s, k)
    assert sum(z) == 2*d
    special = next((i for i in range(n) if z[i]), -1)
    pairs = Counter()
    odd = [set() for i in range(n+1)]
    for i in range(n):
        for j in g[i]:
            if i >= j:
                continue
            a = cap[n+i, j]+cap[n+j, i]
            pairs[i, j] = a//2
            if a & 1:
                odd[i].add(j)
                odd[j].add(i)
    for i in range(n):
        if len(odd[i]) % 2:
            odd[i].add(n)
            odd[n].add(i)
    for u in [n, *range(n)]:
        if not odd[u]:
            continue
        if u == special:
            u = min(odd[u])
        stack, circuit = [u], []
        while stack:
            i = stack[-1]
            if odd[i]:
                j = odd[i].pop()
                odd[j].remove(i)
                stack.append(j)
            else:
                circuit.append(stack.pop())
        stats['odd cycles' if u != n and len(circuit) % 2 == 0 else 'trails'] += 1
        for i, j in zip(circuit[1::2], circuit[2::2]):
            if n not in (i, j):
                pairs[min(i, j), max(i, j)] += 1
    local = [s[i]-sum(x for p, x in pairs.items() if i in p) for i in range(n)]
    assert all(v >= 0 for v in local)
    assert all(2*(local[i]-2*k[i]) <= z[i]+2-(i == special) for i in range(n))
    return +pairs, local, d


def plan(g, s, k, h, stats):
    pairs, local, delta = pairing(g, s, k, stats)
    n = len(g)
    q = set(range(n))-{h}
    seen = {h}
    ops = [('at', h)]
    while True:
        for (i, j), t in list(pairs.items()):
            if (i in q) != (j in q):
                del pairs[i, j]
                if j not in q:
                    i, j = j, i
                for _ in range(t):
                    ops.extend([('transfer', j, i), ('transfer', i, j)])
        v = {i for i in q-seen if local[i] or any(i in p for p in pairs)}
        if not v:
            break
        options = ((i, j, a) for j in sorted(q) for i in g[j] & q for a in g[j]-q)
        e = next(options, None)
        if e is not None and not pairs[min(e[:2]), max(e[:2])]:
            ops.append(('base', *e))
            q.difference_update(e[:2])
            q.add(e[2])
        else:
            if e is not None:
                _, j, a = e
                stats['ties'] += 1
            else:
                j = min(v)
                a = min(g[j]-q)
            if local[j]:
                local[j] -= 1
            else:
                p = next(p for p in pairs if j in p)
                pairs[p] -= 1
                if not pairs[p]:
                    del pairs[p]
                local[sum(p)-j] += 1
                stats['broken'] += 1
            ops.append(('transfer', j, a))
            q.remove(j)
            q.add(a)
        for j in set(range(n))-seen-q:
            seen.add(j)
            ops.append(('at', j))
    assert not pairs
    loss = sum(max(int(t > 0 and t % 2), (t-2*k[i]+2)//3)
               if t else 0 for i, t in enumerate(local))
    assert 3*loss <= 3*n+delta-(delta > 0)
    return ops, local


def board(g, arms):
    a = [set(t) for t in g]
    groups = [[] for _ in g]
    for i, row in enumerate(arms):
        for r in row:
            x = len(a)
            groups[i].append((x, tuple(range(x+1, x+1+r))))
            a[i].add(x)
            a.append({i, *range(x+1, x+1+r)})
            a.extend({x} for _ in range(r))
    return a, groups


def replay(g, arms, h, stats):
    n = len(g)
    s = list(map(len, arms))
    total = sum(map(sum, arms))
    d0 = deficiency(g, s, [t.count(1) for t in arms])
    a, groups = board(g, arms)
    q = set(range(len(a)))-{h}

    def jump(i, j, u):
        assert i != u and i in a[j] and u in a[j]
        assert i in q and j in q and u not in q
        q.symmetric_difference_update((i, j, u))
        stats['jumps'] += 1

    if h >= n:
        i, t = next((i, t) for i, row in enumerate(groups) for t in row
                    if h == t[0] or h in t[1])
        x, b = t
        if x != h:
            jump(i, x, h)
            groups[i].remove(t)
            h = i
        elif len(groups[i]) >= 2:
            u = next(v for v in groups[i] if v != t)
            jump(u[0], i, h)
            groups[i].remove(u)
            h = i
        elif n > 1:
            h = min(g[i])
            jump(h, i, x)
            jump(b[0], x, i)
            groups[i].remove(t)
        else:
            assert all(not (q & a[j]) for j in q)
            return len(q)
    s = list(map(len, groups))
    k = [sum(len(b) == 1 for x, b in t) for t in groups]
    ops, counts = plan(g, s, k, h, stats)
    singles = {}
    for row in groups:
        row.sort(key=lambda t: len(t[1]))

    def batch(i):
        t = groups[i][:counts[i]]
        del groups[i][:counts[i]]
        while len(t) >= 2 and len(t[0][1]) == 1:
            x, (b,) = t.pop(0)
            y, _ = t.pop()
            jump(b, x, i)
            jump(y, i, x)
        while len(t) >= 2:
            x, b = t.pop()
            y, _ = t.pop()
            jump(b[0], x, i)
            jump(y, i, x)
            if t:
                z, w = t.pop()
                jump(w[0], z, i)
                jump(i, x, b[0])
            else:
                jump(b[1], x, b[0])
        if t:
            singles[i] = t[0]

    for op, i, *p in ops:
        if op == 'base':
            jump(i, *p)
        elif op == 'transfer':
            jump(groups[i].pop()[0], i, p[0])
        else:
            assert i not in q
            batch(i)
    assert not any(groups)

    def settle():
        while True:
            e = next(((i, j, v) for j in range(n) if j in q
                      for i in g[j] & q for v in g[j]-q), None)
            if not e:
                return
            jump(*e)

    settle()
    for i, (x, b) in singles.items():
        if i in q:
            jump(x, i, min(g[i]-q))
            settle()
        else:
            jump(b[0], x, i)
            if g[i] & q:
                jump(min(g[i] & q), i, x)
                if len(b) > 1:
                    jump(b[1], x, b[0])
    for i in range(n):
        if i in q and a[i] & q:
            x = min(a[i] & q)
            jump(i, x, min(a[x]-{i}))
    assert all(not (q & a[j]) for j in q)
    assert len(q) >= total-n-d0//3
    return len(q)


def complete(g, arms, stats):
    a, _ = board(g, arms)
    n = len(a)
    jumps = [(1 << i | 1 << j | 1 << v, 1 << i | 1 << j)
             for j in range(n) for i, v in permutations(a[j], 2)]

    @cache
    def brute(mask):
        best = 0
        for move, test in jumps:
            if mask & move == test:
                best = max(best, brute(mask ^ move))
        return best or mask.bit_count()

    s = [len(t) for t in arms]
    d = deficiency(g, s, [t.count(1) for t in arms])
    limit = sum(map(sum, arms))+len(g)-1-d//3
    for h in range(n):
        f = brute((1 << n)-1-(1 << h))
        value = replay(g, arms, h, stats)
        if len(g) == sum(s) == h == 1:
            assert f == value == n-1
        else:
            assert value <= f <= limit, (g,arms,h,value,f,limit,d)
        stats['sharp upper'] += f == limit
        stats['sharp lower'] += f == sum(map(sum, arms))-len(g)-d//3
        stats['holes'] += 1
    stats['graphs'] += 1
    stats['nodes'] += brute.cache_info().currsize
    brute.cache_clear()


def graph(n, edges):
    g = [set() for _ in range(n)]
    for i, j in edges:
        g[i].add(j)
        g[j].add(i)
    return g


def main():
    stats = Counter()
    for n in range(1, 5):
        edges = list(combinations(range(n), 2))
        for m in range(1 << len(edges)):
            g = graph(n, [v for j, v in enumerate(edges) if (m >> j) & 1])
            seen = {0}
            for _ in range(n-1):
                seen.update(set().union(*(g[i] for i in seen)))
            if len(seen) < n:
                continue
            choices = [(), (1,), (2,), (3,), (1, 1), (1, 2), (2, 2), (1, 1, 1)]
            for arms in product(choices, repeat=n):
                order = n+sum(sum(t)+len(t) for t in arms)
                if 2 <= order <= 13:
                    complete(g, arms, stats)
    print('small', sorted(stats.items()))
    stats = Counter()
    rng = Random(28)
    for n in range(1, 10):
        for _ in range(160):
            g = graph(n, [(i, rng.randrange(i)) for i in range(1, n)] +
                      [e for e in combinations(range(n), 2) if not rng.randrange(3)])
            arms = [tuple(rng.choice((1, 2, 3, 4, 21)) for _ in range(rng.randrange(30)))
                    for i in range(n)]
            order = n+sum(sum(t)+len(t) for t in arms)
            for h in (rng.randrange(n), rng.randrange(order)):
                replay(g, arms, h, stats)
                stats['holes'] += 1
    # Odd cycles with unit parity at every site.
    for n in range(3, 10, 2):
        g = graph(n, [(i, (i+1) % n) for i in range(n)])
        replay(g, [(2,)*13]*n, 0, stats)
    print('large', sorted(stats.items()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    main()
