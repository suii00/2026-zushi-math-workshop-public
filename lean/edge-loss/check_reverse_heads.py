"""Exact upper bound for a two-peg increase from a deleted head edge.

Uses only Python 3.12 and short_price.py.  Rooted DFS trees of H=G-e
are extended by chords.  Enumerate only branches that can still destroy
all successful terminal sets or decrease the restricted optimum of H.
"""

from functools import cache
from itertools import combinations, permutations

from short_price import ZERO, ONE, PHI, add, less, price


def power(i):
    a, b = ONE
    while i < 0:
        a, b, i = b-a, a, i+1
    while i > 0:
        a, b, i = b, a+b, i-1
    return a, b


@cache
def trees(n):
    def forests(size, lower):
        if not size:
            yield ()
        for k in range(1, size+1):
            for t in trees(k):
                if t >= lower:
                    for rest in forests(size-k, t):
                        yield (t,) + rest

    return tuple(forests(n-1, ()))


def numbered(t):
    edges, optional = set(), set()
    def visit(t, i, above):
        if above:
            edges.add((above[-1], i))
            optional.update((a,i) for a in above[:-1])
        j = i+1
        for child in t:
            j = visit(child, j, above+[i])
        return j

    visit(t, 0, [])
    return edges, optional


def masks(bits):
    while bits:
        v = bits & -bits
        yield v.bit_length()-1
        bits -= v


@cache
def tables(n):
    # Bit s of a bitset denotes the occupation whose mask is s.
    at = [0]*n
    size = [0]*(n+1)
    for s in range(1 << n):
        size[s.bit_count()] |= 1 << s
        for i in masks(s):
            at[i] |= 1 << s
    pair = {(i,j): at[i]&at[j] for i,j in combinations(range(n),2)}
    return at, size, pair


def inside(s, e):
    i,j = e
    return s >> i & s >> j & 1


def independent(n, edges, sigma=0):
    at, _, pair = tables(n)
    states = (1 << (1 << n))-1
    if sigma:
        states &= ~at[0]
    for edge in edges:
        states &= ~pair[edge]
    return states


def largest(n, states):
    size = tables(n)[1]
    return max(k for k in range(n+1) if states & size[k])


def successes(n, edges, h):
    # Upper programs from ShortPrice.md at T <= phi^(-6).
    m = n+h
    full = (1 << m)-1
    at, _, _ = tables(m)
    graph = [[] for _ in range(m)]
    extended = edges | {(0,n)} | {(i-1,i) for i in range(n+1,m)}
    indep = independent(m, extended)
    for i,j in extended:
        graph[i].append(j)
        graph[j].append(i)
    jumps = [(at[i]&at[j]&~at[k], (1 << k)-(1 << i)-(1 << j))
             for j,N in enumerate(graph) for i,k in permutations(N,2)]

    def close(states):
        while True:
            old = states
            for src, step in jumps:
                v = states & src
                states |= v << step if step > 0 else v >> -step
            if states == old:
                return states

    x, y = m-1, m-2 if h > 1 else 0

    def fill(states):
        return close((states & ~at[x]) << (1 << x))

    def supply(states):
        return close((states & at[x] & ~at[y]) >> ((1 << x)-(1 << y)))

    start = close(sum(1 << (full ^ (1 << i)) for i in range(m)))
    one_R = close(1 << (full ^ (1 << x) ^ (1 << y)))
    good = (one_R & ~at[x]) | (fill(start) & at[x])
    stack = [(add(PHI,PHI), fill(fill(start))),
             (add(ONE,PHI), fill(supply(start)) | supply(fill(start)))]
    bound = ZERO if n <= 7 else power(n-9+h)
    limits = [add(bound, t) for t in (ONE, PHI)]
    while stack:
        cost, states = stack.pop()
        if not states or less(limits[1], cost):
            continue
        good |= states & (at[x] if less(limits[0], cost) else -1)
        if not less(limits[1], add(cost, ONE)):
            stack.append((add(cost, ONE), supply(states)))
        if not less(limits[1], add(cost, PHI)):
            stack.append((add(cost, PHI), fill(states)))

    result = [{}, {}]
    for s in masks(good & indep):
        u, p = s & ((1 << n)-1), s >> x
        for sigma in (0,1):
            q = (sigma-h) % 2
            k = s.bit_count()+(q+1-p)//2-(h+q)//2-sigma
            result[sigma][u] = max(result[sigma].get(u,-1), k)
    return result


def check(n, edges, optional, e, stats, misses, parities=(0,1)):
    stats[0] += 1
    if sum(0 in v for v in edges | optional | {e}) < 2:
        return
    _, size, pair = tables(n)
    possible = {}
    for sigma in parities:
        low = largest(n, independent(n, edges | optional | {e}, sigma))
        both = independent(n, edges, sigma) & pair[e]
        sizes = {a: both & size[a] for a in range(low+1,n+1) if both & size[a]}
        if sizes:
            possible[sigma] = sizes
    if not possible:
        return

    stats[1] += 1
    one = successes(n, edges | {e}, 1)
    two = None
    for sigma, sizes in possible.items():
        pending = []
        for a, targets in sizes.items():
            for witness in masks(targets):
                allow = {v for v in optional if not inside(witness,v)}

                def safe(rows):
                    return any(k >= a-1 and not any(inside(u,v) for v in allow)
                               for u,k in rows[sigma].items())

                if safe(one):
                    continue
                if two is None:
                    two = successes(n, edges | {e}, 2)
                if not safe(two):
                    pending.append(a)
                    break
        if not pending:
            continue

        # Every unresolved completion has alpha_sigma(H) <= max(pending).
        goals = {u for rows in (one,two) for u,k in rows[sigma].items()
                 if k >= max(pending)-1}
        if not goals:
            states = independent(n, edges, sigma)
            best = states & size[largest(n,states)]
            # A current maximum of H missing an end of e must disappear.
            goals = set(masks(best & ~pair[e]))
        if goals:
            choices = min(({v for v in optional if inside(u,v)}
                           for u in goals), key=len)
        else:
            misses.add((tuple(sorted(edges)), e, sigma))
            choices = optional  # still check every strict extension

        rest = optional
        for v in sorted(choices):
            rest = rest - {v}
            check(n, edges | {v}, rest, e, stats, misses, (sigma,))


def run(n):
    stats, misses = [0,0], set()
    for t in trees(n):
        edges, optional = numbered(t)
        for e in combinations(range(n),2):
            if e not in edges:
                check(n, edges, optional - {e}, e, stats, misses)
    print(n, len(trees(n)), *stats, len(misses), flush=True)
    return misses


def verify(case, a, expected):
    edges, e, sigma = case
    n = max(max(v) for v in edges)+1
    for i, graph in enumerate((set(edges), set(edges) | {e})):
        assert largest(n, independent(n, graph, sigma)) == a-i
        val, h = price((n,graph), sigma, 0)
        print(n, 'HG'[i], sigma, a-i, val, h, flush=True)
        assert val == expected[i] and h == 1


if __name__ == '__main__':
    lower = (((0,1),(0,2),(0,3),(3,4),(4,5),(5,6),(6,7)), (1,2), 1)
    other = (((0,1),(1,2),(1,3),(3,4),(4,5),(5,6),(5,8),(6,7),(8,9)), (0,2), 0)
    verify(lower, 5, [ZERO, power(-1)])
    verify(other, 6, [power(3), power(2)])
    branch = ((0,1),(1,2),(2,3),(2,4),(4,5),(5,6),(6,7),(6,9),(7,8),(9,10))
    longer = {(tuple(sorted(branch+extra)), (1,3), 1) for extra in ((), ((0,3),))}
    for case in sorted(longer):
        verify(case, 6, [power(4), power(3)])
    for n in range(3,12):
        assert run(n) == {10: {other}, 11: longer}.get(n, set())
