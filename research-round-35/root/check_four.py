"""Direct play on all connected labelled graphs of orders 2 through 6."""
from collections import deque
from itertools import combinations
from functools import cache


def inspect(n, edges):
    vertices = list(range(n))
    full = (1 << n) - 1
    adj = [set() for _ in vertices]
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    seen = {0}
    todo = [0]
    while todo:
        for v in adj[todo.pop()] - seen:
            seen.add(v)
            todo.append(v)
    if len(seen) != n:
        return (0,) * 11

    # A partial matching from left copies to right copies. Excluding
    # an edge removes both directed copies. Its size models twice nu*.
    def twins(exclude=None):
        mate = {}

        def visit(x, used):
            for y in adj[x]:
                if y in used or (min(x, y), max(x, y)) == exclude:
                    continue
                used.add(y)
                if y not in mate or visit(mate[y], used):
                    mate[y] = x
                    return True
            return False

        return sum(visit(v, set()) for v in vertices)

    independent = []
    alpha = delta = delta2 = 0
    core = kernel = full
    for s in range(full + 1):
        nbr = set().union(*(adj[v] for v in vertices if s >> v & 1))
        if any(s >> v & 1 for v in nbr):
            continue
        independent.append(s)
        size, gap = s.bit_count(), s.bit_count() - len(nbr)
        if size > alpha:
            alpha, core = size, full
        if size == alpha:
            core &= s
        if gap > delta:
            delta, kernel = gap, full
        if gap == delta:
            kernel &= s
        delta2 = max(delta2, gap - len(nbr))
    tau = n - alpha
    double = twins()
    assert double == n - delta

    @cache
    def matching(s):
        if not s:
            return 0
        x = (s & -s).bit_length() - 1
        rest = s ^ (1 << x)
        return max([matching(rest)] + [1 + matching(rest ^ (1 << y))
                                      for y in adj[x] if rest >> y & 1])

    # Propagate maxima backwards from every independent set. An inverse
    # jump adds one peg, so visiting masks in order of size suffices.
    value = [-1] * (full + 1)
    for s in independent:
        value[s] = s.bit_count()
    for s in sorted(range(full), key=int.bit_count):
        assert value[s] >= 0
        for z in vertices:
            if not s >> z & 1:
                continue
            for y in adj[z]:
                if s >> y & 1:
                    continue
                for x in adj[y]:
                    if not s >> x & 1:
                        p = s ^ (1 << x) ^ (1 << y) ^ (1 << z)
                        value[p] = max(value[p], value[s])

    F = value[full ^ 1]
    M = max(value[full ^ 1 ^ (1 << y)] for y in adj[0])
    z = 2 * alpha - 1 - F - M
    assert z <= tau and 2 * z + 1 + delta2 <= n

    # Minimum costs at root 0. O may be played at any time.
    hops = [((1 << x) | (1 << y), 1 << v)
            for y in vertices for x in adj[y] for v in adj[y] if x != v]
    ends = set(independent)

    def minimum(no_d=False, first_d_without_c=False):
        dist = {full: 0}
        queue = deque([full])
        if first_d_without_c:
            queue = deque([full ^ 1])
            dist[full ^ 1] = 1
        while queue:
            s = queue.popleft()
            if s in ends:
                return dist[s]

            def relax(p, cost):
                h = dist[s] + cost
                if p not in dist or h < dist[p]:
                    dist[p] = h
                    if cost:
                        queue.append(p)
                    else:
                        queue.appendleft(p)

            if s & 1:
                if not no_d:
                    relax(s ^ 1, 1)
                for y in adj[0]:
                    relax(s ^ 1 ^ (1 << y), 1)
            elif not first_d_without_c:
                relax(s | 1, 0)
            for pair, dest in hops:
                if s & pair == pair and not s & dest:
                    relax(s ^ pair ^ dest, 1)
        raise AssertionError("no terminal state")

    m = minimum()
    other = minimum(no_d=True)
    d, e = m - tau, other - tau
    assert 2 * d <= z and 2 * e <= tau + 1
    assert 2 * min(n + 1 - F, n - 1 - M) <= 3 * tau + 1
    avoid = not core & 1
    inc = 1 if other == m == minimum(first_d_without_c=True) else 2
    if avoid:
        assert 2 * d + inc <= tau and 2 * e <= tau
    if 2 * d == tau:
        assert kernel & 1 and len(adj[0]) == 1
        assert matching(full ^ 1) == matching(full)
        assert kernel & 1 or double > 2 * matching(full)
        assert (F, M, e) == (alpha - d, alpha - 1 - d, d)
    if 2 * e == tau + 1:
        assert (F, M, d) == (alpha + 1 - e, alpha - 1 - e, e - 1)
    eta = bool(kernel & 1) and len(adj[0]) == 1
    assert 2 * min(n + 1 - F, n - 1 - M) <= 3 * tau + eta
    if (kernel & 1 and not eta) or any(kernel >> v & 1 for v in adj[0]):
        assert 2 * (n - 1 - M) <= 3 * tau
    at_root = 0
    exact = 0
    if kernel & 1 and not eta:
        for y in adj[0]:
            p = value[full ^ (1 << y)]
            q = value[full ^ 1 ^ (1 << y)]
            assert p + q >= 2 * alpha - tau - 1
            at_root += 1
            exact += p + q == 2 * alpha - tau - 1
    selected = 0
    tight = 0
    for x, y in edges:
        if x != 0 or twins((x, y)) != double - 2:
            continue
        selected += 1
        a, b, _ = sorted((F, value[full ^ (1 << y)], value[full ^ 1 ^ (1 << y)]))
        assert a + b >= 2 * alpha - tau - 1
        tight += a + b == 2 * alpha - tau - 1
    return (1, avoid, avoid and inc == 2, 2 * d == tau, 2 * e == tau + 1,
            z == tau, eta, selected, tight, at_root, exact)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions")
    for n in range(2, 7):
        pairs = list(combinations(range(n), 2))
        rows = (inspect(n, [p for i, p in enumerate(pairs) if mask >> i & 1])
                for mask in range(1 << len(pairs)) if mask.bit_count() >= n - 1)
        print(n, *map(sum, zip(*rows)), flush=True)

    # The first odd example of the tree family. Root 0 is the added leaf.
    ex = inspect(9, [(0, 1), (1, 2), (1, 3), (3, 4), (4, 5),
                     (4, 6), (6, 7), (7, 8)])
    assert ex[4] == ex[5] == ex[6] == 1
    print("odd tree", *ex)
    centers = [(0, 1), (0, 4), (0, 7), (1, 2), (1, 3),
               (4, 5), (4, 6), (7, 8), (7, 9)]
    example = inspect(10, centers)
    assert example[-2:] == (3, 3)
    print("three centers", *example)
