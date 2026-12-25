"""Independent legal-move check. Python 3.12, no third-party packages."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, permutations
from math import comb, factorial, prod


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def board(n, edges):
    adj = [0] * n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return tuple(adj)


def connected(adj):
    seen = 1
    while True:
        more = seen
        for i in vertices(seen):
            more |= adj[i]
        if more == seen:
            return more == (1 << len(adj)) - 1
        seen = more


def graphs(n):
    """Larger side as a sorted list of nonempty binary rows.
    Permute columns, and allow transpose if both sides have equal size.
    The labelled count is the size of that orbit times row orderings.
    """
    for left in range(1, n//2 + 1):
        right = n - left
        masks = range(1 << left)
        images = [[sum(1 << p[i] for i in vertices(r)) for r in masks]
                  for p in permutations(range(left))]
        for rows in combinations_with_replacement(range(1, len(masks)), right):
            if sum(r.bit_count() for r in rows) < n-1:
                continue
            orbit = {tuple(sorted(tab[r] for r in rows)) for tab in images}
            if min(orbit) < rows:
                continue
            if left == right:
                tr = [sum(1 << j for j, r in enumerate(rows) if r >> i & 1)
                      for i in range(left)]
                orbit.update(tuple(sorted(tab[r] for r in tr)) for tab in images)
                if min(orbit) < rows:
                    continue
            edges = [(i, left+j) for j, row in enumerate(rows) for i in vertices(row)]
            adj = board(n, edges)
            if connected(adj):
                orders = sum(factorial(right) // prod(factorial(k) for k in Counter(z).values())
                             for z in orbit)
                yield adj, orders * comb(n, left) // (1 + (left == right))


@cache
def connected_coloured(n):
    """Count labelled connected graphs with a proper ordered two-colouring."""
    all_colours = lambda k: sum(comb(k, i) << (i*(k-i)) for i in range(k+1))
    return all_colours(n) - sum(comb(n-1, j-1) * connected_coloured(j) * all_colours(n-j)
                                for j in range(1, n))


def inspect(adj, roots):
    n = len(adj)
    full = (1 << n) - 1
    jumps = [((1 << i) | (1 << j), 1 << k)
             for j, neighbours in enumerate(adj)
             for i, k in permutations(vertices(neighbours), 2)]

    @cache
    def alpha(mask):
        if not mask:
            return 0
        b = mask & -mask
        return max(alpha(mask ^ b), 1 + alpha((mask ^ b) & ~adj[b.bit_length()-1]))

    @cache
    def matching(mask):
        if not mask:
            return 0
        b = mask & -mask
        return max([matching(mask ^ b)] +
                   [1 + matching(mask ^ b ^ (1 << j))
                    for j in vertices(mask & adj[b.bit_length()-1])])

    a = alpha(full)
    nu = matching(full)
    if a + nu != n:
        raise ValueError(adj)
    exposed = sum(1 << i for i in range(n) if matching(full ^ (1 << i)) == nu)
    neighbours = 0
    for i in vertices(exposed):
        neighbours |= adj[i]
    colour = [0, 0]
    todo = [0]
    colour[0] = 1
    for i in todo:
        t = int(bool(colour[0] >> i & 1))
        for j in vertices(adj[i] & ~(colour[0] | colour[1])):
            colour[t] |= 1 << j
            todo.append(j)
    d = full & ~(exposed | neighbours)
    goal = [exposed | (c & d) for c in colour]
    if any(alpha(m) != a or m.bit_count() != a for m in goal):
        raise ValueError((adj, goal))

    @cache
    def rank(extra, holes):
        if not extra or not holes:
            return 0
        b = extra & -extra
        return max([rank(extra ^ b, holes)] +
                   [1 + rank(extra ^ b, holes ^ (1 << j))
                    for j in vertices(holes & adj[b.bit_length()-1])])

    @cache
    def score(p):
        return tuple((p & t).bit_count() - 2*((p & ~t).bit_count() - rank(p & ~t, t & ~p))
                     for t in goal)

    @cache
    def solve(p):
        out = [solve(p ^ take ^ put) for take, put in jumps if p & take == take and not p & put]
        if not out:
            if alpha(p) != p.bit_count():
                raise ValueError((adj, p))
            return p.bit_count(), *score(p)
        return tuple(map(max, zip(*out, (0, *score(p)))))

    results = []
    for h in roots:
        f, s, t = solve(full ^ (1 << h))
        if 2*f < a-1 or max(s, t) > f:
            raise ValueError((adj, h, a, f, s, t))
        results.append((a, f, s, t))
    for func in (alpha, matching, rank, score, solve):
        func.cache_clear()
    return results


def main():
    print("n boards labelled holes cyclic_holes equality cyclic_equality ordinary_short")
    for n in range(2, 10):
        boards = labelled = eq = ceq = cy = short = 0
        for adj, copies in graphs(n):
            boards += 1
            labelled += copies
            cyclic = sum(s.bit_count() for s in adj) >= 2*n
            cy += cyclic*n
            for a, f, s, t in inspect(adj, range(n)):
                eq += 2*f == a-1
                ceq += cyclic and 2*f == a-1
                short += s+t < a-1
        if 2*labelled != connected_coloured(n):
            raise ValueError((n, labelled))
        print(n, boards, labelled, boards*n, cy, eq, ceq, short, flush=True)

    # A square attached to a path. Ordinary targets need not suffice.
    for n, expected in [(9, (5, 2, 2, 2)), (11, (6, 3, 2, 2))]:
        edges = [(i, i+1) for i in range(n-1)] + [(n-4, n-1)]
        result = inspect(board(n, edges), [1])[0]
        if result != expected:
            raise ValueError((n, result))
        print("square", n, result)


if __name__ == "__main__":
    main()
