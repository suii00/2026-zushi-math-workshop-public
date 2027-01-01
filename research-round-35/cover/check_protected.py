"""Brute-force the repair lemma in Protected.md, without the cycle grammar."""

from itertools import combinations, product


def mask(vertices):
    return sum(1 << v for v in vertices)


def optima(n, edges):
    # An independent start is allowed to stop. At other starts test every O.
    neighbors = [set() for _ in range(n)]
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    jumps = [(mask((a, b)), 1 << c) for b in range(n)
             for a, c in product(neighbors[b], repeat=2) if a != c]
    conflicts = [mask(e) for e in edges]
    best = [-1] * (1 << n)
    for p in sorted(range(1 << n), key=int.bit_count):
        if all(p & x != x for x in conflicts):
            best[p] = p.bit_count()
        for source, end in jumps:
            if p & (source | end) == source:
                best[p] = max(best[p], best[p ^ source ^ end])
    return best


def check(n, m, u, w, y):
    # Up to relabeling, match i to b+i for 0<=i<m.
    b = m + u
    white = set(range(b))
    unmatched = set(range(m, b))
    mate = {(i, b + i) for i in range(m)}
    marked = set(range(b, b + w))
    rest = set(range(b + m, n))
    selected = set(range(b + m, b + m + y))
    required = [mask(e) for e in sorted(mate)]
    optional = []
    for a, d in combinations(range(n), 2):
        if (a, d) in mate:
            continue
        if {a, d} <= white or {a, d} <= marked or {a, d} <= selected:
            continue
        if a in white and d in marked:
            continue
        if a in unmatched and d in rest:
            continue
        if a in white and a >= w and d in selected:
            continue
        optional.append((a, d))
    plus, minus = mask(white | marked), mask(rest - selected)
    starts = [(p, (p & plus).bit_count() - (p & minus).bit_count())
              for p in range(1 << n) if all(p & e != e for e in required)]
    graphs = 0
    for bits in range(1 << len(optional)):
        edges = list(mate) + [e for i, e in enumerate(optional) if bits >> i & 1]
        if not rest <= {d for a, d in edges if a in white}:
            continue
        graphs += 1
        best = optima(n, edges)
        for p, lower in starts:
            assert best[p] >= 0 and best[p] >= lower, (n, m, u, w, y, edges, p)
    return graphs, graphs * len(starts)


def main():
    for n in range(3, 7):
        graphs = starts = 0
        for m in range(1, (n - 1) // 2 + 1):
            for u in range(n - 2 * m):
                for w, y in product(range(1, m + 1), range(1, n - 2 * m - u + 1)):
                    a, b = check(n, m, u, w, y)
                    graphs += a
                    starts += b
        print(n, graphs, starts)


if __name__ == "__main__":
    main()
