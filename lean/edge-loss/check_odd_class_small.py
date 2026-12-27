"""Matching and direct board checks for OddClass.md."""

from itertools import combinations, product

from check_simplicial_pairs_small import bits, clique, numbers, play


def strict_blocks(rows):
    # rows are the neighbours in I of the vertices of Z.
    unions = [0]
    tight = set()
    for j, row in enumerate(rows):
        for s in range(1 << j):
            u = unions[s] | row
            if u.bit_count() <= s.bit_count()+1:
                return None
            if u.bit_count() == s.bit_count()+2:
                tight.add(u)
            unions.append(u)
    return {s for s in tight if not any(s != t and s & t == s for t in tight)}


def missings(rows, full):
    # Enumerate all matchings that cover the rows. Keep a witness
    # for each possible set of exposed columns.
    out = {}
    for match in product(*(list(bits(row)) for row in rows)):
        if len(set(match)) == len(rows):
            out[full-sum(match)] = match
    return out


def forest(rows):
    # Search all choices of two distinct neighbours in each row.
    for selected in product(*(combinations(bits(r), 2) for r in rows)):
        parts = []
        for x, y in selected:
            if any(c & x and c & y for c in parts):
                break
            edge = x | y
            joined = edge
            for c in parts:
                if c & edge:
                    joined |= c
            parts = [c for c in parts if not c & edge]+[joined]
        else:
            return selected
    raise AssertionError(rows)


def small(n, m):
    full = (1 << n)-1
    choices = [s for s in range(full+1) if s.bit_count() >= 2]
    count = same = total = 0
    for rows in product(choices, repeat=m):
        blocks = strict_blocks(rows)
        if blocks is None:
            continue
        count += 1
        missed = missings(rows, full)
        assert missed and all(any(v & u for v in missed) for u in bits(full))
        assert sum(b.bit_count() for b in blocks) == sum(blocks).bit_count()
        blocks.update(bits(full-sum(blocks)))
        owner = {u: b for b in blocks for u in bits(b)}
        for u, v in combinations(bits(full), 2):
            same_block = owner[u] == owner[v]
            assert same_block != any(s & u and s & v for s in missed)
            same += same_block

        selected = forest(rows)
        for b in blocks:
            inside = [x | y for r, (x, y) in zip(rows, selected)
                      if r & b == r]
            assert len(inside)+1 == b.bit_count()
            reached = b & -b
            for _ in range(n):
                for e in inside:
                    if reached & e:
                        reached |= e
            assert b == reached
            total += 1
    return count, same, total


def chain(lengths, join=False):
    g = {}

    def vertex():
        u = 1 << len(g)
        g[u] = 0
        return u

    marks, pairs = [], []
    for k in lengths:
        # Alternating path with k vertices of Z and k+1 of I.
        path = [vertex() for _ in range(2*k+1)]
        x, y = vertex(), vertex()
        cycle = path+[x, y]
        for u, v in zip(cycle, cycle[1:]+cycle[:1]):
            clique(g, (u, v))
        marks.append(path[2*(k//2)])
        pairs.extend((x, y))
    for a, b in zip(marks, marks[1:]):
        z, p = vertex(), vertex()
        for v in (a, b, p):
            clique(g, (z, v))
    if join:
        clique(g, pairs)

    alpha, nu = numbers(g, sum(g))
    assert alpha == sum(lengths)+2*len(lengths)-1
    if not join:
        assert len(g)-alpha-nu == len(lengths)
    f = play(g, sum(g))
    assert alpha >= f and 2*f >= alpha
    return len(g), alpha, nu, f


def three():
    g = {1 << j: 0 for j in range(10)}
    for j in range(3):
        clique(g, [1, 1 << (1+3*j), 1 << (2+3*j), 1 << (3+3*j)])
    a, b = numbers(g, sum(g))
    f = play(g, sum(g))
    assert a == 3 and b == 4 and a <= 2*f
    return len(g), a, b, f


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for n in range(1, 6):
        for m in range(min(n, 4)):
            print("matrix", n, m, *small(n, m))
    for lengths in ((0, 1, 2), (1, 1, 1), (2, 2), (0, 0, 0, 0)):
        print("chain", lengths, chain(lengths))
    print("extra", chain((0, 1, 2), True))
    print("common vertex", three())
