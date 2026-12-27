"""EightRank.md. Canonical form, equality classification and original play."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations
import sys
from check_example import jumps, successors, terminal_counts
from check_seven_eight import counts

XY = (8, 9)


def canonical_board(n, edges):
    # Refine the colour classes, individualize a point if the unresolved
    # vertices of a class are not interchangeable, minimize over all choices.
    g = [set() for i in range(n)]
    for a, b in edges:
        g[a].add(b)
        g[b].add(a)

    def key(blocks):
        while True:
            colour = {x: i for i, vs in enumerate(blocks) for x in vs}
            result = []
            for vs in blocks:
                if len(vs) == 1:
                    result.append(vs)
                    continue
                parts = {}
                for x in vs:
                    sig = tuple(sorted(colour[y] for y in g[x]))
                    parts.setdefault(sig, []).append(x)
                result.extend(parts[k] for k in sorted(parts))
            if len(result) == len(blocks):
                break
            blocks = result
        for i, vs in enumerate(blocks):
            x = vs[0]
            if any(g[x] - {y} != g[y] - {x} for y in vs[1:]):
                return min(key(blocks[:i]+[[u], [v for v in vs if v != u]]+blocks[i+1:])
                           for u in vs)
        p = {v: i for i, v in enumerate(sum(blocks, []))}
        return tuple(sorted((min(p[a],p[b]),max(p[a],p[b])) for a,b in edges))

    return key([list(XY), [i for i in range(n) if i not in XY]])


@cache
def masks(n):
    whole = (1 << (1 << n))-1
    return [(whole // ((1 << (1 << i)) + 1)) << (1 << i) for i in range(n)]


def forward(n, edges):
    # Bit number s encodes occupancy mask s. Play from all n holes together.
    at = masks(n)
    states = sum(1 << ((1 << n)-1-(1 << i)) for i in range(n))
    moves = [(at[i] & at[j] & ~at[k], (1 << k)-(1 << i)-(1 << j))
             for i,j,k in jumps(edges)]
    for size in range(n-1,0,-1):
        live = following = 0
        for mask, shift in moves:
            t = states & mask
            live |= t
            following |= (t << shift) if shift > 0 else (t >> -shift)
        if live != states:
            return size
        states = following
    raise AssertionError('no terminal')


def parse(words):
    return {tuple(map(int,s.split('-'))) for s in words}


# Rank three and two, respectively. Each list gives all edges of G.
LOW = """
0-1 0-2 0-8 0-14 1-3 1-9 1-14 2-10 2-12 3-11 3-15 4-10 4-16 5-11 5-12 6-10 6-13 7-13 7-17 8-9
0-1 0-2 0-8 0-14 1-3 1-9 1-11 2-10 2-13 3-15 4-10 4-16 5-11 5-12 6-12 6-13 7-10 7-17 8-9
""".strip().splitlines()


def arbitrary_leaves(n, g):
    # Every cover of size <=9 contains a minimum cover. A smaller one
    # would extend to a 9-cover from which a vertex can still be omitted.
    v = frozenset(range(n))
    covers = [v-set(z) for z in combinations(range(n),n-9)
              if all(a not in z or b not in z for a,b in g)]
    assert covers and frozenset(range(9)) in covers
    for s in covers:
        assert all(any(s.intersection(e) == {x} for e in g) for x in s)
    # New leaves at 0, none initially occupied. At most 8 after one move.
    paths = jumps(g | {(0,j) for j in range(n,n+8)})
    todo = covers[:]
    seen = set(todo)
    for s in todo:
        assert len(s) >= 2
        for t in successors(paths,s):
            reduced = (t & v) | frozenset(range(n,n+len(t-v)))
            if reduced not in seen:
                seen.add(reduced)
                todo.append(reduced)
    return len(todo)


def equality(n, cost, g, types, hits):
    # Exactly one free type. Each positive-cost type occurs at most
    # once and must add a bit even after including the free type.
    free, = (t for t in types if t.bit_count() == 4)
    positive = [t for t in types if t != free]

    def visit(i,left,union):
        if left == 0:
            if union in hits:
                yield ()
            return
        if left < 0:
            return
        for j in range(i,len(positive)):
            t = positive[j]
            if t & ~union:
                for tail in visit(j+1,left-4+t.bit_count(),union | t):
                    yield (t,) + tail

    for seq in visit(0,cost,free):
        # Seek the fixed permutation in the statement. The vertices
        # outside the ten marked points are described by neighbour masks.
        fixed = {(a,b) for a,b in g if b <= 9}
        groups = [sum(1 << a for a,b in g if b == i) for i in range(10,n)]
        groups.extend(seq)
        for z in permutations(range(2,8)):
            p = (0,1,*z,8,9)
            def move(t):
                return sum(1 << p[j] for j in range(8) if t >> j & 1)
            if move(free) != 60:
                continue
            edges = {tuple(sorted([p[a],p[b]])) for a,b in fixed}
            if edges != {(0,1),(0,2),(0,8),(0,9),(1,3),(1,8),(1,9),(2,3),XY}:
                continue
            q = len(groups)-4
            if sorted(map(move,groups)) == [3]+[60]*q+[64,128,240]:
                yield q
                break
        else:
            raise AssertionError("unknown form")


def main():
    assert counts(8,16) == 2405331936
    lines = iter(sys.stdin)
    cases, examples = {}, {}
    rows, forms = Counter(), Counter()
    total = 0
    for line in lines:
        w = line.split()
        if not w:
            continue
        if w[0] == 'core':
            n,cost = map(int,w[1:3])
            g = parse(w[3:])
            assert len(g) - n + 1 == 3*n - 38 + cost
            t,u = next(lines).split(),next(lines).split()
            assert (t[0],u[0]) == ('types','unions')
            forms.update(equality(n,cost,g,list(map(int,t[1:])),set(map(int,u[1:]))))
            total += 1
        if w[0] == 'hit':
            assert w[1] == '17'
            g = parse(w[2:])
            assert len(g) == len(w)-2 and XY in g
            rank = len(g)-16
            rows[rank] += 1
            cases[canonical_board(17,g)] = g
            examples.setdefault(rank,g)
    assert total == 136 and forms == {1:4,2:72,3:60}
    assert rows == dict(enumerate([72,952,5456,15092,19785,19547,15238,7760,2296,320],4))
    types = Counter(len(g)-16 for g in cases.values())
    assert types == dict(enumerate([4,42,191,375,346,192,74,24,5,1],4))
    print("equality", sorted(forms.items()))
    print("orders 17", sum(rows.values()), len(cases), sorted(types.items()), flush=True)
    for g in cases.values():
        assert (forward(17,g), forward(17,g-{XY})) == (7,9)
    print("original play", len(cases), flush=True)
    for i,line in enumerate(LOW):
        examples[3-i] = parse(line.split())
    for rank in range(2,13):
        n = 18 if rank < 4 else 17
        g = examples[rank]
        assert len(g) == rank+n-1 and {(0,1),(0,8),(1,9),XY} <= g
        assert all(a < b < n for a,b in g)
        assert all(a < 8 for a,b in g-{XY})
        seen = {0}
        for _ in range(n):
            for edge in g-{XY}:
                if seen.intersection(edge):
                    seen.update(edge)
        assert len(seen) == n
        assert 1 in terminal_counts(jumps(g-{XY}), [frozenset(range(8))])
        assert (forward(n,g),forward(n,g-{XY})) == (n-10,n-8)
        print(rank,n,arbitrary_leaves(n,g)," ".join(f"{a}-{b}" for a,b in sorted(g)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    main()
