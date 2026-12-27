"""Direct tests for all four parts of round 27. No imports from the proofs."""
from collections import Counter, deque
from functools import cache
from itertools import combinations, permutations, product


def moves(n, edges):
    neighbours = [set() for _ in range(n)]
    for a,b in edges:
        neighbours[a].add(b)
        neighbours[b].add(a)
    jumps = [(1 << a | 1 << b, 1 << c)
             for b,row in enumerate(neighbours) for a,c in permutations(row, 2)]

    def after(s):
        return [s ^ p ^ q for p,q in jumps if s & (p | q) == p]
    return neighbours, after


def exchange():
    total = 0
    pairs = list(combinations(range(4), 2))
    for mask in range(1 << len(pairs)):
        graph = [e for i,e in enumerate(pairs) if mask >> i & 1]
        near, after = moves(4, graph)

        def act(boards, removals):
            pending = list(boards)
            for s in pending:
                for t in after(s):
                    if t not in boards:
                        boards.add(t)
                        pending.append(t)
            if not removals:
                return boards
            r = removals[0]
            return act({s ^ r for s in boards if s & r == r}, removals[1:])

        for x in range(4):
            for y,s in product(near[x], range(16)):
                d = 1 << x
                u = d | 1 << y
                assert act({s}, [d,u]) == act({s}, [u,d])
                total += 1
    assert total == 6144
    print("exchange", total)


def terminals(n, edges):
    _, after = moves(n, edges)
    full = (1 << n)-1

    @cache
    def finish(s):
        return max(map(finish, after(s)), default=s.bit_count())

    ans = [finish(full ^ (1 << i)) for i in range(n)]
    finish.cache_clear()
    return ans


def same_hole():
    # Exactly two extra labelled vertices. Each is in one of the four
    # components left after cutting the square. They may form a triangle.
    square = [(0,1),(1,2),(2,3),(3,0)]
    boards = [[(4,a),(5,b)] for a,b in product(range(4), repeat=2)]
    for a in range(4):
        boards.extend([[(4,5),(4,a)], [(4,5),(5,a)], [(4,5),(4,a),(5,a)]])

    def ends(after, hole):
        todo = [63 ^ (1 << hole)]
        seen = set(todo)
        stop = set()
        for s in todo:
            following = after(s)
            if not following:
                stop.add(s)
            for t in following:
                if t not in seen:
                    seen.add(t)
                    todo.append(t)
        return stop

    cases = changed = 0
    for extra in boards:
        _, before = moves(6, square+extra)
        _, opened = moves(6, square[1:]+extra)
        for hole in range(6):
            old = ends(before, hole)
            for s in ends(opened, hole):
                assert {s, s & ~1, s & ~2} & old
                changed += s not in old
                cases += 1
    assert (len(boards), cases, changed) == (28, 620, 78)
    print("same hole", len(boards), cases, changed)


def square():
    edges = [(0,6),(6,7),(7,1),(1,0),(0,2),(2,8),(8,3),(3,9),
             (9,1),(1,10),(10,4),(4,11),(11,5),(0,12),(2,13),(5,14)]
    for n in range(15, 18):
        if n == 16:
            edges.append((2,15))
        if n == 17:
            edges.extend([(8,16),(13,16)])
        a = max(terminals(n, edges))
        b = max(terminals(n, [e for e in edges if e != (6,7)]))
        assert (a,b) == ((7,9) if n == 15 else (8,10))
        print("square", n, a, b)


def cost(n, edges):
    near, after = moves(n, edges)
    full = (1 << n)-1
    pairs = [1 << a | 1 << b for a,b in edges]
    independent = {s for s in range(full+1) if all(s & p != p for p in pairs)}
    alpha = max(map(int.bit_count, independent))
    ordinary = [after(s) for s in range(full+1)]
    for root in range(n):
        bit = 1 << root
        dist = {full:0}
        todo = deque([(full,0)])
        while todo:
            s,h = todo.popleft()
            if dist[s] < h:
                continue
            if s in independent:
                yield h+alpha-n
                break
            if s & bit:
                # D, and for each neighbour either U or L.
                unit = ordinary[s] + [s ^ bit] + [s ^ bit ^ (1 << i) for i in near[root]]
            else:
                unit = ordinary[s]
                if dist.get(s | bit, h+1) > h:
                    dist[s | bit] = h
                    todo.appendleft((s | bit, h))
            for t in unit:
                if dist.get(t,h+2) > h+1:
                    dist[t] = h+1
                    todo.append((t,h+1))
        else:
            raise AssertionError("No independent target")


def leaves():
    core = sorted(set(combinations(range(5),2)) - {(0,1),(2,3)})
    tally = Counter()

    def test(branches):
        edges = core.copy()
        n = 5
        for a, length in branches:
            for _ in range(length):
                edges.append((a,n))
                a,n = n,n+1
        assert len(edges)-n+1 == 4
        assert sum(sum(v in e for e in edges) == 1 for v in range(n)) == 2
        values = list(cost(n, edges))
        assert len(values) == n and max(values)*5 <= n
        tally.update(values)

    for a,b,i,j in product(range(5), range(5), [1,2], [1,2]):
        test([(a,i),(b,j)])
    for a,h,i,j in product(range(5), [1,2], [1,2], [1,2]):
        test([(a,h),(4+h,i),(4+h,j)])
    assert tally == {-2:14, -1:929, 0:235, 1:2}
    print("two leaves", sum(tally.values()), sorted(tally.items()))


def half():
    # Three K4s, three two-edge arms, one common centre.
    graph = [e for j in (0,4,8) for e in combinations(range(j,j+4),2)]
    graph.extend([(0,12),(4,13),(8,14),(12,15),(13,15),(14,15)])
    # At most one from each K4 and at most three from the central star.
    independent = {1,5,9,12,13,14}
    assert all(not independent.issuperset(e) for e in graph)
    # Deleting the centre leaves three odd components, ruling out eight edges.
    matching = [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,15)]
    assert all(e in graph for e in matching) and len(set().union(*matching)) == 14
    f = max(terminals(16,graph))
    assert f == 6 and 16-len(independent)-len(matching) == 3
    print("three pairs", len(independent), len(matching), f)

    # Family C with k=5, hole z=0. The vertices are ordered along the path.
    tree = [(i,i+1) for i in range(12)] + [(0,13)] + [(2*i,12+i) for i in range(2,6)]
    pairs = [(0,13),(2,3),(4,14),(6,15),(8,16),(10,17),(11,12)]
    assert all(e in tree for e in pairs) and len(set().union(*pairs)) == 14
    starts = terminals(18,tree)
    assert (starts[0],max(starts)) == (5,11)
    print("fixed hole", starts[0], max(starts))


def nim():
    # Keep earlier losing pairs indexed by the other four heaps.
    # Lexicographic order refines the move order on this rectangular box.
    seen = [{} for _ in range(6)]
    solutions = {}
    for piles in product(range(2),range(85),range(2),range(58),range(2),range(66)):
        for i in range(6):
            a,b,c,d,e,f = piles[i:]+piles[:i]
            row = seen[i].get((c,d,e,f), ())
            if any(x <= a and y <= b for x,y in row):
                break
        else:
            for i in range(6):
                a,b,c,d,e,f = piles[i:]+piles[:i]
                seen[i].setdefault((c,d,e,f), []).append((a,b))
            a,b,c,h,e,y = piles
            if a == c == e == 1:
                assert (h,y) not in solutions
                solutions[h,y] = b
                assert abs(h-y) <= b <= h+y
    assert solutions[57,65] == 84
    checked = 0
    for gap in range(7, 51):
        m = 1 << (gap+1).bit_length()
        for h in range(m, min(58,66-gap)+1, m):
            if h+gap < 66 and h < 58 and 2*h+gap <= 84:
                assert (h,h+gap) in solutions
                checked += 1
    assert (len(solutions), checked) == (3141, 22)
    print("six heaps", len(solutions), solutions[57,65], checked)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python 3.12 without optimizations")
    exchange()
    same_hole()
    square()
    leaves()
    half()
    nim()
