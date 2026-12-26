"""Direct checks of the repair rule and rooted graph families in CactusEars.md."""

from collections import Counter
from itertools import combinations_with_replacement

from check_small_fans import roots, tree
from check_unicyclic_small import solve_component


def repair():
    count = 0
    for mask in range(64):
        occupied = {v for v in range(6) if mask >> v & 1}
        if any(v+1 in occupied for v in occupied):
            continue
        for filled in (0, 1):
            p = occupied | ({6} if filled else set())
            cost = 0 if 5 not in p else 1 + int(3 in p)
            old = len(p)

            def jump(a, b, c):
                assert abs(a-b) == abs(b-c) == 1 and a != c
                assert {a, b} <= p and c not in p
                p.remove(a)
                p.remove(b)
                p.add(c)

            if {5, 6} <= p:
                jump(6, 5, 4)
                if 3 in p:
                    jump(3, 4, 5)
            assert not any(v+1 in p for v in p)
            assert (p & {0, 1, 2}) == (occupied & {0, 1, 2})
            assert 6 not in p or filled
            assert old-len(p) <= cost
            count += 1
    return count


def cacti(n):
    for shape in roots(n):
        size, edges, chords = tree(shape)
        assert size == n
        parent = {b: a for a, b in edges}
        choices = []
        for a, b in sorted(chords):
            path = [b]
            while path[-1] != a:
                path.append(parent[path[-1]])
            choices.append(((a, b), path))

        def visit(start, used, current, cycles):
            # A tree edge is indexed by the lower endpoint.
            deg = Counter(v for e in current for v in e)
            for cycle in cycles:
                branch = [i for i, v in enumerate(cycle) if deg[v] > 2]
                if len(branch) > 1 and not (
                    len(cycle) == 4 and len(branch) == 2 and branch[1]-branch[0] == 2
                ):
                    return
            yield current, deg[0] >= 2 and not (
                deg[0] == 2 and any(0 in cycle for cycle in cycles)
            )
            for j in range(start, len(choices)):
                chord, cycle = choices[j]
                if used.isdisjoint(cycle[:-1]):
                    yield from visit(j+1, used.union(cycle[:-1]),
                                     current | {chord}, cycles + [cycle])

        yield from visit(0, set(), edges, [])


def audit():
    count = strict = 0
    for n in range(1, 10):
        for edges, better in cacti(n):
            count += 1
            strict += better
            _, _, d, _ = solve_component(n, edges)
            assert 5*d <= n-int(better)
    return count, strict


def ears():
    # One or two added paths. The two last vertices may face the same target.
    count = 0
    for n in (1, 2, 3):
        base = {(i, i+1) for i in range(n-1)}
        pairs = list(combinations_with_replacement(range(n), 2))
        for k in (1, 2):
            for outer in combinations_with_replacement(pairs, k):
                edges = base.copy()
                for j, (a, b) in enumerate(outer):
                    first = n+6*j
                    path = [a, *range(first, first+6), b]
                    edges.update(zip(path, path[1:]))
                for root in range(n):
                    _, _, d, _ = solve_component(n+6*k, edges, root)
                    assert 5*d <= n+6*k
                    count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("repair", repair())
    print("cactus presentations, strict", *audit())
    print("added paths", ears())
