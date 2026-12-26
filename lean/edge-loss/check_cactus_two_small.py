"""Check the independence-number identities and run small 0-1 shortest paths."""

from itertools import combinations

from check_small_fans import roots, tree
from check_unicyclic_small import replay_and_audit, solve_component


def path_alpha(bits):
    prev = best = 0
    for x in bits:
        prev, best = best, max(best, prev+x)
    return best


def cycles():
    checked = 0
    for k in range(3, 15):
        for mask in range(1 << k):
            f = [(mask >> i) & 1 for i in range(k)]
            x, y = f[:2]
            a = path_alpha(f[2:])
            r = a - path_alpha(f[2:-1])
            q = a - path_alpha(f[3:])
            on_cycle = max(path_alpha(f[1:]), x+path_alpha(f[2:-1]))
            on_cut_a = path_alpha(f[2:]+f[:2])
            on_cut_b = path_alpha(f)
            t = on_cycle - path_alpha(f[1:])
            db = on_cut_b - on_cycle
            da = on_cut_a - on_cycle
            assert t == x*(1-y*(1-q))-db
            assert da == db+y*q+x*y*(1-q)-x*max(y, r)
            assert 0 <= da <= 1 and 0 <= db <= 1
            assert (not t or not r) and (not db or r)
            checked += 1
    return checked


def presentations(n):
    for shape in roots(n):
        size, edges, chords = tree(shape)
        assert size == n
        parent = {b: a for a, b in edges}

        def path(a, b):
            # Each tree edge is indexed by its lower endpoint.
            result = set()
            while a != b:
                result.add(b)
                b = parent[b]
            return result

        for e, f in combinations(chords, 2):
            if path(*e).isdisjoint(path(*f)):
                yield edges | {e, f}


def audit_small():
    count = nonleaf = 0
    for n in range(5, 10):
        for edges in presentations(n):
            count += 1
            branch = sum(0 in e for e in edges) >= 2
            nonleaf += branch
            _, _, d, _ = solve_component(n, edges)
            assert 5*d <= n - int(branch)
    return count, nonleaf


def witness():
    edges = {(0, 1), (1, 2), (1, 3), (3, 4)}
    for x in (5, 10):
        edges.update({(4, x), (x, x+1), (x+1, x+2), (x+2, x+3),
                      (x+3, x+4), (x+1, x+4)})
    assert len(edges) == 16
    jumps = [(3, 1, 0), (5, 4, 3), (7, 6, 5), (9, 8, 7),
             (11, 10, 4), (3, 4, 10), (13, 12, 11), (10, 11, 12)]
    path = [("D", 0)] + [("J", *abc) for abc in jumps]
    end = sum(1 << v for v in (0, 2, 5, 7, 12, 14))
    replay_and_audit(15, edges, 0, 9, 9, end, path)
    alpha, m, d, _ = solve_component(15, edges)
    assert (alpha, m, d) == (9, 9, 3)
    return alpha, m, d


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("cycle_masks", cycles())
    print("presentations, nonleaf", *audit_small())
    print("witness alpha, m, d", *witness())
