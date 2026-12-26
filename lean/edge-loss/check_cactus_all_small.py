"""Independent numerical checks for CactusAll.md."""

from check_small_fans import PATTERNS, roots, tables, terminals, tree
from check_unicyclic_small import solve_component


def path(weights):
    previous = best = 0
    for w in weights:
        previous, best = best, max(best, previous+w)
    return best


def cycle_arithmetic():
    masks = optimal = exchanges = 0
    for n in range(3, 13):
        independent = [m for m in range(1 << n)
                       if not m & (m << 1) and not (m & 1 and m >> (n-1))]
        for avail in range(1 << n):
            masks += 1
            u = [(avail >> i) & 1 for i in range(n)]
            sets = [m for m in independent if not m & ~avail]
            opt = max(m.bit_count() for m in sets)
            avoid = max(m.bit_count() for m in sets if not m & 1)
            t = opt-avoid
            assert avoid == path(u[1:])
            assert opt == max(avoid, u[0]+path(u[2:-1]))
            if t:
                assert u[0] and path(u[2:]) == path(u[2:-1])
            for arc in (u[1:], u[:0:-1]):
                bt = path(arc)-path(arc[1:])
                assert path([u[0]]+arc)-opt == u[0]*(1-bt)-t
            for m in sets:
                if m.bit_count() != opt:
                    continue
                if m & 1 != t:
                    if n != 4 or avail != 15:
                        continue
                    exchanges += 1
                else:
                    optimal += 1
                for i in range(1, n):
                    if m >> i & 1:
                        continue
                    # Removing i leaves a path, with the entry at index n-i-1.
                    assert path(u[i+1:]+u[:i]) == opt
                    if m & 1 == t:
                        assert path(u[1:i])+path(u[i+1:]) == avoid
    return masks, optimal, exchanges



def local_repairs():
    count = 0
    for n in range(3, 7):
        for attach in range(1, n):
            cycle = [(i, (i+1) % n) for i in range(n)]
            chain = [(attach, n), *[(j, j+1) for j in range(n, n+5)]]
            edges = cycle + chain
            for a, b in cycle:
                keep = [e for e in edges if e != (a, b)]
                adj = [set() for _ in range(n+6)]
                for u, v in keep:
                    adj[u].add(v)
                    adj[v].add(u)
                for mask in range(1 << (n+6)):
                    if not (mask >> a & mask >> b & 1):
                        continue
                    if any(mask >> u & mask >> v & 1 for u, v in keep):
                        continue
                    p = {i for i in range(n+6) if mask >> i & 1}
                    before = p.copy()
                    z, y, w = next((z, y, w) for z, y in [(a, b), (b, a)]
                                   for w in adj[y] if w != 0)
                    assert w not in p
                    p.difference_update([z, y])
                    p.add(w)
                    if adj[w] & p:
                        u = min(adj[w] & p)
                        assert y not in p
                        p.difference_update([u, w])
                        p.add(y)
                    assert not any(i in p and j in p for i, j in edges)
                    assert (0 in before or 0 not in p) and len(before)-len(p) <= 2
                    assert all((i in p) == (i in before) for i in [n+3, n+5])
                    count += 1
    return count


def presentations(n):
    for shape in roots(n):
        size, edges, chords = tree(shape)
        assert size == n
        parent = {v: u for u, v in edges}
        possible = []
        for a, b in sorted(chords):
            path_edges = set()
            v = b
            while v != a:
                path_edges.add(v)
                v = parent[v]
            possible.append(((a, b), path_edges))

        def visit(start, used, current):
            yield current
            for j in range(start, len(possible)):
                chord, path_edges = possible[j]
                if used.isdisjoint(path_edges):
                    yield from visit(j+1, used | path_edges, current | {chord})

        yield from visit(0, set(), edges)


def audit():
    count = strict = equality = 0
    for n in range(1, 10):
        at, size, _ = tables(n)

        def largest(masks):
            return max((k for k in range(n+1) if masks & size[k]), default=-100)

        for edges in presentations(n):
            count += 1
            a, _, d, _ = solve_component(n, edges)
            independent, by_word = terminals(n, edges)
            assert largest(independent) == a
            stronger = (sum(0 in e for e in edges) >= 2
                        or largest(independent & ~at[0]) == a)
            assert 5*d <= n-int(stronger)
            strict += stronger
            equality += 5*d == n
            if n >= 2:
                score = {w: n+5*(largest(end)-a) for w, end in by_word.items()}
                assert any(sum(score[w] for w in row) >= 0 for row in PATTERNS)
    return count, strict, equality


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    print("cycle masks, preferred sets, exchanges", *cycle_arithmetic())
    print("local repairs", local_repairs())
    print("rooted presentations, strict hypotheses, equality", *audit())
