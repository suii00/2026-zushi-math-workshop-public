"""Repeated collections on an undirected graph. See Service.md.

Vertices are numbered 0..n-1. initial[v] is 0 or 1, demand[v] counts
pegs to collect at v, and costs[v] is the price of jumping over v.
The minimum is None when the demand is impossible.
"""

from itertools import product


def minimum(order, edges, initial, demand, costs):
    """Eliminate vertices in the supplied order; good for small induced width."""
    n = len(initial)
    assert len(demand) == len(costs) == n and sorted(order) == list(range(n))
    assert all(e in (0, 1) for e in initial)
    assert min((*demand, *costs), default=0) >= 0
    budget = sum(initial) - sum(demand)
    if budget < 0:
        return None
    # A table is indexed by two coordinates per vertex in its (sorted) bag.
    # Coordinate 0 is the net transfer made by that centre. Coordinate 1
    # is what the vertex receives minus the toll it pays as a centre.
    def edge_table(u, v):
        table = {}
        for x, y in product(range(-budget, budget+1), repeat=2):
            xp, yp = max(0, x), max(0, y)
            # Each signed transfer needs at least as much opposite
            # transfer at the same centre.
            if abs(x)+abs(y) <= budget:
                table[(x, y-xp, y, x-yp, abs(x)+abs(y))] = costs[u]*xp + costs[v]*yp
        return table

    def combine(a, f, b, g):
        bag = sorted(set(a) | set(b))

        def align(src, table):
            indices = [2*bag.index(i)+j for i in src for j in (0, 1)] + [-1]
            values = [0]*(2*len(bag)+1)
            for args, cost in table.items():
                for i, y in zip(indices, args, strict=True):
                    values[i] = y
                yield tuple(values), cost

        small = list(align(a, f))
        out = {}
        for y, q in align(b, g):
            for x, p in small:
                z = tuple(i+j for i, j in zip(x, y, strict=True))
                # Final coordinate stores the sum of absolute transfers
                # used so far. Remaining imbalances require further units.
                if z[-1]+sum(map(abs, z[:-1:2])) <= 2*budget:
                    out[z] = min(out.get(z, p+q), p+q)
        return bag, out

    factors = []
    for i, j in edges:
        u, v = sorted([i, j])
        assert u < v
        factors.append(([u, v], edge_table(u, v)))
    answer = 0
    for v in order:
        bag, table = [v], {(0, 0, 0): 0}
        keep = []
        for a, f in factors:
            if v in a:
                bag, table = combine(bag, table, a, f)
            else:
                keep.append((a, f))
        i = 2*bag.index(v)
        bag.remove(v)
        out = {}
        for x, cost in table.items():
            if x[i] == 0 and initial[v] + x[i+1] >= demand[v]:
                z = x[:i]+x[i+2:]
                out[z] = min(out.get(z, cost), cost)
        if not out:
            return None
        if bag:
            keep.append((bag, out))
        else:
            answer += min(out.values())
        factors = keep
    return answer


def rooted_capacity(children, initial):
    """Maximum deliveries to 0 in a tree, with parents before children."""
    tables = [None]*len(children)
    for u in reversed(range(len(children))):
        # total number of second-kind services at fixed first-kind total
        f = [0]
        for v in children[u]:
            assert v > u
            g = tables[v]
            tables[v] = None
            h = [-1]*(len(f)+len(g)-1)
            for i, a in enumerate(f):
                for j, b in enumerate(g):
                    h[i+j] = max(h[i+j], a+b)
            f = h
        if not u:
            return initial[0]+len(f)-1
        result = []
        i = len(f)-1
        for p in range(f[0]+1):
            while i >= 0 and f[i] < p:
                i -= 1
            if i < 0 or initial[u]+i < p:
                break
            result.append(initial[u]+i-p)
        tables[u] = result
