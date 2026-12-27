"""Small exact linear programs for ReplicaFlow.md. Python 3.12, no dependencies."""
from fractions import Fraction as Q
from functools import cached_property
from itertools import combinations, product


def minimum(columns, rhs):
    """min c*x, A*x=rhs>=0, x>=0. Verify primal and dual certificates."""
    # All input costs are nonnegative. Start with one artificial unit
    # column per equation. Keep these columns to read off the dual.
    m = len(rhs)
    n = len(columns)
    costs = [c for col, c in columns.items()]
    vectors = list(columns)
    assert all(v >= 0 for v in costs+list(rhs))
    rows = [[Q(col[i]) for col in vectors] +
            [Q(i == j) for j in range(m)] for i in range(m)]
    b = list(map(Q, rhs))
    active = list(range(n, n+m))
    for phase in range(2):
        prices = ([0]*n+[1]*m) if phase == 0 else (costs+[0]*m)

        def change(j):
            return prices[j]-sum(prices[a]*row[j]
                                 for a, row in zip(active, rows) if prices[a])

        if phase:
            # Pivot out any zero artificial still in the basis. A row
            # without a real column is then a redundant equation.
            for i, k in enumerate(active):
                if k >= n:
                    assert not b[i]
                    j = next((j for j in range(n) if rows[i][j]), None)
                    if j is not None:
                        pivot(rows, b, active, i, j)

        while True:
            # Bland's rule.
            j = next((j for j in range(n+(not phase)*m) if change(j)<0), None)
            if j is None:
                break
            _, _, i = min((b[i]/row[j], active[i], i)
                          for i, row in enumerate(rows) if row[j] > 0)
            pivot(rows, b, active, i, j)
        if not phase and any(v for j, v in zip(active, b) if j>=n):
            # Farkas certificate of infeasibility.
            y = [1-change(n+i) for i in range(m)]
            assert all(dot(y, col) <= 0 for col in vectors)
            assert dot(y, rhs) > 0
            return None
    x = [Q(0)]*n
    for j, v in zip(active, b):
        if j < n:
            x[j] = v
        else:
            assert not v
    y = [-change(n+i) for i in range(m)]
    assert all(t >= 0 for t in x)
    assert all(dot(y, col) <= c for col, c in columns.items())
    assert all(dot(x, row)==v for row, v in zip(zip(*vectors), rhs))
    assert dot(x, costs) == dot(y, rhs)
    return dot(y, rhs)


def pivot(rows, b, active, i, j):
    p = rows[i][j]
    b[i] /= p
    rows[i] = [a/p for a in rows[i]]
    for k, row in enumerate(rows):
        if k==i or not row[j]:
            continue
        f = row[j]
        b[k] -= f*b[i]
        rows[k] = [a-f*c for a, c in zip(row, rows[i])]
    active[i] = j


def dot(a, b):
    return sum(x*y for x, y in zip(a, b) if x and y)


class Family:
    """Positions 0,...,r-1 are fixed. The remaining positions, in
    consecutive groups of sizes[i], are the vertices of one copy of
    each type. 'within' edges are fixed-fixed, fixed-copy, or inside
    one copy. 'cross' edges are between distinct copies (loops allowed
    on positions, not on the resulting vertices)."""
    def __init__(self, r, sizes, within, cross=()):
        self.r = r
        self.sizes = tuple(sizes)
        self.within = {tuple(sorted(e)) for e in within}
        self.cross = {tuple(sorted(e)) for e in cross}
        assert r>=0 and min(sizes)>0
        self.offset = []
        self.pos = {}
        self.eq = {}
        q = r
        for i, n in enumerate(sizes):
            self.offset.append(q)
            for bit in range(n):
                self.pos[q+bit] = i, bit
            q += n
            for x in range(1<<n):
                self.eq[i, x] = r+len(self.eq)
        self.dim = r+len(self.eq)
        for a, b in self.within:
            assert 0<=a<b<q and (a<r or self.pos[a][0]==self.pos[b][0])
        for a, b in self.cross:
            assert r<=a<=b<q

    def graph(self, counts):
        # A vertex is (position, copy number). Type follows from position.
        adj = {(j, 0): set() for j in range(self.r)}
        for v, (i, _) in self.pos.items():
            for k in range(counts[i]):
                adj[v, k] = set()
        for u, v in combinations(adj, 2):
            a, b = u[0], v[0]
            separate = (min(a,b) >= self.r and
                        (self.pos[a][0],u[1]) != (self.pos[b][0],v[1]))
            if tuple(sorted((a,b))) in (self.cross if separate else self.within):
                adj[u].add(v)
                adj[v].add(u)
        return adj

    def action(self, take, give):
        fixed = [0]*self.dim
        parts = {}
        for k, group in enumerate((take, give)):
            for j, t in group:
                if j<self.r:
                    fixed[j] = 1-2*k
                else:
                    i, a = self.pos[j]
                    parts.setdefault((i,t), [0,0])[k] |= 1<<a
        # Permuting the names of copies has no effect.
        return tuple(fixed), tuple(sorted((i, a, b)
                                         for (i,_), (a,b) in parts.items()))

    def actions(self, root):
        adj = self.graph([3]*len(self.sizes))
        rules = set()
        for v, ns in adj.items():
            for u in ns:
                for z in ns-{u}:
                    rules.add((self.action((u,v), (z,)), 1))
        if root is not None:
            assert 0<=root<self.r
            x = root, 0
            rules.add((self.action((), (x,)), 0))
            rules.add((self.action((x,), ()), 1))
            for y in adj[x]:
                rules.add((self.action((x,y), ()), 1))
                rules.add((self.action((x,), (y,)), 1))
        cols = {}
        for (fixed, parts), c in sorted(rules):
            choices = [[x for x in range(1<<self.sizes[i])
                        if x & (a|b)==a] for i, a, b in parts]
            for pre in product(*choices):
                col = list(fixed)
                for x, (i,a,b) in zip(pre, parts):
                    col[self.eq[i,x]] += 1
                    col[self.eq[i,x^a^b]] -= 1
                col = tuple(col)
                cols[col] = min(c, cols.get(col, c))
        return cols

    @cached_property
    def targets(self):
        options = []
        # Only the union of all terminal positions of each type enters
        # the cross restrictions. Enumerate maximal permitted unions.
        def allowed(mask, edges):
            return not any(mask>>a&1 and mask>>b&1 for a,b in edges)

        for x in range(1<<len(self.pos)):
            t = x<<self.r
            if not allowed(t, self.cross):
                continue
            if any(not (t>>j&1) and allowed(t | (1<<j), self.cross)
                   for j in self.pos):
                continue
            modes = []
            for (i,s), k in self.eq.items():
                u = s<<self.offset[i]
                if u&t==u and allowed(u,self.within):
                    modes.append(k)
            options.append(modes)
        return options

    def solve(self, counts, root=None, discard=False):
        """Return all LP optima. None denotes an infeasible support.
        With root=None optimize ordinary jump loss, not the number left."""
        assert len(counts)==len(self.sizes) and min(counts)>=0
        assert root is None or not discard
        cols = self.actions(root)
        b = [0]*self.dim
        penalties = {}
        for i,n in enumerate(self.sizes):
            j = self.eq[i, (1<<n)-1]
            b[j] = counts[i]
            if discard:
                penalties[j] = 3*n
        answers = []
        for target in self.targets:
            a = cols.copy()
            for j in set(target)|set(penalties):
                unit = (0,)*j+(1,)+(0,)*(self.dim-1-j)
                a[unit] = 0 if j in target else penalties[j]
            answers.append(minimum(a,b))
        return answers
