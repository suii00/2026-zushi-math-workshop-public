"""最小安定化後の連結性。小例の全点集合を直接調べ、二種類の帰着を照合する。"""
from functools import lru_cache
from itertools import combinations, product


class Board:
    def __init__(self):
        self.adj = []
        self.kernel = set()
        self.target = set()

    def vertex(self):
        self.adj.append(set())
        return len(self.adj) - 1

    def link(self, u, v):
        assert u != v and u not in self.adj[v]
        self.adj[u].add(v)
        self.adj[v].add(u)

    def cycle(self, n):
        pts = [self.vertex() for _ in range(n)]
        for i in range(n):
            self.link(pts[i - 1], pts[i])
        return pts

    def path(self, contacts, step=1):
        assert contacts
        k = (len(contacts) - 1) * step + 1
        pts = [self.vertex() for _ in range(2 * k + 1)]
        for x, y in zip(pts, pts[1:]):
            self.link(x, y)
        self.kernel.update(pts[::2])
        self.target.update(pts[::2])
        for i, x in enumerate(contacts):
            self.link(x, pts[2 * step * i + 1])


def copied(n, formula):
    groups = [[] for _ in range(n)]
    out = []
    total = 0
    for clause in formula:
        assert clause
        row = []
        for l in clause:
            total += 1
            groups[abs(l) - 1].append(total)
            row.append(total if l > 0 else -total)
        out.append(tuple(row))
    for group in groups:
        if not group:
            total += 1
            group.append(total)
        if len(group) > 1:
            for i, x in enumerate(group):
                out.append((-group[i - 1], x))
    return total, tuple(out)


def satisfying(n, formula):
    for bits in product((0, 1), repeat=n):
        if all(any(bits[abs(l) - 1] == (l > 0) for l in clause) for clause in formula):
            yield bits


def clauses(n, formula, cubic=True, length=3):
    g = Board()
    common, choices = [], []
    for _ in range(n):
        cyc = g.cycle(length)
        p = cyc[0]
        if cubic:
            for a in cyc[1:]:
                g.path([a])
            u, v, pos, t, neg, f = (g.vertex() for _ in range(6))
            for a, b in ((p, u), (u, v), (v, pos), (pos, t), (v, neg), (neg, f)):
                g.link(a, b)
            g.target.update(cyc[1::2] + [u, pos, neg])
            common.append(pos)
        else:
            assert length == 3
            t, f = cyc[1:]
            g.path([p])
            g.target.add(p)
            common.append(p)
        choices.append((t, f))  # 真なら f を除く
    step = (length + 1) // 2 if length > 3 else 1
    g.path(common, step)
    for clause in formula:
        g.path([choices[abs(l) - 1][int(l < 0)] for l in clause], step)
    return g, choices


def network(n, edges):
    g = Board()
    contacts = [[] for _ in range(n)]
    for i, j in edges:
        a, b, _ = g.cycle(3)
        g.target.add(a)
        contacts[i].append(a)
        contacts[j].append(b)
    for row in contacts:
        g.path(row)
    return g


def connected(adj, rest):
    if not rest:
        return False
    todo = [min(rest)]
    seen = set(todo)
    while todo:
        for y in adj[todo.pop()] & rest:
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen == rest


def double_matching(adj, rest, omit=None):
    # 左右に同じ頂点集合を置いた二部グラフの最大マッチング数。
    mate = {}

    def extend(x, tried):
        for y in adj[x] & rest:
            if y in tried:
                continue
            tried.add(y)
            if y not in mate or extend(mate[y], tried):
                mate[y] = x
                return True
        return False

    for x in sorted(rest):
        if x != omit:
            extend(x, set())
    return len(mate)


def direct(g, max_degree):
    # K や L から候補を絞らず、盤の全点から r 点を選ぶ。
    adj = g.adj
    all_pts = frozenset(range(len(adj)))
    assert connected(adj, all_pts) and max(map(len, adj)) <= max_degree
    assert all(not adj[v] & g.target for v in g.target)
    a = [sum(1 << v for v in row) for row in adj]

    @lru_cache(maxsize=150000)
    def solve(s):
        # ν と α をそれぞれ、頂点を使うかどうかの全分岐で求める。
        if not s:
            return 0, 0
        left = s
        while left:
            j = (left & -left).bit_length() - 1
            left ^= 1 << j
            if (a[j] & s).bit_count() <= 1:
                # 葉を独立集合に取り、唯一の辺をマッチングに取ってよい。
                m, b = solve((s ^ (1 << j)) & ~a[j])
                return m + int(bool(a[j] & s)), b + 1
        t = s ^ (1 << j)
        m, b = solve(t)
        m = max(m, 1 + max(solve(t ^ (1 << v))[0]
                           for v in adj[j] if (t >> v) & 1))
        return m, max(b, 1 + solve(t & ~a[j])[1])

    full = (1 << len(adj)) - 1
    m, alpha = solve(full)
    assert alpha == len(g.target)
    d = double_matching(adj, all_pts)
    assert g.kernel == {x for x in all_pts if double_matching(adj, all_pts, x) == d}
    r = d - 2 * m
    assert 0 <= r <= 3
    valid = set()
    for removed in combinations(all_pts, r):
        keep = all_pts.difference(removed)
        if not connected(adj, keep):
            continue
        mask = full ^ sum(1 << v for v in removed)
        j, b = solve(mask)
        if 2 * j == double_matching(adj, keep):
            assert alpha == b
            valid.add(frozenset(removed))
    solve.cache_clear()
    return valid


def check_clauses():
    many = [((1,),), ((-1,),), ((1,), (-1,)), ((1, -1, 1),),
            ((1, 2),), ((1, 2), (-1, -2)), ((1, -2), (2,), (-1,)),
            ((1, -2, 3), (-1, 2, -3))]
    copies = small = 0
    for formula in many:
        n = max(abs(l) for row in formula for l in row)
        k, extra = copied(n, formula)
        assert len(list(satisfying(n, formula))) == len(list(satisfying(k, extra)))
        for v in range(1, k + 1):
            assert max(sum(row.count(l) for row in extra) for l in (v, -v)) <= 2
        copies += 1
        if any(sum(row.count(l) for row in formula) > 2
               for v in range(1, n + 1) for l in (v, -v)):
            continue
        for cubic in (False, True):
            for length in ((3, 5) if cubic and n == 1 else (3,)):
                g, pairs = clauses(n, formula, cubic, length)
                expected = {frozenset(pair[b] for pair, b in zip(pairs, bits, strict=True))
                            for bits in satisfying(n, formula)}
                actual = direct(g, 3 if cubic else 4)
                assert expected == actual
                assert all(not g.target & y for y in actual)
                small += 1
    print('clauses', copies, small)


def check_network():
    for n, edges in [(2, [(0, 1)]), (2, [(0, 1)] * 2), (2, [(0, 1)] * 3),
                     (3, [(0, 1), (1, 2)]), (3, [(0, 1), (1, 2), (2, 0)])]:
        g = network(n, edges)
        valid = direct(g, 3)
        avoid = sum(not g.target & y for y in valid)
        total = restricted = 0
        for flags in product((0, 1), repeat=len(edges)):
            adj = [set() for _ in range(n)]
            for (i, j), b in zip(edges, flags, strict=True):
                if b:
                    adj[i].add(j)
                    adj[j].add(i)
            if connected(adj, set(range(n))):
                total += 2 ** flags.count(0)
                restricted += 1
        assert (total, restricted) == (len(valid), avoid)
        print('network', n, len(edges), total, restricted)


if __name__ == '__main__':
    check_clauses()
    check_network()
