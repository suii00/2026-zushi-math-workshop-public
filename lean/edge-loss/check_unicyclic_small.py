"""Independent 0-1 shortest-path check for small unicyclic components and boundary witnesses."""

from collections import Counter, deque
from functools import cache
from itertools import permutations


@cache
def rooted_trees(n):
    def forests(size, lower):
        if size == 0:
            yield ()
            return
        for k in range(1, size + 1):
            for t in rooted_trees(k):
                if t >= lower:
                    for rest in forests(size - k, t):
                        yield (t,) + rest

    return tuple(forests(n - 1, ()))


def attach_tree(t, root_idx, next_idx, edges):
    cur = next_idx
    for child in t:
        c_root = cur
        edges.append((root_idx, c_root))
        cur = attach_tree(child, c_root, c_root + 1, edges)
    return cur


def enumerate_rooted_unicyclic(n):
    """Canonical zero-duplicate enumeration of rooted unicyclic graphs of order n >= 3."""
    for ell in range(3, n + 1):
        rem_after_cycle = n - ell

        def gen_stem(rem, stem):
            for sz0 in range(1, rem + 2):
                if sz0 - 1 > rem:
                    break
                for t0 in rooted_trees(sz0):
                    yield from gen_cycle(rem - (sz0 - 1), stem, t0, ())
            for szs in range(1, rem + 1):
                for ts in rooted_trees(szs):
                    if szs <= rem:
                        yield from gen_stem(rem - szs, stem + (ts,))

        def gen_cycle(rem, stem, t0, cyc_tail):
            idx = len(cyc_tail) + 1
            if idx == ell:
                if rem == 0 and cyc_tail <= cyc_tail[::-1]:
                    yield build_unicyclic(stem, (t0,) + cyc_tail)
                return
            max_sz = rem + 1
            for sz in range(1, max_sz + 1):
                for t in rooted_trees(sz):
                    yield from gen_cycle(rem - (sz - 1), stem, t0, cyc_tail + (t,))

        yield from gen_stem(rem_after_cycle, ())


def build_unicyclic(stem, cyc_trees):
    edges = []
    r = len(stem)
    ell = len(cyc_trees)
    for i in range(r):
        edges.append((i, i + 1))
    for j in range(ell):
        edges.append((r + j, r + ((j + 1) % ell)))
    nxt = r + ell
    for i, st in enumerate(stem):
        nxt = attach_tree(st, i, nxt, edges)
    for j, ct in enumerate(cyc_trees):
        nxt = attach_tree(ct, r + j, nxt, edges)
    return nxt, r, ell, tuple(edges)


def solve_component(n, edges, root=0, banned_move_edge=None):
    adj = [0] * n
    move_adj = [set() for _ in range(n)]
    banned = None if banned_move_edge is None else frozenset(banned_move_edge)
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
        if banned is None or frozenset((u, v)) != banned:
            move_adj[u].add(v)
            move_adj[v].add(u)

    indep = bytearray(1 << n)
    indep[0] = 1
    alpha = 0
    for mask in range(1, 1 << n):
        low = mask & -mask
        v = low.bit_length() - 1
        if indep[mask ^ low] and (mask & adj[v]) == 0:
            indep[mask] = 1
            c = mask.bit_count()
            if c > alpha:
                alpha = c

    jumps = []
    for b in range(n):
        for a, c in permutations(sorted(move_adj[b]), 2):
            jumps.append((a, b, c, (1 << a) | (1 << b), 1 << c))
    root_bit = 1 << root
    root_nbrs = sorted(move_adj[root])

    full = (1 << n) - 1
    dist = [10**9] * (1 << n)
    parent = {}
    dist[full] = 0
    dq = deque([full])
    best = None
    best_mask = -1

    while dq:
        p = dq.popleft()
        d = dist[p]
        if best is not None and d > best[0]:
            break
        if indep[p]:
            key = (d, p.bit_count(), p)
            if best is None or key < best:
                best = key
                best_mask = p
        if not (p & root_bit):
            q = p | root_bit
            if dist[q] > d:
                dist[q] = d
                parent[q] = (p, ("C", root))
                dq.appendleft(q)
        else:
            nd = d + 1
            qd = p ^ root_bit
            if dist[qd] > nd:
                dist[qd] = nd
                parent[qd] = (p, ("D", root))
                dq.append(qd)
            for y in root_nbrs:
                yb = 1 << y
                qu = p ^ root_bit ^ yb
                if dist[qu] > nd:
                    dist[qu] = nd
                    parent[qu] = (p, ("U" if (p & yb) else "L", root, y))
                    dq.append(qu)
        nd = d + 1
        for a, b, c, ab, cb in jumps:
            if (p & ab) == ab and not (p & cb):
                qj = (p ^ ab) | cb
                if dist[qj] > nd:
                    dist[qj] = nd
                    parent[qj] = (p, ("J", a, b, c))
                    dq.append(qj)

    assert best is not None
    path = []
    cur = best_mask
    while cur != full:
        prev, step = parent[cur]
        path.append(step)
        cur = prev
    path.reverse()
    replay_and_audit(n, edges, root, alpha, best[0], best_mask, path, banned)
    return alpha, best[0], best[0] + alpha - n, path


def replay_and_audit(n, edges, root, alpha, expected_m, expected_mask, path, banned=None):
    adj = [set() for _ in range(n)]
    move_adj = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        assert v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
        if banned is None or frozenset((u, v)) != banned:
            move_adj[u].add(v)
            move_adj[v].add(u)

    occ = set(range(n))
    cost = 0
    counts = Counter()
    for step in path:
        op = step[0]
        if op == "J":
            _, a, b, c = step
            assert a != c and b in move_adj[a] and b in move_adj[c]
            assert a in occ and b in occ and c not in occ
            occ.remove(a)
            occ.remove(b)
            occ.add(c)
            cost += 1
        elif op == "C":
            _, x = step
            assert x == root and x not in occ
            occ.add(x)
        elif op == "D":
            _, x = step
            assert x == root and x in occ
            occ.remove(x)
            cost += 1
        elif op == "U":
            _, x, y = step
            assert x == root and y in move_adj[x] and x in occ and y in occ
            occ.remove(x)
            occ.remove(y)
            cost += 1
        elif op == "L":
            _, x, y = step
            assert x == root and y in move_adj[x] and x in occ and y not in occ
            occ.remove(x)
            occ.add(y)
            cost += 1
        else:
            raise AssertionError(f"Unknown move: {step}")
        counts[op] += 1

    for u, v in edges:
        assert not (u in occ and v in occ)
    assert cost == expected_m
    assert sum(1 << v for v in occ) == expected_mask
    assert cost == n - len(occ) + counts["C"] - counts["U"] + counts["L"]


def verify_cycle_lemmas():
    """Exhaustively check the C_ell[F] independence formula and Lemmas A and B for 3 <= ell <= 14."""
    checked = 0
    for ell in range(3, 15):
        cyc_edges = [(i, (i + 1) % ell) for i in range(ell)]

        def alpha_sub(verts, edges):
            vset = set(verts)
            vlist = sorted(vset)
            idx = {v: i for i, v in enumerate(vlist)}
            k = len(vlist)
            adj = [0] * k
            for u, v in edges:
                if u in vset and v in vset:
                    adj[idx[u]] |= 1 << idx[v]
                    adj[idx[v]] |= 1 << idx[u]
            indep = bytearray(1 << k)
            indep[0] = 1
            best = 0
            for m in range(1, 1 << k):
                low = m & -m
                b = low.bit_length() - 1
                if indep[m ^ low] and (m & adj[b]) == 0:
                    indep[m] = 1
                    best = max(best, m.bit_count())
            return best

        eb = (0, ell - 1)
        ea = (1, 2)
        edges_tb = [e for e in cyc_edges if frozenset(e) != frozenset(eb)]
        edges_ta = [e for e in cyc_edges if frozenset(e) != frozenset(ea)]
        r_verts = set(range(2, ell))
        r_edges = [(i, i + 1) for i in range(2, ell - 1)]

        for fmask in range(1 << ell):
            fset = {i for i in range(ell) if (fmask >> i) & 1}
            a_b0 = alpha_sub(fset, cyc_edges)
            t_b0 = a_b0 - alpha_sub(fset - {0}, cyc_edges)
            a_tb = alpha_sub(fset, edges_tb)
            a_ta = alpha_sub(fset, edges_ta)
            delta_b = a_tb - a_b0
            delta_a = a_ta - a_b0
            fr = fset & r_verts
            t_r = alpha_sub(fr, r_edges) - alpha_sub(fr - {ell - 1}, r_edges)

            if t_b0 == 1:
                assert t_r == 0
            if 0 in fset and 1 in fset and delta_b == 1:
                assert delta_a == 1 and t_r == 1
            checked += 1
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (do not pass -O)")

    lemma_pairs = verify_cycle_lemmas()

    totals = {}
    cycle_root_slack = 999
    equality_hits = []
    for n in range(3, 10):
        cnt = 0
        for order, r, ell, edges in enumerate_rooted_unicyclic(n):
            assert order == n and len(edges) == n
            alpha, m, d, _ = solve_component(n, edges, 0)
            slack = n - 5 * d
            assert slack >= 0
            if r == 0:
                cycle_root_slack = min(cycle_root_slack, slack)
                assert slack >= 1
            if slack == 0:
                equality_hits.append((n, r, ell, edges))
            cnt += 1
        totals[n] = cnt
    assert totals == {3: 1, 4: 4, 5: 15, 6: 50, 7: 164, 8: 520, 9: 1633}
    assert len(equality_hits) == 1 and equality_hits[0][0] == 5

    witnesses = [
        (5, 3, 3, 0, [(1, 0), (1, 2), (2, 3), (3, 4), (4, 1)]),
        (6, 4, 3, 1, [(1, 0), (1, 2), (2, 3), (3, 4), (4, 1), (3, 5)]),
        (11, 7, 6, 1, [
            (1, 0), (1, 2), (2, 3), (3, 4), (4, 1),
            (3, 5), (5, 6), (6, 7), (3, 8), (8, 9), (9, 10),
        ]),
        (16, 10, 9, 1, [
            (1, 0), (1, 2), (2, 3), (3, 4), (4, 1),
            (3, 5), (5, 6), (6, 7),
            (3, 8), (8, 9), (9, 10), (10, 11), (11, 12), (9, 13), (13, 14), (14, 15),
        ]),
    ]
    for n, exp_a, exp_m, exp_s, edges in witnesses:
        a, m, d, _ = solve_component(n, edges, 0)
        assert (a, m, n - 5 * d) == (exp_a, exp_m, exp_s)

    c6_witness = [(1, 0), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 1), (5, 7)]
    a_ban, m_ban, d_ban, _ = solve_component(8, c6_witness, 0, banned_move_edge=(2, 3))
    a_all, m_all, d_all, _ = solve_component(8, c6_witness, 0)
    assert (a_ban, m_ban, 8 - 5 * d_ban) == (5, 5, -2)
    assert (a_all, m_all, 8 - 5 * d_all) == (5, 4, 3)

    print(
        f"lemma_pairs={lemma_pairs} rooted_3_to_9={sum(totals.values())} "
        f"cycle_root_min_slack={cycle_root_slack} witnesses={len(witnesses)} "
        f"single_cut_gap={m_ban - m_all}"
    )
