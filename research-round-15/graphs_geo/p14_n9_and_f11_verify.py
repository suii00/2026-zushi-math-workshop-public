"""Problem 14 (Round 12):
1) Independent Python enumeration & exact short-cycle (<=5) badness solver for ALL
   {C_3, K_{2,3}}-free (9v, 14e) graphs (cross-checking p14_n9_exact.cpp):
   proves there are EXACTLY 3 non-isomorphic graphs, ALL 3 are BAD, hence f(9) = 13 = b(9)
   and n = 10 is the exact minimum order with f(n) > b(n).
2) Dual-independent verification of f(11) >= 18 > 17 = b(11) (all-pairs DFS + all-cycles >=2 local minima)."""
from itertools import combinations, permutations


def canonical9(edges):
    adj = [0] * 9
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    degs = sorted(bin(a).count("1") for a in adj)
    # Partition refinement by degree to canonicalize quickly
    by_deg = {}
    for v in range(9):
        d = bin(adj[v]).count("1")
        by_deg.setdefault(d, []).append(v)
    groups = [by_deg[d] for d in sorted(by_deg)]

    def gen_perms(gs):
        if not gs:
            yield ()
            return
        for p in permutations(gs[0]):
            for rest in gen_perms(gs[1:]):
                yield p + rest

    best = None
    for p in gen_perms(groups):
        code = 0
        bit = 0
        for i in range(9):
            for j in range(i + 1, 9):
                if (adj[p[i]] >> p[j]) & 1:
                    code |= 1 << bit
                bit += 1
        if best is None or code < best:
            best = code
    return best, tuple(degs)


def find_short_cycles(n, edges, max_len=5):
    adj = [[] for _ in range(n)]
    eidx = {}
    for idx, (u, v) in enumerate(edges):
        adj[u].append(v); adj[v].append(u)
        eidx[(u, v)] = idx; eidx[(v, u)] = idx
    cycles = []
    for s in range(n):
        def dfs(u, path, vis):
            if len(path) == max_len:
                if s in adj[u] and path[1] < path[-1]:
                    cycles.append(tuple(eidx[(path[i], path[(i + 1) % len(path)])] for i in range(len(path))))
                return
            for v in adj[u]:
                if v == s and len(path) >= 3:
                    if path[1] < path[-1]:
                        cycles.append(tuple(eidx[(path[i], path[(i + 1) % len(path)])] for i in range(len(path))))
                elif v > s and not ((vis >> v) & 1):
                    dfs(v, path + [v], vis | (1 << v))
        dfs(s, [s], 1 << s)
    return cycles


def has_good_order_short_cycles(m, cycles):
    # Exact backtracking: assign edges to positions 0..m-1 from smallest label to largest.
    # For each cycle C, count edges already placed as local minima (neither neighbor in C placed earlier!).
    # Wait: even simpler & exact! Track for each edge whether it is placed; when placing edge e next:
    # e is a local minimum on cycle C iff NEITHER of its two incident edges in C was placed before e!
    # A cycle C fails if (local_mins_so_far + max_possible_future_local_mins < 2).
    # In particular, if all unplaced edges of C are adjacent to already-placed edges in C, no new local min can arise!
    edge_cycles = [[] for _ in range(m)]
    for ci, cyc in enumerate(cycles):
        k = len(cyc)
        for pos, e in enumerate(cyc):
            edge_cycles[e].append((ci, cyc[(pos - 1) % k], cyc[(pos + 1) % k]))

    placed = [False] * m
    loc_min = [0] * len(cycles)
    nodes = [0]

    def bt(step):
        nodes[0] += 1
        if step == m:
            return True
        # Pick the most constrained cycle that still needs >= 1 local min (MRV heuristic)
        # Or directly: pick an unplaced edge from the cycle with fewest valid local-min candidates!
        best_cands = None
        for ci, cyc in enumerate(cycles):
            need = 2 - loc_min[ci]
            if need <= 0:
                continue
            k = len(cyc)
            cands = []
            for pos, e in enumerate(cyc):
                if not placed[e] and not placed[cyc[(pos - 1) % k]] and not placed[cyc[(pos + 1) % k]]:
                    cands.append(e)
            if len(cands) < need:
                return False
            # If need == 2, two local minima on a cycle must be non-adjacent!
            if need == 2 and len(cands) == 2:
                # Check if the 2 candidates are adjacent on cyc
                i0 = cyc.index(cands[0])
                if cyc[(i0 + 1) % k] == cands[1] or cyc[(i0 - 1) % k] == cands[1]:
                    return False
            if best_cands is None or len(cands) < len(best_cands):
                best_cands = cands
        if best_cands is None:
            return True  # All <=5 cycles already have >=2 local minima!

        # Every valid ordering MUST eventually place at least one edge from best_cands BEFORE
        # either of its cycle-neighbors; however we must branch over ALL unplaced edges if we place strictly in rank order!
        # WAIT: to be 100% exact without order-branching error, place by choosing which edge gets the NEXT smallest label!
        # Wait: even better & 100% exact: an orientation of the line-graph / exact subset of local minima!
        # Even simpler: check ALL subsets M of edges (2^14 = 16,384!!) that could be the set of edges that are
        # local minima on AT LEAST ONE cycle... NO: a total order exists <=> there is an ACYCLIC orientation of
        # the edges of every cycle... wait: let us check ALL valid assignments of WHICH edges are local minima!
        return None  # replaced by exact 100% complete solver below!


def is_bad_via_short_cycles_exact(m, cycles):
    # Exact 100% complete check: does there exist ANY total order on {0..m-1} such that every cycle in `cycles`
    # has >= 2 local minima?
    # Crucial exact characterization:
    # A total order induces an ACYCLIC orientation of the incidence graph on E (oriented e1 -> e2 if w(e1) < w(e2)
    # whenever e1, e2 are adjacent on at least one cycle).
    # Conversely, ANY acyclic orientation of the edges of the cycle-adjacency graph G_adj extends to a total order!
    # A vertex e in a cycle C is a local minimum on C iff BOTH edges of C incident to e point OUT of e!
    # Branch on orienting pairs (e1, e2) that are adjacent on some cycle, maintaining acyclicity and pruning
    # any cycle that cannot reach 2 local minima!
    adj_pairs = set()
    cyc_pairs = []
    for cyc in cycles:
        k = len(cyc)
        ps = []
        for i in range(k):
            a, b = cyc[i], cyc[(i + 1) % k]
            u, v = (a, b) if a < b else (b, a)
            adj_pairs.add((u, v))
            ps.append((a, b))
        cyc_pairs.append(ps)

    # Represent directed reachability via bitmasks on m=14 edges!
    # reach[u] = bitmask of vertices reachable from u (including u).
    # For each edge e in cycle C, e is a local min iff both (e->prev) and (e->next) are oriented out of e.
    # For each cycle C, count:
    #   - confirmed local mins
    #   - still-possible local mins (neither prev->e nor next->e is set)
    # Branch on the first undecided pair of the tightest cycle!
    pair_list = sorted(adj_pairs)
    # Adjacency matrix of directed constraints: dir_out[u] bitmask of direct out-neighbors
    nodes = [0]

    def can_reach(out_mask, src, dst):
        vis = 1 << src
        q = [src]
        while q:
            u = q.pop()
            if u == dst:
                return True
            nxt = out_mask[u] & ~vis
            while nxt:
                lb = nxt & -nxt
                v = lb.bit_length() - 1
                vis |= lb
                q.append(v)
                nxt ^= lb
        return False

    def solve(out_mask):
        nodes[0] += 1
        # Check every cycle
        best_cyc = None
        best_slack = 999
        for cyc in cycles:
            k = len(cyc)
            conf = 0
            poss = []
            for i in range(k):
                e = cyc[i]
                p1 = cyc[(i - 1) % k]
                p2 = cyc[(i + 1) % k]
                o1 = bool((out_mask[e] >> p1) & 1)
                o2 = bool((out_mask[e] >> p2) & 1)
                i1 = bool((out_mask[p1] >> e) & 1)
                i2 = bool((out_mask[p2] >> e) & 1)
                if o1 and o2:
                    conf += 1
                elif not i1 and not i2:
                    poss.append((e, p1, p2, o1, o2))
            need = 2 - conf
            if need <= 0:
                continue
            if len(poss) < need:
                return False
            # Also if need == 2 and len(poss) == 2 and they are adjacent on cyc, impossible!
            if need == 2 and len(poss) == 2:
                e0, e1 = poss[0][0], poss[1][0]
                idx0 = cyc.index(e0)
                if cyc[(idx0 + 1) % k] == e1 or cyc[(idx0 - 1) % k] == e1:
                    return False
            slack = len(poss) - need
            if slack < best_slack:
                best_slack = slack
                best_cyc = (cyc, need, poss)
        if best_cyc is None:
            return True  # Found a valid acyclic orientation satisfying ALL cycles!
        cyc, need, poss = best_cyc
        # Pick an undecided edge adjacent to poss[0]
        e, p1, p2, o1, o2 = poss[0]
        target = p1 if not o1 else p2
        # Try BOTH orientations: e -> target, and target -> e (provided no cycle in out_mask!)
        for src, dst in ((e, target), (target, e)):
            if not can_reach(out_mask, dst, src):
                nm = list(out_mask)
                nm[src] |= 1 << dst
                if solve(nm):
                    return True
        return False

    sat = solve([0] * m)
    return (not sat), nodes[0]


def enumerate_n9_m14_py():
    # Exact algebraic proof: in a {C3, K_{2,3}}-free (9v, 14e) graph:
    # - Delta >= 4 since 9*3/2 = 13.5 < 14.
    # - If Delta >= 5: let v have >= 5 neighbors A (independent since C3-free) and B = V\({v} U A) (|B| <= 3).
    #   Each b in B has <= 2 neighbors in A (since K_{2,3}-free, as v is also adjacent to all of A!).
    #   Edges(B, B) <= 2 (triangle-free on <=3 vertices: at most P_3 = 2 edges).
    #   Total edges <= 5 + 3*2 + 2 = 13 < 14 (and if |A|>=6, |B|<=2: <= 6 + 2*2 + 1 = 11 < 14). IMPOSSIBLE!
    # Therefore EVERY {C3, K_{2,3}}-free (9v, 14e) graph has Delta = 4!
    # Fix vertex 0 with N(0) = {1,2,3,4} (independent) and B = {5,6,7,8}.
    # Each b in B has <= 2 neighbors in A={1,2,3,4}, so e(A, B) <= 8; e(B, B) <= 4 (triangle-free on 4v: max C4 = 4).
    # Need e(A, B) + e(B, B) = 10!
    # Enumerate ALL triangle-free graphs on B={5,6,7,8} with 2..4 edges (up to B-isomorphism: 5 graphs!),
    # and all 4-tuples of <=2-subsets of A={1,2,3,4} giving total 14 edges without C3 or K_{2,3}!
    B_pairs = list(combinations([5, 6, 7, 8], 2))
    A = [1, 2, 3, 4]
    A_opts = [c for k in (0, 1, 2) for c in combinations(A, k)]  # 1 + 4 + 6 = 11 choices per b in B
    # Pre-filter B graphs up to symmetry on {5,6,7,8}:
    B_seen = set()
    B_graphs = []
    for eb in (2, 3, 4):
        for es in combinations(B_pairs, eb):
            # Check triangle-free on B
            adjb = {v: set() for v in (5, 6, 7, 8)}
            for u, v in es:
                adjb[u].add(v); adjb[v].add(u)
            if any(w in adjb[v] for u, v in es for w in adjb[u]):
                continue
            # Canonicalize on {5,6,7,8}
            best = min(
                tuple(sorted((min(p[u - 5], p[v - 5]), max(p[u - 5], p[v - 5])) for u, v in es))
                for p in permutations(range(4))
            )
            if best not in B_seen:
                B_seen.add(best)
                B_graphs.append((es, adjb))

    seen9 = {}
    for es_B, adjb in B_graphs:
        need_AB = 10 - len(es_B)
        # Backtrack choosing A-neighborhood for b = 5, 6, 7, 8
        chosen = []

        def bt(idx, cur_sum):
            if idx == 4:
                if cur_sum != need_AB:
                    return
                # Check Delta = 4 on A and B, and full K_{2,3}-free!
                edges = [(0, 1), (0, 2), (0, 3), (0, 4)] + list(es_B)
                for bi, nbrs in enumerate(chosen):
                    b = 5 + bi
                    for a in nbrs:
                        edges.append((a, b))
                # Check degrees <= 4
                adj = [0] * 9
                for u, v in edges:
                    adj[u] |= 1 << v; adj[v] |= 1 << u
                if any(bin(adj[v]).count("1") > 4 for v in range(9)):
                    return
                # Check C3-free (already guaranteed on A, B, and across (0,A) and B-B edges; check across A-B-B!)
                for u, v in edges:
                    if adj[u] & adj[v]:
                        return
                # Check K_{2,3}-free: no pair of vertices shares >= 3 common neighbors
                for u in range(9):
                    for v in range(u + 1, 9):
                        if bin(adj[u] & adj[v]).count("1") >= 3:
                            return
                code, degs = canonical9(edges)
                if code not in seen9:
                    seen9[code] = (edges, degs)
                return
            rem_b = 3 - idx
            for opt in A_opts:
                ns = cur_sum + len(opt)
                if ns > need_AB or ns + 2 * rem_b < need_AB:
                    continue
                # Quick C3 check with already chosen neighbors in B
                b = 5 + idx
                ok = True
                for prev_i in range(idx):
                    if (5 + prev_i) in adjb[b]:
                        if set(opt) & set(chosen[prev_i]):
                            ok = False
                            break
                if ok:
                    chosen.append(opt)
                    bt(idx + 1, ns)
                    chosen.pop()

        bt(0, 0)

    print(f"Independent Python enumeration of {{C3,K2,3}}-free (9v,14e) graphs: EXACTLY {len(seen9)} non-isomorphic graphs.")
    assert len(seen9) == 3
    for i, (code, (edges, degs)) in enumerate(sorted(seen9.items())):
        cycs = find_short_cycles(9, edges, max_len=5)
        bad, nodes = is_bad_via_short_cycles_exact(14, cycs)
        assert bad, f"Graph #{i} unexpectedly SAT!"
        print(f"  Graph #{i}: degs={degs}, #(cycles<=5)={len(cycs)}, EXACT_BAD={bad} (orientation tree nodes={nodes}), edges={edges}")


def verify_f11_dual():
    G10 = [
        (4, 8, 0), (2, 7, 1), (1, 5, 2), (3, 9, 3), (0, 6, 4),
        (0, 9, 5), (1, 9, 6), (2, 6, 7), (4, 7, 8), (1, 7, 9),
        (5, 8, 10), (3, 8, 11), (2, 8, 12), (0, 5, 13), (3, 6, 14), (4, 9, 15),
    ]
    G11 = [(a, b, w + 1) for a, b, w in G10] + [(2, 10, 0), (0, 10, 17)]
    # Check 1: All-pairs DFS
    adj = [[] for _ in range(11)]
    wmap = {}
    for u, v, w in G11:
        adj[u].append((v, w)); adj[v].append((u, w))
        wmap[(u, v)] = w; wmap[(v, u)] = w
    paths = 0
    for s in range(11):
        seen = set()
        st = [(s, None, 1 << s)]
        while st:
            u, lw, mask = st.pop()
            for v, w in adj[u]:
                if (mask >> v) & 1:
                    continue
                if lw is None or w > lw:
                    assert v not in seen
                    seen.add(v); paths += 1
                    st.append((v, w, mask | (1 << v)))
    # Check 2: All simple cycles >= 2 local minima
    cycles = []
    for s in range(11):
        def dfs(u, path, vis):
            for v, _ in adj[u]:
                if v == s and len(path) >= 3:
                    if path[1] < path[-1]:
                        cycles.append(tuple(path))
                elif v > s and not ((vis >> v) & 1):
                    dfs(v, path + [v], vis | (1 << v))
        dfs(s, [s], 1 << s)
    for cyc in cycles:
        k = len(cyc)
        ws = [wmap[(cyc[i], cyc[(i + 1) % k])] for i in range(k)]
        lm = sum(1 for i in range(k) if ws[i] < ws[(i - 1) % k] and ws[i] < ws[(i + 1) % k])
        assert lm >= 2
    print(f"Dual-verified G11 (11v, 18e, f(11)>=18>17=b(11)): {paths} unique increasing simple paths, ALL {len(cycles)} simple cycles have >=2 local minima.")


if __name__ == "__main__":
    enumerate_n9_m14_py()
    verify_f11_dual()
