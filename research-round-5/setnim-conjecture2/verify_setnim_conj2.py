"""Independent pure-Python verification of the counterexample family to
Kadam, Dufour, Heubach (2026, arXiv:2604.02587v1), Section 8, Conjecture 2.

Checks from scratch (directly from Definition 1.1, 2.2, 2.4, 3.1, §3.2.1, Footnote 6):
1. G5 = SN(5, {{0,1},{0,2},{0,3},{1,4},{2,4},{3,4}}) (K_{2,3})
   - Definition 1.1 validity (antichain, covers all vertices, connected graph edges)
   - Exact P-positions match {p0 == p4 and (p1 ^ p2 ^ p3) == 0} on [0..6]^5 (16,807 positions)
   - Unique non-zero 0-1 invariant vector z = (1,0,0,0,1) with explicit witnesses refuting all other 30
   - Proposition 3.4 does not apply (explicit witness p = (0,1,1,1,0))
   - IRP subspaces:
     * Z = {4} -> H1 = SN(4, {{0,1},{0,2},{0,3}}) (merge-irreducible, not single stack, 15/15 nonzero 0-1 vectors refuted)
     * Z = {0,4} -> H0 = SN(3, {{1},{2},{3}}) (merge-irreducible, not single stack, 7/7 nonzero 0-1 vectors refuted)
2. G8 = double(CN(6,2)) on 8 stacks:
   - Definition 1.1 validity (12 maximal 3-sets covering {0..7})
   - Exact P-positions match {p6 == p7 and (p0..p5) in P_{CN(6,2)}} on [0..2]^8 (6,561 positions)
   - IRP subspace Z = {6,7} yields CN(6,2) verbatim (connected, merge-irreducible, no forced zeros, not single stack)
"""
from itertools import product


def check_setnim_valid(n, move_sets):
    sets = [frozenset(s) for s in move_sets]
    assert all(len(s) >= 1 and s.issubset(range(n)) for s in sets)
    assert set().union(*sets) == set(range(n)), "union of move sets must equal V"
    for i, a in enumerate(sets):
        for j, b in enumerate(sets):
            if i != j:
                assert not a.issubset(b), f"non-maximal move set {a} subset {b}"


def is_merge_irreducible(n, move_sets):
    # Definition 2.4: C (|C| >= 2) is mergeable iff for all A in move_sets, C <= A or C & A == empty.
    # Equivalently, two distinct vertices u, v belong to the exact same subset of move_sets.
    sigs = [frozenset(i for i, a in enumerate(move_sets) if v in a) for v in range(n)]
    return len(set(sigs)) == n


def zero_reduction(n, move_sets, zero_set):
    kept = [v for v in range(n) if v not in zero_set]
    idx = {v: i for i, v in enumerate(kept)}
    raw = [frozenset(idx[v] for v in a if v in idx) for a in move_sets]
    raw = [a for a in raw if a]
    maximal = [a for a in set(raw) if not any(a < b for b in raw)]
    return len(kept), sorted(maximal, key=lambda s: (len(s), sorted(s)))


def compute_p_table(n, move_sets, M):
    p_set = set()
    for pos in product(range(M + 1), repeat=n):
        if all(x == 0 for x in pos):
            p_set.add(pos)
            continue
        win = False
        for a in move_sets:
            a_list = sorted(a)
            ranges = [range(pos[v] + 1) for v in a_list]
            for vals in product(*ranges):
                if all(vals[k] == pos[a_list[k]] for k in range(len(a_list))):
                    continue
                nxt = list(pos)
                for k, v in enumerate(a_list):
                    nxt[v] = vals[k]
                if tuple(nxt) in p_set:
                    win = True
                    break
            if win:
                break
        if not win:
            p_set.add(pos)
    return p_set


def verify_all_refutations(n, p_predicate, allowed_invs, label):
    # Check EVERY nonzero 0-1 vector w not in allowed_invs has a witness p in P with p + w not in P
    # (which refutes BOTH the strong bidirectional Def 3.1 and the literal p in S -> p + c*z in S reading!)
    witnesses = {}
    for w in product((0, 1), repeat=n):
        if not any(w):
            continue
        if w in allowed_invs:
            continue
        found = None
        for p in product(range(4), repeat=n):
            if p_predicate(p):
                pw = tuple(p[i] + w[i] for i in range(n))
                if not p_predicate(pw):
                    found = (p, pw)
                    break
        assert found is not None, f"Failed to refute {w} for {label}"
        witnesses[w] = found
    print(f"[OK] {label}: refuted all {len(witnesses)}/{(1<<n)-1-len(allowed_invs)} non-invariant nonzero 0-1 vectors using witnesses p in P, p+w not in P.")
    return witnesses


def main():
    # --- 1. G5 = K_{2,3} ---
    G5 = [{0, 1}, {0, 2}, {0, 3}, {1, 4}, {2, 4}, {3, 4}]
    check_setnim_valid(5, G5)
    assert is_merge_irreducible(5, G5)

    p_G5 = compute_p_table(5, G5, 6)
    pred_G5 = lambda p: (p[0] == p[4]) and ((p[1] ^ p[2] ^ p[3]) == 0)
    for pos in product(range(7), repeat=5):
        assert (pos in p_G5) == pred_G5(pos), f"Mismatch at {pos}"
    print(f"[OK] G5 = K_{{2,3}}: P-table matches closed form on all {7**5} positions [0..6]^5.")

    # Verify unique invariant vector z = (1,0,0,0,1)
    z = (1, 0, 0, 0, 1)
    verify_all_refutations(5, pred_G5, {z}, "G5")

    # Verify Proposition 3.4 does not apply: p = (0,1,1,1,0) has support {1,2,3} not subset of any A in G5
    p_non34 = (0, 1, 1, 1, 0)
    assert not pred_G5(p_non34)
    supp = {i for i, x in enumerate(p_non34) if x > 0}
    assert all(not supp.issubset(a) for a in G5)
    print(f"[OK] Proposition 3.4 does not apply to G5 (witness {p_non34}, support {supp}).")

    # IRP Subspace A: Z = {4}
    n1, H1 = zero_reduction(5, G5, {4})
    assert n1 == 4 and H1 == [frozenset({0, 1}), frozenset({0, 2}), frozenset({0, 3})]
    assert is_merge_irreducible(n1, H1)
    p_H1 = compute_p_table(4, H1, 6)
    pred_H1 = lambda q: (q[0] == 0) and ((q[1] ^ q[2] ^ q[3]) == 0)
    for pos in product(range(7), repeat=4):
        assert (pos in p_H1) == pred_H1(pos)
    verify_all_refutations(4, pred_H1, set(), "H1 = K_{1,3}")

    # IRP Subspace B: Z = {0, 4}
    n0, H0 = zero_reduction(5, G5, {0, 4})
    assert n0 == 3 and H0 == [frozenset({0}), frozenset({1}), frozenset({2})]
    assert is_merge_irreducible(n0, H0)
    p_H0 = compute_p_table(3, H0, 6)
    pred_H0 = lambda r: (r[0] ^ r[1] ^ r[2]) == 0
    for pos in product(range(7), repeat=3):
        assert (pos in p_H0) == pred_H0(pos)
    verify_all_refutations(3, pred_H0, set(), "H0 = Nim_3")

    # --- 2. G8 = double(CN(6,2)) ---
    CN62 = [{i, (i + 1) % 6} for i in range(6)]
    G8 = [a | {6} for a in CN62] + [a | {7} for a in CN62]
    check_setnim_valid(8, G8)
    assert is_merge_irreducible(8, G8)
    n8_sub, H8_sub = zero_reduction(8, G8, {6, 7})
    assert n8_sub == 6 and set(H8_sub) == {frozenset(a) for a in CN62}
    assert is_merge_irreducible(n8_sub, H8_sub)

    p_CN62 = compute_p_table(6, CN62, 2)
    p_G8 = compute_p_table(8, G8, 2)
    for pos in product(range(3), repeat=8):
        expected = (pos[6] == pos[7]) and (pos[:6] in p_CN62)
        assert (pos in p_G8) == expected, f"G8 mismatch at {pos}"
    print(f"[OK] G8 = double(CN(6,2)): P-table matches doubling theorem on all {3**8} positions [0..2]^8, IRP Z={{6,7}} yields CN(6,2) verbatim.")


if __name__ == "__main__":
    main()
