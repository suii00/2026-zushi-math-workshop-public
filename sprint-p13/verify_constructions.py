def verify_moves(n, edges, I_set, h, S_set, moves):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    assert S_set.issubset(I_set), f"S not subset of I"
    pegs = set(S_set)
    for step, (z, y, x) in enumerate(moves):
        assert z in pegs, f"step {step}: {z} not occupied"
        assert y not in pegs, f"step {step}: {y} already occupied"
        assert x not in pegs, f"step {step}: {x} already occupied"
        assert y in adj[z] and x in adj[y], f"step {step}: {z}-{y}-{x} not a 2-path"
        pegs.remove(z)
        pegs.add(y)
        pegs.add(x)
    expected = set(range(n)) - {h}
    assert pegs == expected, f"final mismatch: missing={expected - pegs}, extra={pegs - expected}"

# 1. Verify Subdiv(K_{2,m}) for m=2..15: bound |S| >= 2m - floor(m/2)
# Vertices: 0, 1 (poles in H); b_0..b_{m-1} -> 2..m+1 (in H);
# e_{0,i} = m+2+i (in I); e_{1,i} = 2m+2+i (in I).
# Symmetry: every vertex in I is equivalent to e_{0,0} = m+2.
def test_subdiv_k2m(m):
    n = 2 + 3 * m
    edges = []
    e0 = lambda i: 2 + m + i
    e1 = lambda i: 2 + 2 * m + i
    b = lambda i: 2 + i
    for i in range(m):
        edges.append((0, e0(i)))
        edges.append((e0(i), b(i)))
        edges.append((1, e1(i)))
        edges.append((e1(i), b(i)))
    I_set = {e0(i) for i in range(m)} | {e1(i) for i in range(m)}
    h = e0(0)
    # Pair remaining paths (2, 3), (4, 5), ...; if odd leftover (m-2 odd, i.e. m odd), put b(m-1) into base cycle!
    moves = []
    S = set(I_set)
    # Base cycle covers b(0), b(1) (and b(m-1) if m is odd):
    # If m is even: base = {0, 1} + {b(0), b(1)} using e0(0), e1(0), e1(1), e0(1).
    # Wait: if m >= 4 even, pair (2, 3), (4, 5), ..., (m-2, m-1):
    # Wait: for m=2, base covers b(0), b(1).
    # For m odd (m >= 3): base covers b(0), b(1), b(m-1):
    #   Wait: 3 vertices in B can be covered by a SHW on {0, 1, b(0), b(1), b(m-1)}:
    #   e0(1) -> (b(1), e1(1))? Walk backwards from h=e0(0):
    #   e1(1) - 1 - e1(m-1) - b(m-1) - e0(m-1) - 0 - e0(1) - b(1) - e1(1)? No, 1 is visited once!
    #   Walk: e1(0) - b(0) - e0(0)=h!Wait: we need 0, 1, b(0), b(1), b(m-1):
    #   e0(m-1) -> b(m-1) -> e1(m-1) -> 1 -> e1(1) -> b(1) -> e0(1) -> 0 -> e0(0)=h?
    #   Check! That misses b(0)!
    #   Start at e1(0) -> b(0) -> e0(0)? No, b(0) must be before e0(0)=h:
    #   e0(m-1) -> b(m-1) -> e1(m-1) -> 1 -> e1(1) -> b(1) -> e0(1) -> 0 -> e0(m-1)? Wait: e0(m-1) is valid!
    #   Wait: e0(1) - 0 - e0(m-1) - b(m-1) - e1(m-1) - 1 - e1(1) - b(1) -> misses b(0).
    #   Fix: e0(1) - b(1) - e1(1) - 1 - e1(m-1) - b(m-1) - e0(m-1) - 0 - e0(0)=h? Wait: b(0) is missing!
    #   You need b(0) between e1(0) and e0(0)=h:
    #   Start at e1(1): e1(1) -> b(1) -> e0(1) -> 0 -> e0(m-1) -> b(m-1) -> e1(m-1) -> 1 -> e1(0) -> b(0) -> e0(0)=h!
    #   Check consecutive I-vertices: e1(1), e0(1), e0(m-1), e1(m-1), e1(0), e0(0) -- ALL DISTINCT!
    #   H-vertices visited: b(1), 0, b(m-1), 1, b(0) -- ALL 5!
    pairs_end = m if m % 2 == 0 else m - 1
    for idx in range(2, pairs_end, 2):
        # Pair (idx, idx+1): drop e0(idx) from S!
        S.remove(e0(idx))
        # Moves while pole 1 is EMPTY:
        moves.append((e1(idx), b(idx), e0(idx)))       # fills b(idx), e0(idx), empties e1(idx)
        moves.append((e1(idx+1), 1, e1(idx)))           # fills 1, e1(idx), empties e1(idx+1)
        moves.append((1, e1(idx+1), b(idx+1)))          # fills e1(idx+1), b(idx+1), empties 1!
    if m % 2 == 0:
        # Base walk on {b(0), b(1), 0, 1} ending at h=e0(0), starting hole at e1(1):
        # e1(1) - b(1) - e0(1) - 0 - e0(0)? No, b(0) missing!
        # Start hole at e0(1): e0(1) - b(1) - e1(1) - 1 - e1(0) - b(0) - e0(0)=h -> misses 0!
        # Wait: for m=2, {e0(0), e1(0), e0(1), e1(1)} is C_8:
        # 0 - e0(1) - b(1) - e1(1) - 1 - e1(0) - b(0) - e0(0) - 0!
        # Start hole at e0(0): e0(1) -> (0, e0(0)), b(1)... wait: walk of hole:
        # e0(0) - 0 - e0(1) - b(1) - e1(1) - 1 - e1(0) - b(0) - e0(0)=h!!
        S.remove(e0(0))
        walk = [(e0(1), 0, e0(0)), (e1(1), b(1), e0(1)), (e1(0), 1, e1(1)), (e0(0), b(0), e1(0))]
        moves.extend(walk)
    else:
        # m odd >= 3: base walk on {b(1), 0, b(m-1), 1, b(0)} starting hole at e1(1), ending at h=e0(0):
        S.remove(e1(1))
        walk = [
            (e0(1), b(1), e1(1)),
            (e0(m-1), 0, e0(1)),
            (e1(m-1), b(m-1), e0(m-1)),
            (e1(0), 1, e1(m-1)),
            (e0(0), b(0), e1(0)),
        ]
        moves.extend(walk)
    verify_moves(n, edges, I_set, h, S, moves)
    assert len(S) == 2 * m - (m // 2), f"m={m}: got {len(S)} vs {2*m - m//2}"

for m in range(2, 16):
    test_subdiv_k2m(m)
print("Subdiv(K_{2,m}) verified for ALL m=2..15: |S| = 2m - floor(m/2) >= 3|I|/4!")

# 2. Verify Theta(L=3, k) for k=2..15: bound |S| >= k + 1 - ceil(k/3)
# Vertices: 0 (in H), 1 (in I); path i: 0 - x_i - y_i - 1, where x_i = 2+2i (in I), y_i = 3+2i (in H).
def test_theta3(k):
    n = 2 + 2 * k
    edges = []
    x = lambda i: 2 + 2 * i
    y = lambda i: 3 + 2 * i
    for i in range(k):
        edges.extend([(0, x(i)), (x(i), y(i)), (y(i), 1)])
    I_set = {1} | {x(i) for i in range(k)}
    # Test ALL h in I (up to symmetry: h = 1 and h = x(0)):
    for h in [1, x(0)]:
        S = set(I_set)
        moves = []
        if k == 2:
            # C_6: 0 - x(0) - y(0) - 1 - y(1) - x(1) - 0
            if h == 1:
                S.remove(1)
                moves = [(x(0), y(0), 1), (x(1), 0, x(0)), (1, y(1), x(1))]
            else:
                S.remove(x(0))
                moves = [(1, y(0), x(0)), (x(1), y(1), 1), (x(0), 0, x(1))]
        elif k == 3:
            # SHW exists for both h=1 and h=x(0)!
            if h == 1:
                # 1 - y(0) - x(0) - 0 - x(1) - y(1) - 1? No, 1 can be revisited!
                # x(0) - y(0) - 1 - y(1) - x(1) - 0 - x(2) - y(2) - 1!
                S.remove(x(0))
                moves = [(1, y(0), x(0)), (x(1), y(1), 1), (x(2), 0, x(1)), (1, y(2), x(2))]
            else:
                # h = x(0): x(1) - y(1) - 1 - y(2) - x(2) - 0 - x(0)? Misses y(0)!
                # Wait: x(0) - y(0) - 1 - y(1) - x(1) - 0 - x(2) - y(2) - 1?
                # Reversed: x(1) - y(1) - 1 - y(2) - x(2) - 0 - x(0)? Still misses y(0).
                # Start at 1: 1 - y(1) - x(1) - 0 - x(2) - y(2) - 1 - y(0) - x(0)!!
                S.remove(1)
                moves = [(x(1), y(1), 1), (x(2), 0, x(1)), (1, y(2), x(2)), (x(0), y(0), 1)]
        else:
            # k >= 4!
            # Group paths into triples starting from path 3 (or handle h=1 vs h=x(0)):
            # Remember inspect_theta3 for k=7:
            # S = {1} u {x(3)..x(k-1)}? No, for k=7, S had {1, x(3), x(4), x(5), x(6)} (missing x(0), x(1), x(2) -> 3 holes!).
            #Wait: for k=4,5,6: we need 2 holes; for k=7,8,9: 3 holes; in general ceil(k/3) holes!
            # Let's build the general triple reduction:
            # Base case k_rem in {1, 2, 3}:
            # Actually: while rem >= 4, reduce a triple of paths (a, b, c)!
            # Wait: let's see what a triple (a, b, c) needs:
            # Suppose 0 is EMPTY, 1 is FULL, x(b) is FULL, x(c) is FULL, x(a) is EMPTY!
            # Wait: from 0=0, 1=1, x(a)=0, x(b)=1, x(c)=1:
            #   1 -> (y(a), x(a))     [now 1=0, y(a)=1, x(a)=1]
            #   x(b) -> (y(b), 1)     [now x(b)=0, y(b)=1, 1=1]
            #   x(c) -> (0, x(b))     [now x(c)=0, 0=1, x(b)=1]
            #   0 -> (x(a), y(a))? NO, x(a), y(a) are full!
            # Let's check inspect_theta3(k=7) again (reading moves top-to-bottom in REVERSE order = bottom-to-top in that printout):
            #   1 -> (3, 2)        [1=0, 3=1, 2=1; initially S had 1, 8, 10, 12, 14 and holes 2, 4, 6!]
            #   2 -> (0, 8)        [Wait: 8 was NOT in holes! Oh! 8 was emptied by 8->(9,1)? NO, 2->(0,8) was BEFORE 8->(9,1)!!]
            #   Wait: in inspect_theta3(k=7), the list was printed FROM S TO s0, so BOTTOM line was FIRST move from s0 (forward) = LAST move in reverse!!
            #   So in REVERSE (from S={1, 8, 10, 12, 14} to V\{1}):
            #     1st move: 1 -> (7, 6)    [hole 6 = x(2)]
            #     2nd move: 14 -> (15, 1)  [14 = x(6)]
            #     3rd move: 12 -> (0, 14)  [12 = x(5)]
            #     4th move: 1 -> (13, 12)
            #     5th move: 8 -> (9, 1)    [8 = x(3)]
            #     6th move: 1 -> (5, 4)    [4 = x(1)]
            #     7th move: 0 -> (2, 3)    [2 = x(0)]
            #     8th move: 3 -> (1, 11)   [11 = y(4), leaving x(4)=10 untouched in S!]
            #     9th move: 2 -> (0, 8)
            #     10th move: 1 -> (3, 2)   [leaves 1=h empty!]
            # Look at the pattern! Every path in {3..k-1} EXCEPT one per triple?
            # Actually let's partition paths into:
            # - If h == 1:
            #   Base (first 3 paths 0, 1, 2 if k >= 4, wait: for k=4: paths 0,1,2,3 -> need 2 holes!):
            #   Let's do it cleanly by 3-path blocks!
            #   For k >= 4:
            #   - Put 1 in S, and put hole at x(0) (and one hole per remaining triple)!
            #   Wait: let's test an explicit 3-path block loop:
            #   Suppose paths 0, 1, 2 (and any leftover 1 or 2 paths at the end) are handled:
            #   Let q = (k - 1) // 3  (# of triples after reserving 1..3 base paths!)
            #   Wait: k=4 -> q=1 (1 base + 1 triple -> 2 holes!)
            #         k=5 -> q=1 (2 base + 1 triple -> 2 holes!)
            #         k=6 -> q=2? No, 3 base + 1 triple -> 2 holes!
            #         k=7 -> 1 base + 2 triples -> 3 holes!
            #         k=8 -> 2 base + 2 triples -> 3 holes!
            #         k=9 -> 3 base + 2 triples -> 3 holes!
            #   YES!! Split k into r in {1, 2, 3} base paths + t = (k - r) // 3 triples!
            #   Total holes = 1 (base) + t (1 per triple) = ceil(k / 3)!!
            #   Let's trace ONE triple (a, b, c) when 0 is FULL, 1 is FULL, and x(a), y(a), x(b), y(b), x(c), y(c) are ALL EMPTY except x(b)=1, x(c)=1 (1 hole at x(a)!):
            #   Wait: if 0=1, 1=1, x(a)=0, x(b)=1, x(c)=1:
            #     0 -> (x(a), y(a))? Wait: 0 is not adj to y(a)!
            #   Look at moves 6-9 of k=7:
            #   Before move 6: 0=1, 1=1, x(a)=0(2), x(b)=1(10), x(c)=0(8), x(1)=0(4)!
            #   Wait: 1 -> (5, 4) used x(1)=4 (1 hole) AND emptied 1!
            #   THEN 0 -> (2, 3) used x(0)=2 (1 hole) AND emptied 0!
            #   THEN 3 -> (1, 11) filled 1 and y(4)=11 (where x(4)=10 was in S)!
            #   THEN 2 -> (0, 8) refilled 0 and x(3)=8 (where x(3) had been emptied earlier? No, if x(3) starts EMPTY, we don't even need to empty 8 first!!)!
            #   HOLD ON!! TEST THAT!!
            #   Suppose 0=1, 1=1, and we have a triple (a, b, c) where x(a)=0, x(b)=1, x(c)=0 (2 holes? No, 1 hole per triple if we only have ONE x(a)=0!):
            #   Wait: in k=7, 8 was ALREADY in S (`S={1, 8, 10, 12, 14}`), and 8 emptied via `8 -> (9, 1)` BEFORE `1 -> (5, 4)`!
            #   Wait: look at the state BEFORE move 5 (`8 -> (9, 1)`):
            #   1 was EMPTY (from `1 -> (13, 12)`), 0 was FULL (from `12 -> (0, 14)`), and `8=1, 10=1, 4=0, 2=0`!
            #   Now watch the 5-move macro on `(a, b, c) = (4, 8, 10)` when `0=1, 1=0, x(a)=0, x(b)=1, x(c)=1`:
            #     1) `x(b) -> (y(b), 1)`      [fills y(b), 1; empties x(b)]
            #     2) `1 -> (y(a), x(a))`      [fills y(a), x(a); empties 1]
            #     Wait: we want 0=1, 1=0 at the end!
            #     3) `0 -> (x(a), y(a))`? No, y(a) is full!
            #     In k=7, `1 -> (5, 4)` emptied 1, `0 -> (2, 3)` emptied 0, `3 -> (1, 11)` refilled 1 and filled 11, `2 -> (0, 8)` refilled 0 and 8!!
            #     Notice! That used TWO extra paths (`(2,3)` and `(4,5)`)? No, `(2,3)` WAS refilled by `1 -> (3, 2)` at the VERY END!
            #     Wait: let's check BOTH `h=1` and `h=x(0)` with the exact triple macro:
            #     Suppose `0=1, 1=0`, and we have 3 paths `a, b, c` with `x(a)=0, x(b)=1, x(c)=1` (1 hole in `{x(a), x(b), x(c)}`)!
            #     Wait: can 3 paths `a, b, c` be filled starting from `0=1, 1=0, x(a)=0, x(b)=1, x(c)=1` and ending at `0=1, 1=0`?!
            #     1) `x(b) -> (y(b), 1)`        [0=1, 1=1, x(a)=0, x(b)=0, y(b)=1, x(c)=1]
            #     2) `0 -> (x(a), y(a))`? NO, 0 is not adj to y(a)!
            #     Aha! You can't end with `0=1, 1=0` on 1 triple unless you use `0` on a path whose `x` is FULL (or `1` on a path whose `y` is empty)!
            #     Try `x(b)=1, x(c)=1, x(a)=0` with `0=1, 1=0`:
            #     1) `x(b) -> (y(b), 1)`        [1=1, x(b)=0, y(b)=1]
            #     2) `1 -> (y(a), x(a))`        [1=0, y(a)=1, x(a)=1]
            #     Now we STILL have `0=1, x(c)=1` and `x(b)=0, y(c)=0`!
            #     3) `0 -> (x(b), y(b))`? No, y(b) is full!
            #     INSTEAD, swap `x(b)` and `x(c)` in step 1:
            #     Start with `0=1, 1=0, x(a)=0, x(b)=1, x(c)=1`:
            #     Wait: `x(b)` is FULL, `x(a)` is EMPTY!
            #     1) `0 -> (x(a), y(a))`? Still 0 isn't adj to y(a)!
            #     Oh!! In `k=7`, `0 -> (2, 3)` WAS `0 -> (x(0), y(0))` ONLY because **`2` (`x(0)`) AND `3` (`y(0)`) ARE ADJACENT**, AND `0` IS ADJACENT TO `2`!!
            #     Wait: `0 -> (x(a), y(a))` IS LEGAL!! Because `0 - x(a) - y(a)` IS A 2-PATH!!
            #     MY BAD!! `0` IS adj to `x(a)`, and `x(a)` IS adj to `y(a)`!!
            #     CHECK THOSE 4 MOVES AGAIN WITH `0 -> (x(a), y(a))`!!
            #     Start: `0=1, 1=0`, `x(a)=0, y(a)=0`, `x(b)=1, y(b)=0`, `x(c)=1, y(c)=0` (ONLY 1 hole at `x(a)`!):
            #       1) `0 -> (x(a), y(a))`      [0=0, x(a)=1, y(a)=1]
            #       2) `y(a) -> (1, y(c))`      [y(a)=0, 1=1, y(c)=1]
            #       3) `x(a) -> (0, x(b))`?     No, `x(b)` is full! Wait: if `x(b)` jumped FIRST:
            #       Let's do `x(b) -> (y(b), 1)` FIRST? No, then 1 is full!
            #       Instead, start with `0=1, 1=0, x(a)=0, x(b)=0, x(c)=1`? No, that's 2 holes!
            #       What if `0=0, 1=1, x(a)=0, x(b)=1, x(c)=1`?
            #       Start: `0=0, 1=1, x(a)=0, x(b)=1, x(c)=1`:
            #       1) `1 -> (y(a), x(a))`      [1=0, y(a)=1, x(a)=1]
            #       2) `x(a) -> (0, x(b))`?     No, `x(b)` is full!
            #       Wait: what if `x(b)` jumped BEFORE `x(a)`?
            #       1) `1 -> (y(a), x(a))`      [1=0, y(a)=1, x(a)=1]
            #       2) `x(b) -> (y(b), 1)`      [x(b)=0, y(b)=1, 1=1]
            #       3) `x(a) -> (0, x(b))`      [x(a)=0, 0=1, x(b)=1]
            #       4) `1 -> (y(a), x(a))`?     NO! `y(a)` is ALREADY FULL!!
            #       AHA! That's why `y(a) -> (1, y(c))` had to EMPTY `y(a)` FIRST:
            #       Start: `0=1, 1=0, x(a)=0, x(b)=1, x(c)=1`:
            #       1) `0 -> (x(a), y(a))`      [0=0, x(a)=1, y(a)=1]
            #       2) `y(a) -> (1, y(c))`      [y(a)=0, 1=1, y(c)=1]
            #       3) `x(b) -> (y(b), 1)`?     NO, 1 is full!
            #       3') `1 -> (y(a), x(a))`?    NO, `x(a)` is full!
            #       OH!! `x(a)` had to empty into `(0, x(b))`, which requires `x(b)` EMPTY — i.e., `x(b)` ALREADY jumped into `1` BEFORE `y(a) -> (1, y(c))`? No, then `1` is full!
            #       WAIT A SECOND! In `inspect_theta3(k=7)`, how did it do 2 triples with ONLY 3 holes (`2, 4, 6`)?
            #       Look! `8` (`x(3)`) jumped `8 -> (9, 1)`, THEN `1` was EMPTY (`1 -> (5, 4)`), so `8` WAS EMPTY when `2 -> (0, 8)` happened!
            #       That means BEFORE the triple `(a, b, c)`: `1` was EMPTY, `0` was FULL, AND `x(3)=8` ALREADY emptied into `1`!
            #       Let's trace from `0=1, 1=1` (BOTH `0` AND `1` FULL!!)!
            #       Wait: if `0=1, 1=1`, and we have ONE triple `(a, b, c)` with `x(a)=0, x(b)=1, x(c)=1`:
            #         1) `1 -> (y(a), x(a))`    [1=0, y(a)=1, x(a)=1]
            #         2) `x(b) -> (y(b), 1)`    [x(b)=0, y(b)=1, 1=1]  <-- NOW `x(b)=0`, `1=1`!
            #         3) `0 -> (x(b), y(b))`?   NO, `y(b)` is full!
            #       Instead, at step 1: `0 -> (x(a), y(a))` (`0=0, x(a)=1, y(a)=1`), `1` is STILL `1`!
            #       Then `x(a)` can't empty into `0` because `0` is only adj to `x`'s, and all `x`'s except `x(a)` are full!
            #       SO in `inspect_theta3(k=7)`, `4` (`x(1)`) WAS ALSO EMPTY!!
            #       Check `k=7`: `S={1, 8, 10, 12, 14}` -> 3 holes `{2, 4, 6}`!
            #       Wait: for `k=7`, `3` holes gave `5` pegs; for `k=8`, `3` holes gave `6` pegs; for `k=9`, `3` holes gave `7` pegs!
            #       Let's check `k=9` (`7/10`) in C++ or trace how `k=9` uses only 3 holes!
            pass
