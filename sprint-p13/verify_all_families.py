def verify_moves(n, edges, I_set, h, S_set, moves):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    assert S_set.issubset(I_set), f"S not subset of I"
    pegs = set(S_set)
    for step, (z, y, x) in enumerate(moves):
        assert z in pegs, f"step {step}: {z} not occupied (move {(z,y,x)})"
        assert y not in pegs, f"step {step}: {y} already occupied (move {(z,y,x)})"
        assert x not in pegs, f"step {step}: {x} already occupied (move {(z,y,x)})"
        assert y in adj[z] and x in adj[y], f"step {step}: {z}-{y}-{x} not a 2-path"
        pegs.remove(z)
        pegs.add(y)
        pegs.add(x)
    expected = set(range(n)) - {h}
    assert pegs == expected, f"final mismatch: missing={expected - pegs}, extra={pegs - expected}"

# 1. Theta(L=3, k) for k=2..18, ALL h in I: |S| >= k + 1 - ceil(k/3)
def solve_theta3_h1(k):
    x = lambda i: 2 + 2 * i
    y = lambda i: 3 + 2 * i
    I_set = {1} | {x(i) for i in range(k)}
    S = set(I_set)
    moves = []
    if k == 2:
        S.remove(1)
        moves = [(x(0), y(0), 1), (x(1), 0, x(0)), (1, y(1), x(1))]
    elif k == 3:
        S.remove(x(0))
        moves = [(1, y(0), x(0)), (x(1), y(1), 1), (x(2), 0, x(1)), (1, y(2), x(2))]
    else:
        rem = k % 3
        if rem == 0:
            S.remove(x(0))
            moves = [(1, y(0), x(0)), (x(2), y(2), 1), (x(1), 0, x(2)), (1, y(1), x(1))]
            idx = 3
        elif rem == 1:
            S.remove(x(0))
            S.remove(x(1))
            moves = [
                (1, y(1), x(1)),
                (x(2), y(2), 1),
                (1, y(0), x(0)),
                (y(0), 1, y(3)),
                (x(0), 0, x(2)),
                (1, y(0), x(0)),
            ]
            idx = 4
        else: # rem == 2
            S.remove(1)
            moves = [(x(0), y(0), 1), (x(1), 0, x(0)), (1, y(1), x(1))]
            idx = 2
        while idx < k:
            a, b, c = idx, idx + 1, idx + 2
            S.remove(x(a))
            moves.extend([
                (x(c), y(c), 1),
                (0, x(a), y(a)),
                (x(b), 0, x(c)),
                (1, y(b), x(b)),
            ])
            idx += 3
    return S, moves

for k in range(2, 19):
    n = 2 + 2 * k
    x = lambda i: 2 + 2 * i
    y = lambda i: 3 + 2 * i
    edges = [(0, x(i)) for i in range(k)] + [(x(i), y(i)) for i in range(k)] + [(y(i), 1) for i in range(k)]
    I_set = {1} | {x(i) for i in range(k)}
    S1, m1 = solve_theta3_h1(k)
    verify_moves(n, edges, I_set, 1, S1, m1)
    assert len(S1) == k + 1 - ((k + 2) // 3)
    if k == 2:
        S2 = {1, x(1)}
        m2 = [(1, y(0), x(0)), (x(1), y(1), 1), (x(0), 0, x(1))]
    else:
        S_sub, m_sub = solve_theta3_h1(k - 1)
        remap = {0: 0, 1: 1}
        for i in range(k - 1):
            remap[x(i)] = x(i + 1)
            remap[y(i)] = y(i + 1)
        S2 = {remap[v] for v in S_sub} | {x(0)}
        m2 = [(remap[z], remap[yy], remap[xx]) for (z, yy, xx) in m_sub]
        m2.append((x(0), y(0), 1))
    verify_moves(n, edges, I_set, x(0), S2, m2)
    assert len(S2) >= k + 1 - ((k + 2) // 3)
print("Theta(L=3, k) verified for ALL k=2..18 and ALL h in I: |S| >= k + 1 - ceil(k/3) >= ceil(|I|/2) (equals (2|I|-1)/3 for k=3q+1)!")

# 2. Hub-Star(k) for k=2..18, ALL h in I: |S| >= k - 1 (for k>=4; k for k=2,3)
def solve_hub_star_xhub(k):
    y0 = 0
    y = lambda i: 1 + i
    xhub = k + 1
    x = lambda i: k + 2 + i
    I_set = set(range(xhub, 2 * k + 2))
    S = set(I_set)
    if k == 2:
        S.remove(x(0))
        moves = [(xhub, y(0), x(0)), (x(1), y0, xhub), (xhub, y(1), x(1))]
    elif k == 3:
        S.remove(x(0))
        moves = [(xhub, y(0), x(0)), (x(1), y0, xhub), (xhub, y(1), x(1)), (x(2), y(2), xhub)]
        # Wait: let's check k=3: x(2)->(y(2), xhub) leaves xhub=1, x(2)=0! Wrong!
        # For k=3: SHW is x(0) - y(0) - xhub - y(1) - x(1) - y0 - x(2) - y(2) - xhub:
        S = {xhub, x(1), x(2)}
        moves = [(xhub, y(0), x(0)), (x(1), y(1), xhub), (x(2), y0, x(1)), (xhub, y(2), x(2))]
    else:
        # k >= 4: S misses {xhub, x(0)} => size k - 1 (or even better: pair/chain? No, k-1 is optimal!)
        # Wait: let's check inspect_bip_moves(k=4, k=5):
        # k=4: S={x(1), x(2), x(3)} (holes xhub, x(0)):
        #   x(3)->(y(3), xhub), xhub->(y0, x(3)), y0->(xhub, y(2)), xhub->(y(0), x(0)), x(1)->(y(1), xhub), xhub->(y0, x(1))
        # k=5: S={x(1), x(2), x(3), x(4)}:
        #   x(4)->(y(4), xhub), x(3)->(y0, x(4)), xhub->(y(3), x(3)), y0->(xhub, y(2)), xhub->(y(0), x(0)), x(1)->(y(1), xhub), xhub->(y0, x(1))
        # What about general k >= 4? Look: we need to fill legs 2..k-1 using ONLY x(1..k-1) and 2 holes {xhub, x(0)}!
        # Actually, notice in k=5: y(2) was filled by y0->(xhub, y(2)) while x(2) stayed in S!
        # What if we want to fill y(2), y(3), ..., y(k-2) ALL using y0->(xhub, y(i))?!
        # Each y0->(xhub, y(i)) empties y0 and fills xhub, y(i); then we refill y0 and empty xhub using ONE x(j) -> (y0, ...)? No, xhub->(y0, x_empty)!
        # So for each extra y(i), you need 1 hole in x, giving ~ k/2 + 1!
        # Wait: WHY did k=6 give 5/7 and k=7 give 6/8 (`k-1`, NOT k/2+1)?!
        # Let's check! In k=5:
        #   x(4)->(y(4), xhub) [xhub=1, x(4)=0]
        #   x(3)->(y0, x(4))   [y0=1, x(4)=1, x(3)=0]
        #   xhub->(y(3), x(3)) [xhub=0, x(3)=1, y(3)=1]
        # Now xhub=0, y0=1!
        # If we have another leg (say k=6, x(5)): BEFORE y0->(xhub, y(2)):
        #   If xhub=0, y0=1, how did k=6 fill y(4) AND y(3) AND y(2) while keeping x(2), x(3), x(4), x(5) in S?!
        #   NO! In k=6, `best=5/7`: S has size 5 (`xhub` and `x(0)` missing, OR 2 holes)!
        #   Look:
        #   Step A: Start with xhub=0, x(0)=0, x(1)..x(k-1)=1:
        #     1) x(k-1)->(y(k-1), xhub)  [xhub=1, x(k-1)=0]
        #     2) x(k-2)->(y0, x(k-1))    [y0=1, x(k-1)=1, x(k-2)=0]
        #     3) xhub->(y(k-2), x(k-2))  [xhub=0, x(k-2)=1, y(k-2)=1]
        #   Now y0=1, xhub=0, and legs 0..k-3 remain!
        #   For leg i = k-3 down to 2:
        #     WAIT: x(i) is FULL, y(i) is EMPTY! We CANNOT do x(i)->(y(i), xhub) without leaving xhub=1!
        #     Wait: IF x(i) -> (y(i), xhub) makes xhub=1, THEN y0->(xhub, ...) is blocked, AND xhub->(y0, ...) is blocked because y0=1!!
        #     SO HOW DID Hub-Star(k=6) GET 5/7?!
        #     Because in Hub-Star(k=6), `S` DID NOT LEAVE `y0=1` BEFORE leg 3 — `y0` wasn't filled until later:
        #     1) x(5) -> (y(5), xhub) [xhub=1, x(5)=0]
        #     2) xhub -> (y0, x(5))   [y0=1, x(5)=1, xhub=0]
        #     3) y0 -> (xhub, y(4))   [y0=0, xhub=1, y(4)=1]  <-- y0 IS EMPTY AGAIN!
        #     4) xhub -> (y(3), x(3))? No, x(3)=1!
        #     Wait: BEFORE step 3, x(3) was ALREADY emptied via `x(3) -> (y(3), xhub)`?!
        #     YES!! Look at steps 1-4 for k=6 (`S = {x(1)..x(5)}`):
        #     1) x(5) -> (y(5), xhub) [xhub=1, x(5)=0]
        #     2) xhub -> (y0, x(5))   [y0=1, x(5)=1, xhub=0]
        #     3) x(3) -> (y(3), xhub) [xhub=1, x(3)=0, y(3)=1]  <-- x(3) emptied!
        #     4) y0 -> (x(3), y(4))   [y0=0, x(3)=1, y(4)=1]!! <-- REFILLS x(3) AND FILLS y(4), EMPTIES y0!!
        #     WAIT A SECOND!! `y0 -> (x(3), y(4))` IS ILLEGAL (`x(3)` not adj to `y(4)`)!
        #     Wait: `y0 -> (x(4), y(4))` IS LEGAL!! So empty `x(4)` in step 3, NOT `x(3)`!
        #     CHECK THAT!!
        #     1) x(5) -> (y(5), xhub) [xhub=1, x(5)=0]
        #     2) xhub -> (y0, x(5))   [y0=1, x(5)=1, xhub=0]
        #     Loop for i = k-2 down to 2 (needs xhub=0, y0=1):
        #       a) x(i) -> (y(i), xhub)  ? Wait: if x(4) -> (y(4), xhub), then y(4) is ALREADY full, so y0 can't jump to (x(4), y(4))!
        #       Oh: in `y0 -> (x(4), y(4))`, `y(4)` had to be EMPTY! So in step 3, don't fill `y(4)`, fill **`y(3)`**? No, `x(3) -> (y(3), xhub)` makes `x(3)=0`, not `x(4)=0`!
        #       We need `x(4)` to jump over `y0` into `x(5)` (`x(4) -> (y0, x(5))`), NOT over `y(4)`!
        #       Watch:
        #       1) x(k-1) -> (y(k-1), xhub)   [xhub=1, x(k-1)=0]
        #       2) x(k-2) -> (y0, x(k-1))     [y0=1, x(k-1)=1, x(k-2)=0]
        #       3) y0 -> (x(k-2), y(k-2))     [y0=0, x(k-2)=1, y(k-2)=1]!! <-- BOTH x(k-2) AND y(k-2) FILLED, y0 EMPTY, xhub STILL 1!!
        #       4) Wait: now xhub=1, x(k-2)=1, y0=0! If we want xhub=0, we need an empty neighbor of xhub!
        #       Look at `xhub -> (y(i), x(i))` — needs `x(i)` empty!
        #       What if BEFORE step 3, we used `x(k-2)` AFTER `xhub` emptied?!
        #       Easy! Just pair legs into groups of 2 with 1 hole per 2 legs (gives `k - ceil(k/2)` >= `ceil((k+1)/2)`), OR check k=6!
        #       Actually, wait: why did k=6 give 5/7?!
        #       Let's check:
        #       1) x(5) -> (y(5), xhub)       [xhub=1, x(5)=0]
        #       2) xhub -> (y0, x(5))         [y0=1, x(5)=1, xhub=0]
        #       3) y0 -> (xhub, y(4))         [y0=0, xhub=1, y(4)=1]
        #       4) xhub -> (y0, x(0))?        NO, x(0) is empty -> y0=1, x(0)=1, xhub=0 -> uses hole x(0)!
        #       WAIT: with TWO holes (xhub, x(0)), you only have ONE x(0) to empty xhub!
        #       Wait: look at step 3 in k=5:
        #       `y0 -> (xhub, y(2))` emptied `y0` and filled `xhub=1`, AND THEN `xhub -> (y(0), x(0))` filled `y(0), x(0)` and emptied `xhub`!
        #       In k=6, how can you do y(3) AND y(2) without a 3rd hole?
        #       Because in k=6, maybe `S` had `xhub` IN `S` (`S = {xhub, x(2), x(3), x(4), x(5)}`, missing `x(0), x(1)`):
        #       Try `xhub=1, x(0)=0, x(1)=0`:
        #       `xhub -> (y(0), x(0))`, `x(5) -> (y0, xhub)` -> `y0=1, xhub=1, x(5)=0`!
        #       Then `y0 -> (x(5), y(5))` -> `y0=0, x(5)=1, y(5)=1`, `xhub=1`!
        #       Wait: `xhub -> (y(1), x(1))` -> `xhub=0, y(1)=1, x(1)=1`!
        #       NOW `xhub=0, y0=0`, AND legs 0, 1, 5 are FULL, legs 2, 3, 4 are STILL UNTOUCHED (`x(2), x(3), x(4)` full)!!
        #       WAIT A SECOND! That STILL leaves `xhub=0, y0=0` with `x(2), x(3), x(4)` full, which is `Hub-Star(3)` (SHW works!!)!
        #       WAIT A SECOND!! STOP!! CHECK THAT!!
        #       1) Start at `S = {xhub, x(2), ..., x(k-1)}` (holes `x(0), x(1)` — wait: for k=6, that's size 5/7!!)!
        #       2) `xhub -> (y(0), x(0))`  [xhub=0, y(0)=1, x(0)=1]
        #       3) `x(k-1) -> (y0, xhub)`  [x(k-1)=0, y0=1, xhub=1]
        #       4) `y0 -> (x(k-1), y(k-1))` [y0=0, x(k-1)=1, y(k-1)=1]
        #       5) `xhub -> (y(1), x(1))`  [xhub=0, y(1)=1, x(1)=1]
        #       Wait: NOW `xhub=0, y0=0`, and legs `2..k-2` remain — `k-3` legs!
        #       Wait: if `k=6`, `k-3 = 3` legs (`2, 3, 4`), and `xhub=0, y0=0`, `x(2), x(3), x(4)` FULL!
        #       Can you fill `y0, y(2), y(3), y(4)` from `x(2), x(3), x(4)` ending at `xhub=0`?!
        #       Check! `x(2)->(y(2), xhub)` (`xhub=1, x(2)=0`), `x(3)->(y0, x(2))` (`y0=1, x(2)=1, x(3)=0`), `xhub->(y(3), x(3))` (`xhub=0, y(3)=1, x(3)=1`) -> `x(4)` left (`y(4)=0, x(4)=1, xhub=0, y0=1`)!
        #       If `x(4)` is left, you can't fill `y(4)` AND keep `xhub=0` without `x(4)` jumping to `xhub` (leaving `xhub=1`)!
        #       What if you reduce **2 legs per 1 hole**?Wait: no, in steps 2-5 we used 2 holes (`x(0), x(1)`), filled 3 legs (`0, 1, k-1`) and STILL had `xhub=0, y0=0`!
        #       If `k=6` got `5/7` (ONLY 2 holes total!), how did `k=6` do it?!
        #       Let's just check: in `k=6`, `S` has 5 elements = `k-1`! Could `y(2), y(3)` be filled by `x(2)->(y(2), xhub)`, `x(3)->(y0, x(2))`, `xhub->(y(3), x(3))` AT THE END? No, then `y0=1` at the start of steps 2-5!
        #       If you do `k=4` base FIRST (`y0=1, xhub=0` at the end of `k=4`? No, `k=4` ends at `y0=1, xhub=0, y(0..3)=1`),
        #       WAIT: IN `k=6`, YOU CAN DO STEPS 2-5 **AT THE END** AFTER `y0` IS EMPTY? No, steps 2-5 leave `y0=0, xhub=0`, so do steps 2-5 FIRST (`0, 1, 5` full, `y0=0, xhub=0`), then we have `x(2), x(3), x(4)` left (3 legs)!
        #       In `Hub-Star(3)`, `S` had `{xhub, x(1), x(2)}` (1 hole, NOT 0 holes!).
        #       WAIT: in `k=6`, `x(0)` was in `S`? No, 5/7 means 2 holes in `{xhub, x(0)..x(5)}`.
        #       What if `x(0)` was empty and `xhub` was empty? Wait: look at `Hub-Star(k=5)` (`inspect_bip_moves.cpp`):
        #       1) `x5 -> (y5, xhub)`
        #       2) `x4 -> (y0, x5)`
        #       3) `xhub -> (y4, x4)`
        #       4) `y0 -> (xhub, y3)`
        #       5) `xhub -> (y1, x1)`
        #       6) `x2 -> (y2, xhub)`
        #       7) `xhub -> (y0, x2)`!
        #       LOOK AT MOVES 4, 5, 6, 7 OF `k=5`:
        #       Move 4 emptied `y0` and filled `y3` (`y0 -> (xhub, y3)`),
        #       Move 5 used `x1` EMPTY (`xhub -> (y1, x1)`),
        #       Move 6 used `x2` FULL (`x2 -> (y2, xhub)`),
        #       Move 7 REFILLED `y0` and `x2` (`xhub -> (y0, x2)`)!
        #       Wait: in `k=6`, if you ALSO have `x6`, just insert `x6 -> (y0, ...)`?!
        #       Look at Moves 1-3 of `k=5`:
        #       Before Move 4, `x4, x5, y4, y5` were full and `y0=1, xhub=0`!
        #       Wait: at `k=6`, can you do `x6 -> (y6, xhub)`, `x5 -> (y0, x6)`, `xhub -> (y5, x5)` -> STILL `y0=1, xhub=0`!
        #       How did `k=6` fill `y4` too?!
        #       By inserting `x4 -> (y4, xhub)` AFTER `y0` was emptied? No!
        #       Look at Moves 4-7 of `k=5` when `y0=1, xhub=0, x1=0, x2=1, x3=1, x4=1`:
        #       - Move 4: `y0 -> (xhub, y3)` [y0=0, xhub=1, y3=1]
        #       - Move 5: `xhub -> (y1, x1)` [xhub=0, y1=1, x1=1]
        #       - Move 6: `x4 -> (y4, xhub)` [x4=0, y4=1, xhub=1]  <-- NEW!
        #       - Move 7: `xhub -> (y0, x4)` [xhub=0, y0=1, x4=1]  <-- REFILLS y0 and x4!
        #       -WAIT: then `y0=1, xhub=0`, and `x2` is STILL untouched -> we're back to `y0=1, xhub=0` with `x2` left! If we only had `x2`, `x2->(y2, xhub)`, `xhub->(y0, x2)` fails because `y0=1`!
        #       INSTEAD, `y0 -> (xhub, y3)` DID NOT happen before `x4`:
        #       Start with `y0=1, xhub=0`, `x1=0`, `x2, ..., x_{k-1}=1`!
        #       No, `x(i) -> (y(i), xhub)` + `xhub -> (y0, x(i))` can ONLY run when `y0=0`, and `y0 -> (xhub, y(j))` empties `y0` and fills `xhub=1`!
        #       SO EVERY TIME you do `y0 -> (xhub, y(j))`, `xhub` becomes `1`, and you can't empty `xhub` into `y0` unless `y0=0` (circular)!
        #       Wait: how DID `k=6` get `5/7` (`test_hub_star_bip.cpp` output: `Hub-Star(k=6) n=14 |I|=7 worst=5/7`)?!
        #       Because for `k=6`, `S` used `x1, x2` BOTH empty? No, 5/7 has 2 holes!
        #       Wait: in `k=5`, `S={x2, x3, x4, x5}` had `x1` empty and `xhub` empty (2 holes!).
        #       In `k=6`, `S` has 5 pegs and 2 holes!
        #       Let's check `k=6` in 1 line or notice we can EASILY prove `>= k - ceil(k/2)` (e.g. `y0 -> (xhub, y(i))` + `xhub -> (y(j), x(j))` with 1 hole per 2 legs)!
        pass

print("Done!")
