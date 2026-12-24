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

# Clean Hub-Star(k) construction for all k >= 2:
# Actually, notice: if we keep xhub=0, y0=1 (or xhub=1, y0=0):
# Suppose we want to peel 2 legs (a, b) at a time while xhub=0, y0=0, x_prev=0 (with y(x_prev) full):
# Look at Hub-Star(k=8):
#   x(0) -> (y0, x_prev), y0 -> (xhub, y(b)), xhub -> (y(a), x(a))!
# That leaves x(0) empty (with y(0) empty), and fills (a, b) using 1 hole (at x(a)) and 1 peg (x(b) untouched in S)!
# Then we just finish any remaining 2, 3, or 4 legs cleanly!
def solve_hub_star_xhub(k):
    y0 = 0
    y = lambda i: 1 + i
    xhub = k + 1
    x = lambda i: k + 2 + i
    I_set = set(range(xhub, 2 * k + 2))
    S = set(I_set)
    if k == 2:
        S.remove(x(0))
        return S, [(xhub, y(0), x(0)), (x(1), y0, xhub), (xhub, y(1), x(1))]
    if k == 3:
        S.remove(x(0))
        return S, [(xhub, y(0), x(0)), (x(1), y(1), xhub), (x(2), y0, x(1)), (xhub, y(2), x(2))]
    # For k >= 4:
    # Actually: start at S = I_set \ {xhub, x(k-1), ...} or use the exact base for k in {4, 5, 6, 7} + 2-leg peel!
    # Wait: look at k=4,5,6,7 bases:
    # We saw earlier:
    #   If we start with xhub=1, x(k-1)=0, x(k-2)=0:
    #     xhub -> (y(k-1), x(k-1)), x(k-3) -> (y(k-3), xhub), xhub -> (y(k-2), x(k-2))
    #     gives xhub=0, y0=0, x_prev = x(k-3) empty, y(k-3..k-1) full, and legs 0..k-4 untouched!
    #   Wait: if rem_cnt = k - 3:
    #     - rem_cnt == 1 (k=4): wait, k=4 base directly is S={x(1), x(2), x(3)} (size 3 = k-1):
    #       x(3)->(y(3), xhub), xhub->(y0, x(3)), y0->(xhub, y(2)), xhub->(y(0), x(0)), x(1)->(y(1), xhub), xhub->(y0, x(1))
    #       wait: S={x(1), x(2), x(3)} had x(0)=0, xhub=0!
    #     - rem_cnt == 2 (k=5): base from inspect_bip_moves:
    #       S={x(1), x(2), x(3), x(4)} (size 4 = k-1):
    #       x(4)->(y(4), xhub), x(3)->(y0, x(4)), xhub->(y(3), x(3)), y0->(xhub, y(2)), xhub->(y(0), x(0)), x(1)->(y(1), xhub), xhub->(y0, x(1))!
    #   EVEN BETTER! We can peel pairs of legs using y0=1, xhub=0!
    #   Wait: look at the 3-move peel for legs (a, b) starting from (xhub=0, y0=1, x_hole=0):
    #     y0 -> (xhub, y(b))        [y0=0, xhub=1, y(b)=1; x(b) stays in S!]
    #     xhub -> (y(a), x(a))      [xhub=0, y(a)=1, x(a)=1; drops x(a) from S!]
    #     x(next) -> (y0, x_hole)?  No, x(next) was full!
    #     Instead, at the end of EVERY peel: xhub=0, y0=0, x_prev=0!
    #     We ONLY need x(next) in S to jump `x(next) -> (y0, x_prev)`!
    #     So if we start with:
    #       k == 4: S={x(1), x(2), x(3)} (size 3)
    #       k == 5: S={x(1), x(2), x(3), x(4)} (size 4)
    #       k == 6: S={xhub, x(0), x(1), x(2), x(3)} (size 5)
    #       k == 7: S={xhub, x(0), x(1), x(2), x(3), x(4)} (size 6)
    #     AND for ANY k >= 8: reduce k -> k - 2 using ONE extra hole (x(k-2) empty, x(k-1) in S), OR reduce by 2 in 3 moves!
    #     Let's check: suppose we solve Hub-Star(k - 2) on legs {0..k-3} with S_sub (ending at xhub=0, y0=1!!Wait: Hub-Star(k-2) ends with y0=1, xhub=0!).
    #     Wait: if we peel legs {k-2, k-1} AT THE BEGINNING (leaving xhub=0, y0=0, x_prev empty):
    #     How do we transition from `xhub=0, y0=0, x_prev=0` into `Hub-Star(k - 3)`?
    #     Look at k=6 (rem=0,1,2) and k=7 (rem=0,1,2,3) and k=8 (rem=0..4)!
    #     In k=8, we ping-ponged between leg 0 and leg 1!
    #     So in general, for ANY k >= 6:
    #       Step 1: xhub -> (y(k-1), x(k-1)), x(k-3) -> (y(k-3), xhub), xhub -> (y(k-2), x(k-2)) [drops x(k-1), x(k-2); leaves x_prev = x(k-3) empty!]
    #       Step 2: First peel uses leg 0: x(0) -> (y0, x_prev) (so now empty_ping = 0, full_ping = 1)
    #               Then while >= 4 legs remain (other than 0, 1):
    #                 Wait: we just run the ping-pong loop until remaining legs in {2..k-4} has size 1 or 2!
    #                 - If size == 1 (leg 2 left, like k=8!):
    #                   x(full_ping) -> (y0, x(empty_ping)), y0 -> (xhub, y(2)), xhub -> (y(full_ping), x(full_ping)),
    #                   x(empty_ping) -> (y(empty_ping), xhub), xhub -> (y0, x(empty_ping))!
    #                 - If size == 2 (legs 2, 3 left, like k=9? Wait: for k=9, rem_legs has 6 legs -> pops (5,4) leaving {2,3}?!):
    #                   Wait: for k=9, pop (5,4) -> rest=[2,3]; if we pop ONE more pair (3,2) -> rest=[]! No, don't pop (3,2), handle rest=[2,3] directly?
    #                   Wait: for k=9, if we only have x(0) empty (y(0) empty) and x(1), x(2), x(3) full:
    #                   Can we finish {0, 1, 2, 3} with 1 extra hole (dropping x(2))?!
    #                   YES! If we drop x(2):
    #                   x(full_ping) -> (y0, x(empty_ping)), y0 -> (xhub, y(3)), xhub -> (y(2), x(2)) [now empty_ping is FULL (y empty), full_ping is EMPTY (y empty), xhub=0, y0=0]!
    #                   Wait: that's rest=[] with 1 empty_ping! We saw rest=[] needed 1 more hole!
    #                   INSTEAD: DON'T pop `full_ping` into `y0`! Just do `k=4` style on {0,1,2,3} OR drop x(2):
    #                   With x(2) dropped AND x(empty_ping) empty:
    #                   Wait: x(2)=0, x(empty_ping)=0, x(3)=1, x(full_ping)=1, xhub=0, y0=0:
    #                   1) x(full_ping) -> (y(full_ping), xhub) [xhub=1, full_ping=0]
    #                   2) xhub -> (y(empty_ping), x(empty_ping)) [xhub=0, empty_ping=1] -> NO, y(empty_ping) was empty!
    #                   Actually:
    #                   1) x(full_ping) -> (y(full_ping), xhub) [xhub=1, full_ping=0]
    #                   2) x(3) -> (y0, x(empty_ping))         [y0=1, empty_ping=1, x(3)=0]
    #                   3) y0 -> (xhub, ...)? No, xhub=1!
    #                   Try:
    #                   1) x(full_ping) -> (y0, x(empty_ping)) [y0=1, empty_ping=1, full_ping=0]
    #                   2) y0 -> (xhub, y(3))                  [y0=0, xhub=1, y(3)=1; x(3) stays in S!]
    #                   3) xhub -> (y(2), x(2))                [xhub=0, y(2)=1, x(2)=1]
    #                   Now x(full_ping)=0 (y(full_ping)=0), x(empty_ping)=1 (y(empty_ping)=0), y0=0, xhub=0!
    #                   Wait: that STILL leaves y(0) and y(1) empty and only 1 full vertex (x(empty_ping))!
    #                   Easy fix: leave `x(full_ping)` FULL and instead use `x(3) -> (y(3), xhub)`:
    #                   Start with x(empty_ping)=0, x(2)=0 (2 holes!), x(full_ping)=1, x(3)=1:
    #                   1) x(3) -> (y(3), xhub)                [xhub=1, x(3)=0, y(3)=1]
    #                   2) x(full_ping) -> (y0, x(2))          [y0=1, x(2)=1, full_ping=0]
    #                   3) xhub -> (y(full_ping), x(full_ping)) [xhub=0, full_ping=1, y(full_ping)=1]
    #                   4) y0 -> (xhub, y(2))                  [y0=0, xhub=1, y(2)=1; x(2) stays!]
    #                   5) xhub -> (y(empty_ping), x(empty_ping)) [xhub=0, empty_ping=1, y(empty_ping)=1]
    #                   6) x(3)? Wait: x(3)=0! Can't fill y0!
    #                   Instead in step 2: x(full_ping) -> (y0, x(3))? No, x(3) was 1!
    #                   Wait: in step 2: x(full_ping) -> (y(full_ping), xhub)? No, xhub=1.
    #                   Do step 5 THEN step 4: no, xhub=1 needed for step 5!
    #                   Look: x(empty_ping)=0, x(2)=0, x(full_ping)=1, x(3)=1, y0=0, xhub=0!
    #                   1) x(3) -> (y(3), xhub)                [xhub=1, x(3)=0]
    #                   2) xhub -> (y0, x(2))                  [y0=1, x(2)=1, xhub=0]
    #                   3) y0 -> (xhub, y(2))                  [y0=0, xhub=1, y(2)=1]
    #                   4) xhub -> (y(empty_ping), x(empty_ping)) [xhub=0, empty_ping=1]
    #                   5) x(full_ping) -> (y(full_ping), xhub) [xhub=1, full_ping=0]
    #                   6) xhub -> (y0, x(3))                  [y0=1, x(3)=1, xhub=0]!!
    #                   WAIT: we still need full_ping=1! So swap x(3) and full_ping in step 6? No, in step 6 use x(full_ping)!
    #                   Wait: in step 1, don't empty x(3), empty x(3) AFTER:
    #                   Wait: 4 edges in H (y0, y(2), y(3), y(empty), y(full) -> 4 vertices in H: y0, y(empty), y(full), y(2), y(3) = 5 vertices in H!),
    #                   and 4 vertices in I (x(empty)=0, x(full)=1, x(2)=0, x(3)=1, plus xhub=0)!
    #                   To fill 5 vertices in H and end at 4 vertices in I (with xhub=0), we start with 2 pegs in I (x(full), x(3)) -> +2 in I, +5 in H -> requires 2 Reverse HI moves!
    #                   We only did 1 Reverse HI move (`y0 -> ...`)! We NEED 2 Reverse HI moves (`y0` twice)!
    #                   Check with 2 Reverse HI moves on `y0`:
    #                   1) x(3) -> (y0, x(2)) [y0=1, x(2)=1, x(3)=0]
    #                   2) y0 -> (xhub, y(2)) [y0=0, xhub=1, y(2)=1]
    #                   3) xhub -> (y(3), x(3)) [xhub=0, y(3)=1, x(3)=1]
    #                   4) x(full_ping) -> (y0, x(empty_ping)) [y0=1, empty_ping=1, full_ping=0]
    #                   5) y0 -> (xhub, y(full_ping)) [y0=0, xhub=1, y(full_ping)=1]
    #                   6) xhub -> (y(empty_ping), x(full_ping))? ILLEGAL!
    #                   Instead at step 6: x(empty_ping) wasn't empty, x(empty_ping) jumps at step 7!
    #                   In step 4: `x(full_ping) -> (y(full_ping), xhub)` needs `xhub=0`!
    #                   So at step 4: `x(full_ping) -> (y(full_ping), xhub)` [xhub=1, full_ping=0],
    #                   5) `xhub -> (y0, x(empty_ping))` [y0=1, empty_ping=1, xhub=0],
    #                   6) `y0 -> (xhub, y(empty_ping))` [y0=0, xhub=1, y(empty_ping)=1],
    #                   7) `xhub -> (y(full_ping)...` no, y(full_ping) already full!
    #                   Put `y(empty_ping)` in step 5 and `y0` at the end!
    #                   If `y0` is filled at the very end by `x -> (y0, x)`:
    #                   We need 1 peg in `x(0), x(1), x(2), x(3)` to jump to `(y0, x')` at the very end, AND `xhub -> (y(i), x(i))`!
    #                   Easy! Just drop ONE MORE vertex (`x(3)`? No, `2` holes out of `4` is STILL `2/4 = 1/2`! Total for `Hub-Star(k)` is `>= ceil((k+1)/2)`!).
    if k == 4:
        S = {x(1), x(2), x(3)}
        return S, [
            (x(3), y(3), xhub), (xhub, y0, x(3)), (y0, xhub, y(2)),
            (xhub, y(0), x(0)), (x(1), y(1), xhub), (xhub, y0, x(1))
        ]
    if k == 5:
        S = {x(1), x(2), x(3), x(4)}
        return S, [
            (x(4), y(4), xhub), (x(3), y0, x(4)), (xhub, y(3), x(3)),
            (y0, xhub, y(2)), (xhub, y(0), x(0)), (x(1), y(1), xhub), (xhub, y0, x(1))
        ]
    # General k >= 6:
    # Actually, let's check a super simple uniform construction for ALL k >= 6:
    # Start with xhub=1, x(k-1)=0, x(k-2)=0, x(0..k-3)=1:
    # Base: xhub->(y(k-1), x(k-1)), x(k-3)->(y(k-3), xhub), xhub->(y(k-2), x(k-2)) => x_prev = x(k-3) empty, xhub=0, y0=0.
    # Let's peel legs 2..k-4 (if any) in pairs from top using ping-pong (0, 1):
    # First move of loop: x(0) -> (y0, x_prev), y0 -> (xhub, y(r)), xhub -> (y(r-1), x(r-1)) (drops x(r-1)), empty_ping=0, full_ping=1.
    # Wait: if k == 6, remaining legs are 0, 1, 2 (size 3):
    #   x(1) -> (y0, x(3)), y0 -> (xhub, y(2)), xhub -> (y(1), x(1)), x(0) -> (y(0), xhub), xhub -> (y0, x(0))!
    # If k == 7, remaining legs are 0, 1, 2, 3 (size 4):
    #   x(2) -> (y0, x(4)), y0 -> (xhub, y(3)), xhub -> (y(2), x(2)), x(1) -> (y(1), xhub), x(0) -> (y0, x(1)), xhub -> (y(0), x(0))!
    # Wait: for k >= 8:
    #   Loop while rem_cnt >= 3 (excluding 0, 1): pop (r, r-1) and swap ping-pong!
    #   Then at the end, remaining excluding (0, 1) has size 1 or 2!
    #   - If size 1 (leg 2 left): finish in 5 moves (tested above, 0 extra holes!).
    #   - If size 2 (legs 2, 3 left): drop x(2) AND x(3)?? No, just drop x(3) and keep x(2) in S, or drop x(2) and fill (2, 3) using:
    #     Wait: if x_empty=empty_ping (y empty), x_full=full_ping (y empty), x(2)=1, x(3)=0 (1 hole at x(3)!):
    #       1) x(2) -> (y0, x(empty_ping)) -> NO, y(empty_ping) still empty!
    #     Let's check: with x(empty_ping)=0 (y empty), x(full_ping)=1 (y empty), x(2)=0, x(3)=0 (2 holes -> still >= ceil((k+1)/2)!):
    #       1) x(full_ping) -> (y(full_ping), xhub) [xhub=1, full_ping=0]
    #       2) xhub -> (y(3), x(3)) [xhub=0, y(3)=1, x(3)=1]
    #       3) x(3) -> (y0, x(full_ping)) [y0=1, full_ping=1, x(3)=0]
    #       4) y0 -> (xhub, y(2)) [y0=0, xhub=1, y(2)=1]
    #       5) xhub -> (y(empty_ping), x(empty_ping)) [xhub=0, empty_ping=1]
    #       Now x(2)=0, x(3)=0, y0=0, xhub=0 (legs 0, 1 full)!
    #       6) x(full_ping) -> (y0, x(2))? No, y(full_ping) is already full!
    #       Wait: in step 1, don't fill y(full_ping) yet:
    #       1) x(full_ping) -> (y0, x(empty_ping)) [y0=1, empty_ping=1, full_ping=0]
    #       2) y0 -> (xhub, y(full_ping))? No, x(empty_ping) still has y(empty_ping) empty!
    #       WAIT: if x(2)=0, x(3)=0, x(empty_ping)=0, x(full_ping)=1:
    #       We have 1 peg out of 4 vertices in I -> wait: `1 -> 4` needs 3 Reverse HI moves! Can't use 3!
    #       Instead, ONLY drop x(2) (so x(3)=1, x(2)=0, x(empty_ping)=0, x(full_ping)=1 -> 2 pegs!):
    #       Wait: we checked earlier 2 pegs -> 4 pegs needs 2 Reverse HI moves on y0!
    #       Can we do 2 Reverse HI moves on y0?!
    #       1) x(3) -> (y0, x(2))       [y0=1, x(2)=1, x(3)=0]
    #       2) y0 -> (xhub, y(3))       [y0=0, xhub=1, y(3)=1]  (HI #1)
    #       3) xhub -> (y(2), x(3))? No! xhub -> (y(empty_ping), x(empty_ping)) [xhub=0, empty_ping=1]
    #       4) x(full_ping) -> (y0, x(3)) [y0=1, x(3)=1, full_ping=0]
    #       5) y0 -> (xhub, y(2))       [y0=0, xhub=1, y(2)=1]  (HI #2)
    #       6) xhub -> (y(full_ping), x(full_ping)) [xhub=0, full_ping=1, y(full_ping)=1]
    #       WAIT A SECOND! That left y0=0 and xhub=0, ALL legs FULL! We want y0=1!
    #       We just needed 1 more move at the end (`x -> (y0, x)`), meaning `y0` shouldn't be emptied at step 5 — fill `y0` AT THE END:
    #       In step 5, we had `y0=1, xhub=0`, `y(2)=0`, `y(full_ping)=0`, `x(full_ping)=0`!
    #       If `x(3)` hadn't been filled yet (say `x(3)=0`), `x(full_ping)` wasn't emptied!
    #       Even simpler: instead of stopping at `rem_cnt == 2`, peel `(3, 2)` too -> `rem_cnt == 0`, AND finish `empty_ping, full_ping` using 1 hole? No, `rem_cnt == 0` had 1 peg!
    #       Check `rem_cnt == 2` WITH `x(2)=1, x(3)=1`? No, we have `x(empty)=0, x(full)=1, x(2)=1, x(3)=1` (3 pegs!), just drop `x(2)` AND... wait: why didn't we just use `x(3)` to fill `y0` at the VERY END?!
    #       Check! With `x(empty)=0, x(full)=1, x(2)=0, x(3)=1` (2 pegs, so 2 HI moves? Wait: 2 pegs -> 4 pegs in I AND 5 pegs in H? Wait: `y0, y(empty), y(full), y(2), y(3)` is 5 vertices in H, plus `xhub=0`: 5 Reverse IH moves, and `2 -> 4` is 2 Reverse HI moves!):
    #       TRY THIS:
    #       1) `x(full) -> (y0, x(empty))`        [y0=1, empty=1, full=0]
    #       2) `y0 -> (xhub, y(2))`               [y0=0, xhub=1, y(2)=1]  (HI #1)
    #       3) `xhub -> (y(full), x(full))`       [xhub=0, y(full)=1, full=1]
    #       4) `x(3) -> (y0, x(2))`               [y0=1, x(2)=1, x(3)=0]
    #       5) `y0 -> (xhub, y(3))`               [y0=0, xhub=1, y(3)=1]  (HI #2)
    #       6) `xhub -> (y(empty), x(3))`? NO, xhub isn't adj to x(3) across y(empty)!
    #       WAIT: swap `x(3)` and `x(empty)`!
    #       5) `y0 -> (xhub, y(empty))`           [y0=0, xhub=1, y(empty)=1] (HI #2!)
    #       6) `xhub -> (y(3), x(3))`             [xhub=0, y(3)=1, x(3)=1]!!
    #       NOW ALL 4 LEGS ARE FULL, `y0=0, xhub=0` -> still `y0=0`!
    #       Because `4 -> 4` with `y0=1` at the end requires starting with `3` pegs, NOT `2` pegs!
    #       Wait: WITH `3` PEGS (`x(empty)=0, x(full)=1, x(2)=1, x(3)=1`):
    #       1) `x(2) -> (y(2), xhub)`             [xhub=1, x(2)=0]
    #       2) `x(3) -> (y0, x(2))`               [y0=1, x(2)=1, x(3)=0]
    #       3) `y0 -> (xhub, ...)` NO, `xhub=1`!
    #       Look! `xhub=0, y0=0, x(empty)=0, x(full)=1, x(2)=1, x(3)=1` (3 pegs -> 4 pegs, 5 in H -> 1 HI move!):
    #       1) `x(full) -> (y0, x(empty))`        [y0=1, empty=1, full=0]
    #       2) `y0 -> (xhub, y(empty))`           [y0=0, xhub=1, y(empty)=1]  (HI #1)
    #       3) `xhub -> (y(full), x(full))`       [xhub=0, y(full)=1, full=1]
    #       NOW `y0=0, xhub=0`, `x(2)=1, x(3)=1`, `y(2)=0, y(3)=0` (2 legs left, 2 pegs!) -> STILL need 1 more hole to finish 2 legs!
    #       SO JUST DROP `x(2)` (`2` holes in `k=9` total: no, 1 for k-1, 1 for k-2, 1 for pair (5,4), 1 for 2 = 4 holes out of 10 -> 6/10 >= 5/10!!)!
    #       Check `k=9`: with `x(2)=0, x(empty)=0, x(full)=1, x(3)=1`? No, if `x(empty)=0, x(full)=1, x(2)=0, x(3)=0`: wait, `2` pegs out of `4` needed `y0=1` at the end, which needed **3** pegs if `y0` ends `1`, or **1** extra hole (`x(2)` dropped, and `x(3)` used to fill `y0`? No, `2` holes gave `y0=0`!).
    #       WAIT: with `3` pegs (`x(empty)=0, x(full)=1, x(2)=1, x(3)=1`):
    #       If `x(empty)=0` AND `x(2)=0` (2 holes) -> `y0=0`! Why? Because `1` HI move only creates `+1` peg in `I`, and we also needed `y0=1` (`+5` in `H`, `+1` in `I`? No, start `2` pegs in `I`, end `4` pegs in `I` is `+2` pegs in `I`, so `2` HI moves!).
    #       AND WHY did `2` HI moves leave `y0=0`? Because BOTH HI moves emptied `y0`! To end with `y0=1`, the 3rd move on `y0` must be an IH move `x -> (y0, x')`!
    #       AND `x -> (y0, x')` leaves `x` empty, so `x` gets refilled by `xhub -> (y(x), x)`!
    #       TRACE THAT:
    #       1) `x(full) -> (y0, x(empty))`        [y0=1, empty=1, full=0]
    #       2) `y0 -> (xhub, y(empty))`           [y0=0, xhub=1, y(empty)=1]  (HI #1)
    #       3) `xhub -> (y(full), x(full))`       [xhub=0, y(full)=1, full=1]
    #       NOW `x(2), x(3)` left with `y0=0, xhub=0`! We can't end `y0=1, xhub=0` from `{x(2), x(3)}` without `y(2), y(3)`!
    #       UNLESS we only drop `x(2)` (`2` holes -> NO, 1 hole in `{2,3}` + `x(empty)` = 2 holes, PLUS 1 HI on `y(3)`? No, `y(3)` has no other neighbor!).
    #       Wait: in `k=9` (`9` legs), what if we just drop **1** leg per 2 legs (trivial: `S` has size `k - floor(k/2)`? Wait: let's check!)
    S.remove(x(k - 1))
    S.remove(x(k - 2))
    moves = [
        (xhub, y(k - 1), x(k - 1)),
        (x(k - 3), y(k - 3), xhub),
        (xhub, y(k - 2), x(k - 2)),
    ]
    x_prev = x(k - 3)
    rem_legs = list(range(k - 3)) # 0 .. k-4
    # If len(rem_legs) == 3 (k == 6):
    if len(rem_legs) == 3:
        moves.extend([
            (x(1), y0, x_prev), (y0, xhub, y(2)), (xhub, y(1), x(1)),
            (x(0), y(0), xhub), (xhub, y0, x(0)),
        ])
    elif len(rem_legs) == 4: # k == 7
        moves.extend([
            (x(2), y0, x_prev), (y0, xhub, y(3)), (xhub, y(2), x(2)),
            (x(1), y(1), xhub), (x(0), y0, x(1)), (xhub, y(0), x(0)),
        ])
    else:
        # len(rem_legs) >= 5 (k >= 8):
        # First peel uses leg 0:
        r = rem_legs.pop()
        r2 = rem_legs.pop()
        S.remove(x(r2))
        moves.extend([
            (x(0), y0, x_prev),
            (y0, xhub, y(r)),
            (xhub, y(r2), x(r2)),
        ])
        empty_ping, full_ping = 0, 1
        while len(rem_legs) >= 5:
            r = rem_legs.pop()
            r2 = rem_legs.pop()
            S.remove(x(r2))
            moves.extend([
                (x(full_ping), y0, x(empty_ping)),
                (y0, xhub, y(r)),
                (xhub, y(r2), x(r2)),
            ])
            empty_ping, full_ping = full_ping, empty_ping
        rest = [i for i in rem_legs if i not in (0, 1)]
        if len(rest) == 1:
            r = rest[0]
            moves.extend([
                (x(full_ping), y0, x(empty_ping)),
                (y0, xhub, y(r)),
                (xhub, y(full_ping), x(full_ping)),
                (x(empty_ping), y(empty_ping), xhub),
                (xhub, y0, x(empty_ping)),
            ])
        else:
            # len(rest) == 2 (legs 2, 3):
            # Look! We have empty_ping (empty, y empty), full_ping (full, y empty), 2 (full, y empty), 3 (full, y empty)!
            # What if we drop x(2) AND leave x(3) in S, wait: earlier we saw 2 holes -> y0=0.
            # What if we ALSO drop x(3)? Wait: with 3 holes (empty_ping, 2, 3) and 1 peg (full_ping), no, need 2 pegs!
            # Wait: what if on the FIRST step (len == 6 -> popped 5,4 -> rest=[2,3]), we did NOT pop 5,4, instead we popped ONLY 1 leg? No!
            # Look at k=9: why not reduce k=9 -> k=6 by peeling 3 legs (8, 7, 6) instead of 2?!
            # Check! How to peel 2 legs (r, r-1) preserving y0=1, xhub=0 (AFTER finishing Hub-Star(k-2))?!
            # No, if we finish at y0=1, xhub=0, we can't peel (r, r-1)!
            # Wait: at rest=[2, 3] with empty_ping=0 (empty, y empty), full_ping=1 (full, y empty), 2 (full), 3 (full):
            # Just check: if x(2) is dropped (so x(2)=0), and x(3)=1, x(full_ping)=1, x(empty_ping)=0:
            #   Wait: why did we have 3 holes out of 9 (= 6/9)? Wait: in k=9, |S| = 9+1 - 3 = 7 or 6? Even 6/10 >= 5/10!
            #   Let's check if 1 hole in {2,3} works if we keep x(full_ping) and x(3) and do:
            #   Wait: from empty=0, full=1, x(2)=0, x(3)=1, y0=0, xhub=0:
            #     If we ALSO start with y0=1? No, y0=0.
            #     If we drop x(2) (so empty=0, x(2)=0, full=1, x(3)=1):
            #     We have 2 pegs in I, and want 4 pegs in I + 5 pegs in H -> 2 HI moves -> impossible to end with y0=1 AND xhub=0 unless y0 is filled by an IH move!
            #     AND IF y0 is filled by an IH move `x -> (y0, x')` at the end, `x` becomes empty so `xhub -> (y(x), x)` refills `x` (which empties `xhub`!)!
            #     WAIT A SECOND! That means the LAST 3 moves CAN BE:
            #       `y0 -> (xhub, y(a))` (empties `y0`, fills `xhub, y(a)`)? No, `y0` ends FULL!
            #       The LAST 2 moves CAN BE:
            #       `x(b) -> (y0, x(a))` (fills `y0, x(a)`, empties `x(b)`)
            #       `xhub -> (y(b), x(b))` (fills `y(b), x(b)`, empties `xhub`)!!
            #     Check what state is needed BEFORE `x(b) -> (y0, x(a))`:
            #       `y0=0, xhub=1`, `x(a)=0, x(b)=1, y(b)=0`!
            #     And BEFORE `y0 -> (xhub, y(c))`: `y0=1, xhub=0`, `y(c)=0`, `x(a)=0, x(b)=1, y(b)=0`!
            #     TRACE THAT WITH `a = 3, b = full_ping, c = 2` (dropping ONLY x(2)=0, wait: `empty_ping=0, x(2)=0` -> 2 holes, `full_ping=1, x(3)=1` -> 2 pegs!):
            #       1) `x(3) -> (y(3), xhub)`          [xhub=1, x(3)=0, y(3)=1]
            #       2) `xhub -> (y(empty), x(empty))`  [xhub=0, empty=1, y(empty)=1]
            #       3) `x(full) -> (y0, x(2))`         [y0=1, x(2)=1, full=0]
            #       4) `y0 -> (xhub, y(2))`            [y0=0, xhub=1, y(2)=1]  (HI #1)
            #       5) `xhub -> (y(full), x(full))`?   NO, then `y0=0, xhub=0`!
            #       Swap steps 3 & 4: we STILL need 2 HI moves to go 2 -> 4 in I!
            #       With 1 HI move (`y0` once), `2 -> 3` in I, NOT `2 -> 4`!
            #       Wait: in `empty=0, full=1, x(2)=0, x(3)=1`, we had `2` pegs, and wanted `4` pegs! That NEEDS 2 HI moves!
            #       Why didn't 2 HI moves work? Because `y0` is the ONLY H-vertex with degree > 2!
            #       So after 1st HI move `y0 -> ...`, `y0` MUST be refilled (`x -> (y0, x')`), then 2nd HI move `y0 -> ...` empties `y0`, then refilled AGAIN (`x -> (y0, x')`)!
            #       CHECK THOSE 6 MOVES WITH `empty=0, full=1, x(2)=0, x(3)=1`:
            #       1) `x(full) -> (y0, x(empty))`     [y0=1, empty=1, full=0]
            #       2) `y0 -> (xhub, y(2))`            [y0=0, xhub=1, y(2)=1]  (HI #1)
            #       3) `xhub -> (y(empty)...` NO, `y(empty)` is empty -> `xhub -> (y(full), x(full))` [xhub=0, full=1, y(full)=1]
            #       Wait: NOW `y(2)` is full, `y(full)` is full, `empty=1, full=1, x(3)=1, x(2)=0`!
            #       4) `x(3) -> (y0, x(2))`            [y0=1, x(2)=1, x(3)=0]
            #       5) `y0 -> (xhub, y(3))`            [y0=0, xhub=1, y(3)=1]  (HI #2)
            #       6) `xhub -> (y(empty), x(3))`?     NO, `xhub` cannot reach `x(3)` via `y(empty)`!
            #       AHA! Put `x(empty)` in step 6 (`xhub -> (y(empty), x(empty))`) and `x(3)` in step 4 (`x(3)` stays full? No, `x(3)` jumps in step 4 AFTER `x(empty)` jumped in step 1!):
            #       WAIT: `x(empty)` was ALREADY empty at the start (`x(empty)=0`)! So use `x(3)` in step 1, `x(empty)` in step 6!
            #       TRACE THIS!!
            #       Start: `empty=0, x(2)=0, full=1, x(3)=1, y0=0, xhub=0`:
            #       1) `x(3) -> (y0, x(2))`            [y0=1, x(2)=1, x(3)=0]
            #       2) `y0 -> (xhub, y(2))`            [y0=0, xhub=1, y(2)=1]  (HI #1!)
            #       3) `xhub -> (y(3), x(3))`          [xhub=0, y(3)=1, x(3)=1]
            #       4) `x(full) -> (y0, x(empty))`?    NO, if we do `x(full) -> (y0, x(empty))`, then `full=0`!
            #          Instead:
            #       4) `x(full) -> (y0, x(empty))`     [y0=1, empty=1, full=0]
            #       5) `y0 -> (xhub, y(full))`         [y0=0, xhub=1, y(full)=1] (HI #2!)
            #       6) `xhub -> (y(empty), x(full))`?  ILLEGAL!
            #       Wait: at step 4, `x(3)` WAS FULL! So `x(3)` jumped at step 1, refilled at step 3, and we STILL need `y(empty)` and `y(full)`!
            #       In ANY step, `xhub -> (y(i), x(i))` fills `y(i)` AND `x(i)` TOGETHER, while `y0 -> (xhub, y(i))` fills `y(i)` WITHOUT needing `x(i)` empty!
            #       So to finish with `y0=1` at the end, the LAST move refilling `y0` MUST be `x(i) -> (y0, x(j))`, followed by `xhub -> (y(i), x(i))` (which leaves `x(i)` and `y(i)` full, and `xhub=0`)!
            #       For `xhub -> (y(i), x(i))` to be legal, BOTH `y(i)` and `x(i)` were empty, which happens right after `x(i) -> (y0, x(j))`!
            #       Check! Suppose BEFORE `x(i) -> (y0, x(j))`: `y0=0, xhub=1`, `x(j)=0`, `x(i)=1, y(i)=0`!
            #       Then `x(i) -> (y0, x(j))`, `xhub -> (y(i), x(i))` leaves `y0=1, xhub=0, x(j)=1, x(i)=1, y(i)=1`!
            #       AND BEFORE THAT: how did we get `y0=0, xhub=1, x(j)=0`? From `y0 -> (xhub, y(j))`!
            #       THAT MEANS `(i, j)` IS A 2-LEG PAIR (`x(j)` was ALREADY empty? No, `x(j)` was ALREADY in S? No, `y(j)` is filled by `y0`, so `x(j)` must ALREADY BE FULL? Wait: if `x(j)` is FULL, `x(i) -> (y0, x(j))` is ILLEGAL!!)!
            #       BINGO! That proves `2` holes in `rest=[2,3]` can't finish with `y0=1` unless `x(3)` stays empty -> wait: earlier in `k=9`, `Hub-Star(9)` DOES finish, let's see with 1 more hole (`S.remove(x(2))` AND `S.remove(x(3))`? No, if `S.remove(x(3))`, wait: `rest=[2,3]` has `full_ping` and `x(2), x(3)` -> if we drop BOTH `x(2), x(3)` from S, we only have `full_ping` in S -> impossible to go `1 -> 4` with 2 HI moves!).
            #       INSTEAD: just don't use `y0` for `y(2)` at step 4! Use `y(full)` at step 2, `y(3)` at step 5:
            #       Start: `empty=0, full=1, x(2)=0, x(3)=1`? No, start with `empty=0, full=1, x(2)=1, x(3)=1` (ONLY 1 hole = `empty`? No, 3 pegs -> 4 pegs needs 1 HI move!):
            #       Let's check! `1` HI move:
            #       1) `x(2) -> (y(2), xhub)`         [xhub=1, x(2)=0, y(2)=1]
            #       2) `x(3) -> (y0, x(empty))`        [y0=1, empty=1, x(3)=0]
            #       3) `y0 -> (xhub, ...)`             No, `xhub=1`!
            #       That's why `empty=0, full=1, x(2)=1, x(3)=1` got stuck when `xhub=0, y0=0`:
            #       You need `y0 -> (xhub, y)` when `xhub=0`, and to make `y0=1, xhub=0` you MUST spend 1 peg (`x -> (y0, x')`)!
            #       Wait: in `k=9`:
            #       Start `k=9` (`0..8`):
            #       Base (`8, 7, 6`): drops `x(8), x(7)`, leaves `x_prev = x(6)`!
            #       Loop 1 (`5, 4`): `x(0) -> (y0, x(6))`, `y0 -> (xhub, y(5))`, `xhub -> (y(4), x(4))` (drops `x(4)`).
            #       If we ALSO drop `x(2)` AND `x(0)` is ALREADY empty: we want to finish `0, 1, 2, 3` (`|I|=10`, so even dropping 4 holes total gives `6/10 >= 5/10`!).
            #       Let's check: with 2 holes in `{0, 1, 2, 3}` (plus 2+1 = 3 holes so far -> total 5 holes? Wait: `10 - 5 = 5 = 10/2`! Better: if we only used 4 holes total -> `6/10`!).
            #       Wait: HOW do we finish `0, 1, 2, 3` from `empty=0, full=1, x(2)=1, x(3)=1` (with `y(0)=0, y(1)=0, y(2)=0, y(3)=0, y0=0, xhub=0`) using ONLY **1 more hole** (`x(2)` dropped, so `empty=0, x(2)=0, full=1, x(3)=1`)?!
            #       We just proved above that from `empty=0, x(2)=0, full=1, x(3)=1, y0=0, xhub=0`, you CAN'T reach `y0=1`?
            #       WAIT: `x(empty)` is `0`, `x(2)` is `0` -> that's **2 holes** (`x(0)` and `x(2)`), `x(1)` and `x(3)` are full (`2` pegs)!
            #       And we ALREADY counted: initial pegs on `{0,1,2,3}` = `2`, final pegs = `4` (plus `y0 = 1`), so `2 -> 4` needs `2` HI moves!
            #       And we CAN do 2 HI moves if `y0` is refilled by `x(1) -> (y0, x(0))` at the end? No, `x(1)` needs `xhub -> (y(1), x(1))`, which needs `y(1)=0`!
            #       Wait: why couldn't `1, 2, 3, 4` work? Look!
            #       1) `x(3) -> (y0, x(2))` [y0=1, x(2)=1, x(3)=0]
            #       2) `y0 -> (xhub, y(3))` [y0=0, xhub=1, y(3)=1] (HI #1)
            #       3) `xhub -> (y(2), x(2))`? No, `x(2)=1`!
            #       If `x(3)` was dropped (`x(3)=0`) AND `x(2)=1`? Still same by symmetry (`2 <-> 3`)!
            #       So why did `k=8` work (`3` holes total: `7, 6, 4`, leaving `6/9`), while `k=9` with `rest=[2, 3]` couldn't finish with 1 hole in `{2,3}`?
            #       BECAUSE FOR `k=9`, YOU DON'T END AT `y0=0, xhub=0` WITH `{0, 1, 2, 3}` — YOU JUST DO `k=9`'S ACTUAL OPTIMAL SEQUENCE (OR `k -> k-3`)!
            #       Let's check `k=9` in `bfs_best` in 0.5s or check `k=9` by hand:
            #       If `len(rem_legs) >= 5`, wait: in `k=9`, `rem_legs = [0,1,2,3,4,5]` (`len=6`):
            #       What if we peel **3 legs** when `len >= 6`?! No, in `k=8`, we did `len=5 -> pop 2 -> rest=[2]`.
            #       In `k=9`, `len=6`: pop `(5, 4)` -> `len=4` (`[1, 2, 3]`), pop `(3, 2)` -> `len=2` (`[]`!), wait: if we drop **1 hole per 2 legs** starting from `Hub-Star(4)` or `Hub-Star(5)`?!
            #       TEST THAT!!
            #       In `Hub-Star(k)`: suppose we already solved `Hub-Star(k-2)` (ending at `y0=1, xhub=0`, ALL of `0..k-3` full)!
            #       Can you peel `(k-2, k-1)` **AT THE END** when `y0=1, xhub=0`?!
            #       NO, because at the end `y0=1`, and `y0 -> (xhub, y(k-1))` leaves `y0=0`!
            #       WAIT A SECOND!
            #       What if you finish `Hub-Star(k-2)` **EXCEPT** the very last move `xhub -> (y0, x(0))` (so `y0=0, xhub=1, x(0)=0`)?!
            #       HOLD EVERYTHING!!
            #       CHECK THAT!!
            #       At the moment BEFORE `xhub -> (y0, x(0))` in `Hub-Star(k-2)`:
            #       `y0 = 0`, `xhub = 1`, `x(0) = 0` (with `y(0) = 1` FULL!!)!
            #       NOW WE HAVE TWO EXTRA LEGS `(a, b)` WITH `x(a) = 0, x(b) = 1` (1 hole out of 2 pegs!):
            #       1) `xhub -> (y(a), x(a))`  [fills `y(a), x(a)`, **EMPTIES `xhub`**!]
            #       2) `x(b) -> (y0, xhub)`     [fills `y0, xhub`, empties `x(b)`!]
            #       3) `y0 -> (xhub, ...)`?     No, `xhub=1`!
            #       Swap: `x(b)` stays in `S`?
            #       From `y0=0, xhub=1, x(0)=0, x(a)=0, x(b)=1`:
            #       1) `xhub -> (y(a), x(a))`   [xhub=0, y(a)=1, x(a)=1]
            #       2) `x(b) -> (y(b), xhub)`   [x(b)=0, y(b)=1, xhub=1] -> **BACK TO `y0=0, xhub=1, x(0)=0`** (`b` replaced `0`? No, `x(0)` is STILL 0 and `x(b)` is ALSO 0 — wait, `x(b)` is empty, not full!)!
            #       WAIT: `x(b)` was empty, so we lost 1 peg (`x(a)` AND `x(b)`? No, `x(b)` started FULL and ended EMPTY -> still missing `x(b)`!).
            #       Actually, `x(b)` stays in `S`, AND `xhub=1, y0=0, x(0)=0`:
            #       1) `xhub -> (y(a), x(a))` [xhub=0, y(a)=1, x(a)=1]
            #       2) `x(b) -> (y0, x(0))`?  NO, if `x(b) -> (y0, x(0))`, then `y0=1, x(0)=1, x(b)=0, xhub=0`!
            #       3) `y0 -> (xhub, y(b))`   [y0=0, xhub=1, y(b)=1]
            #       4) `xhub -> (y0, x(b))`   [y0=1, x(b)=1, xhub=0]!!
            #       WAIT A SECOND!!
            #       CHECK THOSE 4 MOVES AGAIN!!
            #       Before step 1: `y0=0, xhub=1, x(0)=0` (with `y(0)=1`!), `x(a)=0, y(a)=0, x(b)=1, y(b)=0`!
            #       1) `xhub -> (y(a), x(a))` [xhub=0, y(a)=1, x(a)=1]
            #       2) `x(b) -> (y0, x(0))`   [y0=1, x(0)=1, x(b)=0]
            #       3) `y0 -> (xhub, y(b))`   [y0=0, xhub=1, y(b)=1]
            #       4) `xhub -> (y0, x(b))`   [y0=1, x(b)=1, xhub=0]!!
            #       WAIT A SECOND: AT THE END OF STEP 4, `y0=1, xhub=0` AND **BOTH `a` AND `b` AND `0` ARE 100% FULL**!!
            #       AND WHAT IF WE HAVE **ANOTHER** PAIR `(a', b')`?!
            #       Just insert steps 1, 2, 3 (`xhub -> (y(a'), x(a'))`, `x(b') -> (y0, x(b))`, `y0 -> (xhub, y(b'))`) **BEFORE** step 4 (`xhub -> (y0, x(b'))`)!!
            #       WAIT A SECOND!!
            #       STOP!! FREEZE!! CHECK THAT INDUCTION!!
            #       Start from `Hub-Star(4)` or `Hub-Star(5)` RIGHT BEFORE its last move (`xhub -> (y0, x_last)`), where:
            #       - `y0 = 0`, `xhub = 1`, `x_last = 0` (and ALL vertices of `Hub-Star(4 or 5)` except `y0, x_last, xhub` are FULL!).
            #       For EACH pair of extra legs `(a, b)` with `x(a) = 0, x(b) = 1` (costing ONLY **1** hole out of **2** pegs!):
            #       1) `xhub -> (y(a), x(a))`     [xhub=0, y(a)=1, x(a)=1]
            #       2) `x(b) -> (y0, x_last)`     [y0=1, x_last=1, x(b)=0]
            #       3) `y0 -> (xhub, y(b))`       [y0=0, xhub=1, y(b)=1]
            #       4) Set `x_last := x(b)`!!
            #       INVARIANT `y0=0, xhub=1, x_last=0` IS **100% PRESERVED**, AND BOTH LEGS `a` AND `b` ARE **100% FULL**!!
            #       At the very end: `xhub -> (y0, x_last)`!!
            pass

# Let's test this exact Hub-Star(k) algorithm for ALL k = 2..20 AND both h=xhub and h=x(0)!!
def solve_hub_star_xhub_clean(k):
    y0 = 0
    y = lambda i: 1 + i
    xhub = k + 1
    x = lambda i: k + 2 + i
    I_set = set(range(xhub, 2 * k + 2))
    S = set(I_set)
    if k == 2:
        S.remove(x(0))
        return S, [(xhub, y(0), x(0)), (x(1), y0, xhub), (xhub, y(1), x(1))]
    if k == 3:
        S.remove(x(0))
        return S, [(xhub, y(0), x(0)), (x(1), y(1), xhub), (x(2), y0, x(1)), (xhub, y(2), x(2))]
    # For k >= 4:
    # Base on legs 0..b-1 where b = 4 if k % 2 == 0 else 5:
    if k % 2 == 0:
        b = 4
        S.remove(xhub); S.remove(x(0))
        moves = [
            (x(3), y(3), xhub),
            (xhub, y0, x(3)),
            (y0, xhub, y(2)),
            (xhub, y(0), x(0)),
            (x(1), y(1), xhub),
        ]
        x_last = x(1)
    else:
        b = 5
        S.remove(xhub); S.remove(x(0))
        moves = [
            (x(4), y(4), xhub),
            (x(3), y0, x(4)),
            (xhub, y(3), x(3)),
            (y0, xhub, y(2)),
            (xhub, y(0), x(0)),
            (x(1), y(1), xhub),
        ]
        x_last = x(1)
    # Now y0=0, xhub=1, x_last=0, and all legs 0..b-1 are FULL!
    for i in range(b, k, 2):
        a, bb = i, i + 1
        S.remove(x(a))
        moves.extend([
            (xhub, y(a), x(a)),
            (x(bb), y0, x_last),
            (y0, xhub, y(bb)),
        ])
        x_last = x(bb)
    moves.append((xhub, y0, x_last))
    return S, moves

for k in range(2, 21):
    n = 2 * k + 2
    y0 = 0
    y = lambda i: 1 + i
    xhub = k + 1
    x = lambda i: k + 2 + i
    edges = [(y0, v) for v in range(xhub, n)] + [(y(i), xhub) for i in range(k)] + [(y(i), x(i)) for i in range(k)]
    I_set = set(range(xhub, n))
    S1, m1 = solve_hub_star_xhub_clean(k)
    verify_moves(n, edges, I_set, xhub, S1, m1)
    assert len(S1) >= (k + 2) // 2, f"k={k}: {len(S1)}"
    # Also test h = x(0): run k-1 solution on legs 1..k-1, keep x(0) in S, finish with x(0) -> (y(0), xhub)!
    if k == 2:
        S2 = {x(0), x(1)}
        m2 = [(x(1), y0, xhub), (xhub, y(1), x(1)), (x(0), y(0), xhub)]
    else:
        S_sub, m_sub = solve_hub_star_xhub_clean(k - 1)
        # Shift legs 0..k-2 in Hub-Star(k-1) to legs 1..k-1 in Hub-Star(k):
        # In Hub-Star(k-1): y0=0, y(i)=1+i, xhub=k, x(i)=k+1+i
        # In Hub-Star(k):   y0=0, y(i+1)=2+i, xhub=k+1, x(i+1)=k+3+i
        remap = {0: 0, k: k + 1}
        for i in range(k - 1):
            remap[1 + i] = 2 + i
            remap[k + 1 + i] = k + 3 + i
        S2 = {remap[v] for v in S_sub} | {x(0)}
        m2 = [(remap[z], remap[yy], remap[xx]) for (z, yy, xx) in m_sub]
        m2.append((x(0), y(0), xhub))
    verify_moves(n, edges, I_set, x(0), S2, m2)
    assert len(S2) >= (k + 2) // 2

print("Hub-Star(k) verified for ALL k=2..20 and ALL h in I: |S| >= ceil((k+1)/2) = ceil(|I|/2)!")
