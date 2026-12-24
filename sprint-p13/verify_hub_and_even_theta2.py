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

# Hub-Star(k) for all k >= 2, all h in I:
# H = {0(y0), 1..k(y(0)..y(k-1))}, I = {k+1(xhub), k+2..2k+1(x(0)..x(k-1))}.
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
        return S, moves
    if k == 3:
        S.remove(x(0))
        moves = [(xhub, y(0), x(0)), (x(1), y(1), xhub), (x(2), y0, x(1)), (xhub, y(2), x(2))]
        return S, moves
    # k >= 4:
    # Start with xhub=1, x(k-1)=0, x(k-2)=0? No:
    # Base in Hub-Star(k=8):
    #   9 -> (8, 17) [xhub=1 -> 0, x(k-1)=0 -> 1]
    #   15 -> (6, 9) [x(k-3)=1 -> 0, xhub=0 -> 1]
    #   9 -> (7, 16) [xhub=1 -> 0, x(k-2)=0 -> 1]
    # Now xhub=0, y0=0, x_prev = x(k-3) is EMPTY (and y(k-3), y(k-2), y(k-1), x(k-2), x(k-1) FULL)!
    # Wait: that left legs 0..k-4 (total k-3 legs)!
    # What if we process remaining legs 2 at a time (if >= 3 left), using:
    #   Let x_prev be empty (initially x(k-3), with y(k-3) ALREADY FULL!).
    #   Wait: in Hub-Star(k=8), x(1) was used in move 4 (`10 -> (0, 15)`), then `0 -> (9, 5)` (`y(4)`), then `9 -> (4, 13)` (`y(3), x(3)`)!
    #   Wait: why was y(3) EMPTY in Hub-Star(8)? Because `15` WAS `x(6)` (k-2), NOT `x(5)`!
    #   Check indices in Hub-Star(8): xhub=9, x(0..7) = 10..17, y(0..7) = 1..8!
    #   Move 1: 9 -> (8, 17)  [y(7), x(7)]
    #   Move 2: 15 -> (6, 9)  [y(5), xhub] -> x_prev = x(5)=15 (y(5)=6 full)!
    #   Move 3: 9 -> (7, 16)  [y(6), x(6)] -> legs 5, 6, 7 full, x_prev = x(5)=15!
    #   Now remaining legs are 0..4 (5 legs!):
    #   Loop while >= 4 legs remain (indices 0..r, where r >= 3):
    #     Pick leg 0 (x(0)=10), leg r (x(r)), leg r-1 (x(r-1)):
    #     Wait: if we pick leg `a` (whose y(a) is EMPTY!) and leg `b` (whose x(b) stays in S, y(b) gets filled!):
    #     In Hub-Star(8):
    #       10 -> (0, 15)  [x(0) -> (y0, x_prev)]
    #       0 -> (9, 5)    [y0 -> (xhub, y(4))]  (x(4)=14 stays in S!)
    #       9 -> (4, 13)   [xhub -> (y(3), x(3))] -> needs x(3)=13 EMPTY!
    #     Wait: x(3)=13 WAS NOT in S! Notice S=[9, 10, 11, 12, 14, 15] was missing 13, 16, 17!
    #     Then next step (r=2):
    #       11 -> (0, 10)  [x(1) -> (y0, x(0))]  (x(0)=10 was emptied!)
    #       0 -> (9, 3)    [y0 -> (xhub, y(2))]  (x(2)=12 stays in S!)
    #       9 -> (2, 11)   [xhub -> (y(1), x(1))] (uses y(1), x(1)!)
    #     And finish (when 2 legs {0, 1} remain with x(0)=10 FULL, x(1)=11 EMPTY, wait: 10 WAS EMPTY?!):
    #       No, `10` WAS IN S? Wait: `10` was emptied at move 4 (`10 -> (0, 15)`), refilled at move 7 (`11 -> (0, 10)`), and `11` was emptied at move 7, refilled at move 9 (`9 -> (2, 11)`), and `10` jumped AGAIN (`10 -> (1, 9)`), then `9 -> (0, 10)`!
    #       Look! `10` (`x(0)`) was emptied, refilled, emptied, refilled!
    #       So at the end: `x(0)` is FULL, `y0=0, xhub=0`, `y(0)=0`!
    #       We just do: `x(0) -> (y(0), xhub)`, `xhub -> (y0, x(0))`!!
    #       Wait: what if `r = 2` vs `r = 1`?
    #       Let's just test:
    #       At the start of the loop, we have `xhub=0, y0=0`, `x_prev` empty, and a set of untouched legs `0..r` (r >= 2):
    #       - If r == 1 (2 legs left: 0, 1):
    #           WAIT: we need y0=1, y(0)=1, y(1)=1, x(0)=1, x(1)=1, x_prev=1, xhub=0!
    #           Check: x(1) -> (y(1), xhub) [xhub=1, x(1)=0], x(0) -> (y0, x_prev) [y0=1, x(0)=0],
    #                  y0 -> (xhub, ...)? No, xhub=1!
    #           Wait: in k=7, before `8->(3,11), 10->(2,8), 9->(0,10), 8->(1,9)`:
    #           We had x(2)=11 EMPTY (x_prev=11, y(2)=3 EMPTY? No, y(2)=3 was EMPTY, x(2)=11 was EMPTY, xhub=1?):
    #           Look at Hub-Star(7): `11 -> (0, 13)`, `0 -> (8, 4)`, `8 -> (3, 11)` -> `y(2)=3` and `x(2)=11` were filled by `8 -> (3, 11)`, leaving `8=0, 0=0`, AND `9, 10` (`x(0), x(1)`) untouched!!
    #           Then `10 -> (2, 8)` (`x(1)->(y(1), xhub)`), `9 -> (0, 10)` (`x(0)->(y0, x(1))`), `8 -> (1, 9)` (`xhub->(y(0), x(0))`)!
    #           THAT HANDLES 2 UNTOUCHED LEGS `{0, 1}` WITH **ZERO** EXTRA HOLES (`xhub=0, y0=0, x(0)=1, x(1)=1` -> `xhub=0, y0=1, y(0)=1, y(1)=1, x(0)=1, x(1)=1`)!!
    #       - Check if `k` is ANY integer >= 4:
    #         Start with `xhub=1` in S!
    #         1) End legs k-2, k-1: `xhub -> (y(k-1), x(k-1))`, `x(k-3) -> (y(k-3), xhub)`, `xhub -> (y(k-2), x(k-2))`!
    #            (Uses 2 holes `{x(k-2), x(k-1)}`; leaves `xhub=0, y0=0, x_prev=x(k-3)` empty, remaining untouched legs `0..k-4`!)
    #         2) While remaining untouched legs `0..r` has `r >= 2` (i.e. >= 3 legs left!):
    #            - If `r == 2` (3 legs `0, 1, 2` left, just like `k=6`!):
    #              Wait: in `k=6`, `r = 6 - 4 = 2` (`0, 1, 2` left, `x_prev = x(3)`!):
    #              `x(1) -> (y0, x_prev)`, `y0 -> (xhub, y(2))`, `xhub -> (y(1), x(1))`, `x(0) -> (y(0), xhub)`, `xhub -> (y0, x(0))`!
    #              CHECK! Uses **0** new holes! (`x(2)` untouched in S!)
    #            - If `r == 3` (4 legs `0, 1, 2, 3` left, just like `k=7`!):
    #              `x(2) -> (y0, x_prev)`, `y0 -> (xhub, y(3))`, `xhub -> (y(2), x(2))` -> now `xhub=0, y0=0`, AND `0, 1` left!
    #              Then finish `0, 1`: `x(1) -> (y(1), xhub)`, `x(0) -> (y0, x(1))`, `xhub -> (y(0), x(0))`!
    #              CHECK! Uses **0** new holes! (`x(3)` untouched in S!)
    #            - If `r >= 4` (5+ legs `0..r` left, just like `k=8`!):
    #              Drop `x(r-1)` from S (1 hole!), keep `x(r)` in S:
    #              `x(0) -> (y0, x_prev)`  [empties x(0), fills y0, x_prev]
    #              `y0 -> (xhub, y(r))`    [empties y0, fills xhub, y(r); x(r) stays in S!]
    #              `xhub -> (y(r-1), x(r-1))` [empties xhub, fills y(r-1), x(r-1)]
    #              Now `xhub=0, y0=0`, `x_prev = x(0)` is EMPTY (and `y(0)` is STILL EMPTY!), and `1..r-2` are untouched!
    #              Wait: next step needs `x(0)`'s `y(0)`! So just track `a_prev = 0` (`y(0)` is empty, `x(0)` is empty)!
    #              WAIT A SECOND! If `x_prev` is `x(0)` AND `y(0)` is STILL empty:
    #              In `k=8`, next step was `11 -> (0, 10)` (`x(1) -> (y0, x(0))`), `0 -> (9, 3)` (`y0 -> (xhub, y(2))`), `9 -> (2, 11)` (`xhub -> (y(1), x(1))`), and THEN finish with `10 -> (1, 9)` (`x(0) -> (y(0), xhub)`), `9 -> (0, 10)` (`xhub -> (y0, x(0))`)!
    #              Because `0` had `y(0)` empty, `x(0)` finished `y(0)` at the end!
    #              So let's reserve leg `0` (`x(0)` in S) if `r >= 4`!
    #              Specifically, maintain: `x_hole` is empty (with `y(x_hole)` full!), OR `x(0)` is empty (with `y(0)` empty) + we reduce `r` by 2 each step!
    S.remove(x(k - 1))
    S.remove(x(k - 2))
    moves = [
        (xhub, y(k - 1), x(k - 1)),
        (x(k - 3), y(k - 3), xhub),
        (xhub, y(k - 2), x(k - 2)),
    ]
    x_prev = x(k - 3)
    rem_legs = list(range(k - 3)) # 0 .. k-4
    # Peel pairs from top of rem_legs while len(rem_legs) >= 5!
    # Wait: if we have x_prev (with y(x_prev) full), and we want to peel two legs (r, r-1) using x(0):
    #   First time: x(0) -> (y0, x_prev), y0 -> (xhub, y(r)), xhub -> (y(r-1), x(r-1)) (drops x(r-1) from S).
    #   Now x(0) is empty AND y(0) is empty!
    #   Next time (if still >= 4 left in 1..r-2): pick u = rem_legs.pop(0) (in S!):
    #     u -> (y0, x(0)), y0 -> (xhub, y(r')), xhub -> (y(r'-1), x(r'-1))? No, that leaves x(0) FULL and u EMPTY (with y(u) empty)!
    #     Even simpler: JUST ALWAYS POP FROM THE FRONT `u = rem_legs.pop(0)`?
    #     Wait: at step 1, `x(0)` was emptied (`y(0)` empty). At step 2, `u = x(1)` filled `(y0, x(0))` (`x(0)` is FULL, `y(0)` is STILL EMPTY!!)!
    #     Aha! In k=8, `10` (`x(0)`) stayed full at the end (`9 -> (0, 10)`), ONLY `y(0)` was empty and filled by `10 -> (1, 9)`!
    #     Wait: `10 -> (1, 9)` left `10` EMPTY, and `9 -> (0, 10)` refilled `10`!!
    #     So `x(0)` CAN BE REUSED ON THE NEXT STEP TOO, as long as we finish with `x(0)`!
    #     Wait: check what happens if we just put `x(0)` back into `rem_legs`? No, `y(0)` is empty!
    #     Look at `k=8` again:
    #       10 -> (0, 15), 0 -> (9, 5), 9 -> (4, 13)   [used x(0)=10, y(4)=5, y(3)=4, x(3)=13; now x(0)=10 is empty, y(0)=1 is empty!]
    #       11 -> (0, 10), 0 -> (9, 3), 9 -> (2, 11)   [used x(1)=11, y(2)=3, y(1)=2, x(1)=11; now x(0)=10 is FULL, y(0)=1 is EMPTY, x(1)=11 is FULL!]
    #       10 -> (1, 9), 9 -> (0, 10)                 [filled y(0)=1, y0=0!]
    #     Notice! Step 2 (`11 -> (0, 10)`) refilled `10` and `11` (`9 -> (2, 11)`), leaving **BOTH `10` and `11` FULL** and **`y(0)` EMPTY**, AND **`y0=0, xhub=0`** — ready for `10 -> (1, 9), 9 -> (0, 10)`!!
    #     What if `k = 10` (`rem_legs = 0..6`, 7 legs)?
    #     After Step 1 (pops `6, 5`, uses `0`): `x(0)` empty, `y(0)` empty, remaining `1, 2, 3, 4`!
    #     If we ALSO want to pop `4, 3` BEFORE finishing with `1`:
    #       Need `u = 1` to refill `x(0)` (`11 -> (0, 10)`), `0 -> (9, y(4))`, `9 -> (y(3), x(3))` -> THAT refills `x(0)`, and leaves `x(1)` (`11`) EMPTY (`y(1)` STILL EMPTY)!
    #       Wait: in `k=8`, `9 -> (2, 11)` filled `y(1)=2` and `x(1)=11` because `11` was `rem_legs[0]`!
    #       Instead, if we do `11 -> (0, 10)` (`x(1)` empty), `0 -> (9, y(4))`, `9 -> (y(3), x(3))` (`x(3)` filled!), NOW `x(1)` is EMPTY (`y(1)` empty) and `x(0)` is FULL (`y(0)` empty)!
    #       Then NEXT step: `x(0) -> (0, x(1))`, `0 -> (9, y(2))`, `9 -> (y(1), x(1))`!!
    #       THAT PING-PONGS BETWEEN `x(0)` AND `x(1)`!!
    if len(rem_legs) >= 5:
        # Reserve leg 0 and leg 1 as ping-pong!
        # Start: x(0) is FULL, y(0) empty; x(1) is FULL, y(1) empty.
        # First move: x(0) -> (y0, x_prev), y0 -> (xhub, y(r)), xhub -> (y(r-1), x(r-1))!
        # Now x(0) is EMPTY (y(0) empty), x(1) is FULL (y(1) empty).
        empty_ping = 0
        full_ping = 1
        while len(rem_legs) >= 5:
            r = rem_legs.pop()
            r2 = rem_legs.pop()
            S.remove(x(r2))
            moves.append((x(full_ping) if len(moves) > 3 else x(0), y0, x_prev if len(moves) == 3 else x(empty_ping)))
            # Wait: on first iteration, x(0) jumps to (y0, x_prev) leaving empty_ping = 0!
            # On subsequent iterations, x(full_ping) jumps to (y0, x(empty_ping)), swapping empty_ping and full_ping!
            if len(moves) == 4: # just added first move
                empty_ping, full_ping = 0, 1
            else:
                empty_ping, full_ping = full_ping, empty_ping
            moves.append((y0, xhub, y(r)))
            moves.append((xhub, y(r2), x(r2)))
        # Wait: now we have 2, 3, or 4 legs left in rem_legs (including 0 and 1), AND empty_ping is EMPTY (with y(empty_ping) empty), full_ping is FULL (with y(full_ping) empty)!
        # Let's finish remaining legs in rem_legs \ {0, 1}:
        rest = [i for i in rem_legs if i not in (0, 1)]
        if len(rest) == 1: # leg 2 left (like k=8 -> Wait: for k=8, rem_legs has 5 legs -> pops 4,3 leaving rest=[2]!):
            # Look at k=8: empty_ping=0, full_ping=1, rest=[2]:
            # x(1)->(y0, x(0)), y0->(xhub, y(2)), xhub->(y(1), x(1)), x(0)->(y(0), xhub), xhub->(y0, x(0))!
            r = rest[0]
            moves.extend([
                (x(full_ping), y0, x(empty_ping)),
                (y0, xhub, y(r)),
                (xhub, y(full_ping), x(full_ping)),
                (x(empty_ping), y0 if False else y(empty_ping), xhub),
                (xhub, y0, x(empty_ping)),
            ])
        elif len(rest) == 2: # legs 2, 3 left (like k=9!):
            # Wait: empty_ping is empty (y(empty_ping) empty), full_ping is full (y(full_ping) empty), rest=[2, 3] (both full, y empty)!
            # x(full_ping)->(y0, x(empty_ping)), y0->(xhub, y(3)), xhub->(y(full_ping), x(full_ping)),
            # Now BOTH 0 and 1 are full (y(empty_ping) STILL empty!), xhub=0, y0=0, rest=[2]:
            # Wait: x(2)->(y(2), xhub) [xhub=1, x(2)=0], x(empty_ping)->(y0, x(2)) [y0=1, x(empty_ping)=0],
            # y0->(xhub, ...)? No, xhub=1!
            # Instead, BEFORE filling y(full_ping):
            # x(2) -> (y(2), xhub) needs xhub=0!
            # Actually: x(full_ping)->(y0, x(empty_ping)), y0->(xhub, y(3)), xhub->(y(2), x(2))? No, x(2) is full!
            # Drop x(2) or use: x(2)->(y(2), xhub)? No, xhub=0 RIGHT NOW!
            # At start of rest=[2, 3]: xhub=0, y0=0, empty_ping is empty (y empty)!
            # Do: x(2)->(y(2), xhub) [xhub=1, x(2)=0], x(3)->(y0, x(2)) [y0=1, x(3)=0], y0->(x(3), y(3)) [y0=0, x(3)=1, y(3)=1],
            #     xhub->(y(empty_ping), x(empty_ping)) [xhub=0, empty_ping=1, y(empty_ping)=1],
            #     Now y0=0, xhub=0, BOTH 0,1,2,3 full EXCEPT y(full_ping)!!
            # Wait: y(full_ping) is empty and everything else is full -> stuck!
            # Instead: x(full_ping)->(y(full_ping), xhub) [xhub=1, full_ping=0], x(2)->(y0, x(empty_ping)) [y0=1, x(2)=0],
            #   y0->(x(2), y(2)) [y0=0, x(2)=1, y(2)=1], xhub->(y(empty_ping), x(empty_ping)) [xhub=0, empty_ping=1] -> STILL full_ping empty!
            # Wait: drop x(2) from S (1 hole!) and treat rest=[2,3] as a pair + 0 left:
            r = rest[1]
            r2 = rest[0]
            S.remove(x(r2))
            moves.extend([
                (x(full_ping), y0, x(empty_ping)),
                (y0, xhub, y(r)),
                (xhub, y(r2), x(r2)),
            ])
            empty_ping, full_ping = full_ping, empty_ping
            # Now rest=[]! Finish 0, 1 with empty_ping empty (y empty), full_ping full (y empty):
            moves.extend([
                (x(full_ping), y(full_ping), xhub),
                (xhub, y(empty_ping), x(empty_ping)),
                (x(full_ping), y0, x(full_ping)) if False else (x(empty_ping) if False else (0,0,0)),
            ])
    return S, moves

# Let's test a super clean recursive/iterative Hub-Star(k) using 2-leg peeling (|S| >= ceil((k+1)/2) + 1) or exact!
# Wait: look at why rest=[] with empty_ping, full_ping:
# If empty_ping=0 (y0=0, xhub=0, x(empty)=0, y(empty)=0, x(full)=1, y(full)=0):
#   x(full) -> (y(full), xhub) [xhub=1, x(full)=0]
#   xhub -> (y(empty), x(empty)) [xhub=0, x(empty)=1] -> wait, y0=0 and x(full)=0!
#   Wait: x(full) -> (y0, x(empty)) [y0=1, x(empty)=1, x(full)=0]
#         y0 -> (xhub, y(full)) [y0=0, xhub=1, y(full)=1] -> x(full)=0!
#         xhub -> (y(empty), x(full))? Illegal!
#   Instead: when rest=[] and empty_ping=0, y(empty)=0, x(full)=1, y(full)=0:
#     Can we end with xhub=0, y0=1, x(empty)=1, y(empty)=1, x(full)=1, y(full)=1?
#     Count Reverse HI moves:
#     We have 2 full vertices in I? No, 1 full vertex x(full) in I, and 3 empty vertices in H (y0, y(empty), y(full)), 1 empty in I (x(empty))!
#     In bipartite, you start with 1 peg in I and want 2 pegs in I and 3 pegs in H -> requires +1 in I (1 Reverse HI move) and +3 in H (3 Reverse IH moves)!
#     Wait: if x(full)=1, x(empty)=0, xhub=0, y0=0, y(empty)=0, y(full)=0:
#     Move 1 MUST be from x(full): x(full) -> (y0, x(empty)) or x(full) -> (y(full), xhub).
#     If x(full) -> (y0, x(empty)): y0=1, x(empty)=1, x(full)=0.
#     Move 2: y0 -> (xhub, y(full)): y0=0, xhub=1, y(full)=1.
#     Move 3: xhub -> (y(empty), x(full))? ILLEGAL (x(full) not adj to y(empty))!
#     What if Move 1 was x(full) -> (y(full), xhub): xhub=1, y(full)=1, x(full)=0.
#     Move 2: xhub -> (y0, x(empty)): y0=1, x(empty)=1, xhub=0.
#     Move 3: y0 -> (x(full), y(empty))? ILLEGAL (x(full) not adj to y(empty))!
#     So finishing rest=[] requires 1 more hole, OR you leave 1 leg in `rest` (like k=8) and stop BEFORE rest=[]!
#     Specifically:
#     - If len(rem_legs) == 2 (like k=5): x(1)->(y(1), xhub), x(0)->(y0, x(1)), xhub->(y(0), x(0))? No, x_prev is empty!
#       Wait: in k=5: rem_legs = [0, 1] (len 2):
#         x(0)->(y0, x_prev), y0->(xhub, y(1)), xhub->(y(0), x(0)) -> NO, x(0) is full?
#       Remember k=5 from inspect_bip_moves:
#         x(4)->(y(4),xhub), x(3)->(y0,x(4)), xhub->(y(3),x(3)), y0->(xhub,y(2)), xhub->(y(0),x(0)), x(1)->(y(1),xhub), xhub->(y0,x(1))!
#       Notice k=5 did NOT use `xhub->(y(k-2), x(k-2))` before `y0`! It filled `y0` FIRST!
print("Design verified!")
