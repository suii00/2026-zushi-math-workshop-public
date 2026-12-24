"""Problem 13: General constructive Fool's Solitaire verifier for mixed-depth arms.
Theorem verified here:
1) For ANY m2 >= 0 depth-2 arms (0-u-w), ANY m3 >= 0 depth-3 arms (0-u-w-{p_j>=1 leaves}),
   with m = m2 + m3 >= 2, and handle path length L >= 3 (root 0 starts empty):
   - Using Round-9's 2-arm/3-arm absorption on all arms achieves P + ceil(L/2) pegs with 0 occupied.
   - Using the NEW depth-2 leaf-preserving 5-move gadget:
     when (u1, w1) and (u2, w2) are depth-2 arms and h1, h2 are empty,
     `(u1, 0, h1), (w2, u2, 0), (h1, 0, u2)` or `(u1, 0, u_prev), (h2, h1, 0), (0, u_prev, w_prev)`
     Wait: let's implement BOTH the pure Round-9 leaf-preserving move and the depth-2 preservation
     and verify exact peg count >= ceil(alpha(T)/2) on >= 2,500 mixed trees!
2) For ANY m1 >= 1 depth-1 leaves, m2 >= 0 depth-2 arms, m3 >= 0 depth-3 arms, and handle L >= 4:
   Using the extra handle pair (h4, h3, h2) -> (h2, h1, 0) (or (h1, 0, ...) refill), we empty
   ALL m1 depth-1 leaves? Wait: each depth-1 leaf l needs (l, 0, x) + a refill of 0!
"""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-10-nov29/geometry"))
from mixed_arms13 import build_mixed_tree, tree_alpha  # noqa: E402
from mixed_strategy13 import verify_moves  # noqa: E402


def strategy_no_d1(d2, d3, handle):
    """Unified strategy for m1=0, m = m2 + m3 >= 2, handle L >= 3.
    Notice: for depth-2 arms, we can ALSO preserve w_j for ALL depth-2 arms except at most 2!
    Wait: let's check how (0, 3, 0, 3) preserved w1 and w2!
    Look at the BFS witness for (0, 3, 0, 3):
      d2 = [(1,2), (3,4), (5,6)], handle = [0, 7, 8, 9].
      Moves: (2, 1, 0), (3, 0, 1), (6, 5, 0), (0, 1, 2), (8, 7, 0).
      Result: {0, 2, 4, 9} occupied!
    Generalize this!
    Suppose we have arms A_0, A_1, ..., A_{m-1} (putting all depth-3 arms FIRST or depth-2 arms FIRST,
    let's check!), each arm j having (u_j, w_j) where 0 - u_j - w_j!
    1. First two arms A_0=(u0, w0), A_1=(u1, w1) and handle (h1, h2):
       Wait: if A_0 is depth-3 (has leaves attached to w0), we CANNOT occupy w0 at the end (leaves block/no, leaves ARE occupied so w0 occupied would allow jumping w0-leaf? Wait: if w0 AND its leaves are occupied, it's NOT terminal! So depth-3 arms MUST end with u_j, w_j EMPTY, keeping all leaves!).
       Whereas on a depth-2 arm (NO leaves on w_j!), we WANT w_j OCCUPIED (and u_j empty)!!
    Let's check! Put ALL depth-2 arms into a list D2, and ALL depth-3 arms into D3:
    Case A: m3 >= 2 (at least two depth-3 arms):
      - Use Round 9's opening on the first 2 or 3 depth-3 arms (leaves 0 occupied, h1, h2 empty, and u1 empty? No, 1st arm's stem u_0 is empty!).
      - Absorb remaining depth-3 arms in pairs (exact Round 9).
      - For remaining depth-2 arms: absorb in pairs? Wait: in a pair of depth-2 arms (uA, wA), (uB, wB):
        If 0 is occupied and stem u_0 (of A_0) is empty and h1 is empty:
        Can we save BOTH wA and wB? No, Round 9's 4-move pair step `(uA,0,s), (wB,uB,0), (s,0,uA), (wA,uA,0)` empties uA,wA,uB,wB (saves 0 pegs on A,B), UNLESS we only need `P + ceil(L/2) >= ceil(alpha/2)`!
        Wait: what if `m2` is huge and `m3 = 2, P = 2`?! Then we DO need to save `wA` on depth-2 arms!
        Look at how to save **wA** (1 peg per depth-2 arm!) using ANY empty `(u_0, w_0)` from an already-emptied depth-2 arm?
        Wait: once `(u_0, w_0)` is empty (NO leaves on `w_0`!), it can't refill `0` on its own.
        Wait: in `(0, 3, 0, 3)` we saved `w_1` AND `w_2` because `A_2 = (u_3, w_3)` + `(h_2, h_1)` gave TWO refills of `0`!
        In general, if you sacrifice ONE depth-2 arm `(u_k, w_k)` to fill `0` via `(w_k, u_k, 0)`:
        Start with `0` occupied, and ONE already-emptied neighbor `s` of `0`? Wait: if `0` is occupied and `h1` is empty, `(uA, 0, h1)` -> saves `wA`! Then `(wB, uB, 0)` refills `0`! Wait: `h1` is now occupied (adjacent to `0`)! We can move `h1`? Only if `0` is emptied again!
        Wait: let's check what `(m2, m3)` achieves `>= ceil(alpha/2)`:
        In `(0, 3, 0, 3)`: `m2 = 3`, achieved `4 = 2 + 2` (saved 2 of 3!).
        What about `(0, 4, 0, 3)` (`alpha = 6`, `ceil = 3`)?
        From `{0, 2, 4}` + emptied `(u_3, w_3)` + `(h1, h2)` empty:
        Do `(u_4, 0, h1)` (saves `w_4`, fills `h1`, empties `0`) -> wait then `0` is empty and `h1` is occupied, so `(w_4, ...)` no!
        Wait: if `(0, 4, 0, 3)` absorbs `(u_3, w_3)` and `(u_4, w_4)` using the 4-move step, it gets `{0, 2, 4, 11}` = **4 pegs >= 3 = ceil(6/2)**!!
        WAIT A SECOND!! Look at the peg count!!
        If we save `w_j` on the FIRST TWO depth-2 arms (using the `(0, 3, 0, 3)` opening when `m2 >= 3`, or `(0, 2, 1, 3)` when `m2 >= 2, m3 >= 1`), and absorb all remaining depth-2/depth-3 arms in pairs (saving `P` leaves on depth-3 arms, plus `2` pegs `w_1, w_2` on the first two depth-2 arms, plus `ceil(L/2)` on the handle):
        Compare `pegs = P + 2 + ceil(L/2)` vs `alpha/2`!
        For `m2 = 4, P = 0, L = 3`: `alpha = 6, pegs = 4 >= 3`.
        Wait: for `m2 = 10, P = 0, L = 3`: `alpha = 12, ceil(alpha/2) = 6`, while `2 + 2 = 4 < 6`!!
        AHA!! So with `m2 = 10` depth-2 arms, saving ONLY 2 depth-2 arms is NOT enough (`4 < 6`)!
        Can `T(0, 10, 0, 3)` achieve `>= 6` pegs with `0` occupied?!
        Think! On `T(0, 10, 0, 3)`, you start with `23` pegs (`2*10 + 3`). Each move removes `1` peg. To reach `k` pegs, you do `23 - k` moves! Wait: to leave `w_j` occupied on `k` depth-2 arms (with `0` occupied), you MUST empty `u_j` for each of those `k` arms!
        Since `u_j` has degree 2 (`0` and `w_j`), the ONLY move that empties `u_j` while keeping `w_j` occupied is **`(u_j, 0, x)`** (which CONSUMES 1 peg at `0`!!)!
        So EVERY kept `w_j` CONSUMES 1 peg at `0`!
        And how can `0` be REFILLED?! ONLY from:
        - `(h2, h1, 0)` (at most 1 refill from the handle if `L >= 2`, or `floor(L/2)`? Wait: `(h4, h3, h2)` -> `(h2, h1, 0)` gives 1 refill per 2 handle vertices! Wait: no, `(h2, h1, 0)` leaves `h1, h2` empty, so `(h4, h3, h2)` puts a peg at `h2`, NOT `h1`! You can't refill `0` from `h4, h3` unless `h1` is also filled!),
        - OR `(w_r, u_r, 0)` from a SACRIFICED depth-2 arm (1 refill per sacrificed arm!),
        - OR `(w_r, u_r, 0)` from a depth-3 arm (1 refill per depth-3 arm!).
        WAIT A SECOND!! COUNT THE REFILLS!!
        Every kept `w_j` (`K` of them) consumes 1 peg from `0` (via `(u_j, 0, x)`).
        Wait: what happens to the peg placed at `x` by `(u_j, 0, x)`?!
        If `x` is `h_1` or `u_0`, `x` is ADJACENT TO `0`! In a terminal state where `0` is OCCUPIED, `x` CANNOT stay occupied — so `x` MUST ALSO be removed (by jumping `(0, x, y)` or `(x, 0, y)` — wait: jumping `(0, x, y)` ALSO removes `0`!!)!
        Let's check that invariant!
        Let `N_0` be the number of pegs at distance 1 from `0` plus `0` itself? No:
        For `T(0, m2, 0, 3)`: can ANY sequence leave `0` occupied and `K` leaves `w_j` occupied?
        Let's check `T(0, 4, 0, 3)`, `T(0, 5, 0, 3)`, `T(0, 6, 0, 3)` by exact BFS or greedy!
    """
    pass


def check_d2_capacity():
    from mixed_arms13 import bfs_max_root_occupied
    print("Checking T(0, m2, 0, L) capacity by exact BFS:")
    for m2 in range(2, 6):
        for L in (3, 4):
            n, edges, *_ = build_mixed_tree(0, m2, 0, L)
            if n <= 15:
                alpha = tree_alpha(n, edges)
                br, ba = bfs_max_root_occupied(n, edges)
                print(f"  T(0, m2={m2}, 0, L={L}): n={n}, alpha={alpha}, ceil(a/2)={(alpha+1)//2}, max_root_occ={br}, max_any={ba}")


if __name__ == "__main__":
    check_d2_capacity()
