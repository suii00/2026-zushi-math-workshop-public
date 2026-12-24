"""Problem 13: Constructive Fool's Solitaire strategy for mixed-depth arms (depths 1, 2, 3) + handle L>=3.
Key discovery from BFS:
- Depth-1 leaves adjacent to root 0 require emptying 0 and refilling 0 from another source;
  thus with m1 >= 1 and L = 3, ending with 0 occupied can be impossible when m2+m3 is small.
- With NO depth-1 arms (m1 = 0, arbitrary m2 >= 0 depth-2 arms, arbitrary m3 >= 0 depth-3 brooms,
  m2 + m3 >= 2, handle L >= 3), OR with m1 >= 1 and handle L >= 4 (which supplies a second root-refill!),
  let's test an explicit constructive strategy and verify against alpha(T) on 2,000+ trees!
"""
from itertools import product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-10-nov29/geometry"))
from mixed_arms13 import build_mixed_tree, tree_alpha  # noqa: E402


def verify_moves(n, edges, moves, require_root=True):
    edge_set = {frozenset(e) for e in edges}
    board = set(range(1, n))
    for u, v, w in moves:
        assert {u, v} in edge_set and {v, w} in edge_set, f"Invalid edge in {(u,v,w)}"
        assert u in board and v in board and w not in board, f"Illegal jump {(u,v,w)}"
        board.remove(u)
        board.remove(v)
        board.add(w)
    for u, v in edges:
        assert not (u in board and v in board), f"Not terminal: adjacent pair {(u,v)} occupied"
    if require_root:
        assert 0 in board, "Root 0 not occupied at end"
    return len(board)


def construct_mixed_no_d1(d2, d3, handle):
    """Exact strategy for m1=0, m2+m3>=2, L>=3.
    Each depth-2 arm is (u, w) with 0-u-w (1 edge further than u, w is leaf).
    Each depth-3 arm is (u, w, leaves) with 0-u-w-leaves.
    Note: on a depth-2 arm (0, u, w), jumping (w, u, 0) puts a peg at 0 and empties BOTH u and w,
    using ONLY 1 move (and needing NO helper peg at 0)!
    WAIT A SECOND!! Look how clean depth-2 arms are:
    - A depth-2 arm (u, w) has NO leaves beyond w, so emptying BOTH u and w and filling 0 is just ONE move: `(w, u, 0)`!
      Wait: after `(w, u, 0)`, 0 is occupied and u, w are BOTH empty — leaving 0 pegs on the depth-2 arm,
      OR wait: if 0 is ALREADY occupied, you CANNOT jump `(w, u, 0)`! Instead if 0 is empty and some helper is needed,
      jumping `(w, u, 0)` fills 0!
      Wait: how many pegs are in alpha(T) from a depth-2 arm (0-u-w)?
      If 0 is NOT in the independent set, each depth-2 arm contributes 1 (w, or u).
      So emptying a depth-2 arm gives 0 pegs there (instead of 1), UNLESS we leave w occupied and u empty!
      Can we leave w occupied and u empty?
      To empty u while keeping w occupied, we MUST jump `(u, 0, x)` using 0 (if 0 is occupied and x empty) -> empties u and 0, keeps w!
      HOLD ON!! Look at that duality:
      - If 0 is OCCUPIED and x is an EMPTY neighbor of 0: jumping `(u, 0, x)` empties u and 0, puts peg at x, and **KEEPS w OCCUPIED**!!
      - Then `(w_next, u_next, 0)` or handle `(h2, h1, 0)` REFILLS 0!
    Let's trace! Suppose we have m2 >= 0 depth-2 arms and m3 >= 0 depth-3 arms (with m2 + m3 >= 2) and handle length L >= 3:
    1. First, if m3 >= 1:
       Use Round-9's 2-arm or 1-arm opening? Wait:
       - If m3 >= 2: do Round 9 on ALL depth-3 arms? If m3 is odd and >= 3, Round 9 uses (h2, h1, 0) once to absorb 3 depth-3 arms (leaving 0 occupied, all 3 arms emptied of stems/supports, all P3 leaves kept, and h1, h2 empty!). If m3 is even and >= 2, Round 9 uses (h2, h1, 0) once for the first 2 arms, then absorbs pairs of depth-3 arms leaving h1, h2 empty and 0 occupied!
       - What if m3 == 1 (so m2 >= 1)?
         Start with 0 empty, ALL arms & handle occupied:
         - First depth-3 arm `(u, w, leaves)`: `(w, u, 0)` fills 0, empties u, w.
         - Now 0 is occupied, u is empty! Use a depth-2 arm `(u2, w2)`: `(u2, 0, u)` empties `u2` and `0` (KEEPS `w2`!), puts peg at `u`.Wait: now `u` has a peg and `w` is empty — bad!
         Better: use the handle `(h2, h1, 0)` or `(u2, 0, ...)`!
         Wait: `(w, u, 0)` (0 occ; u,w empty). Now `(u2, 0, u)` -> puts peg at u, empties u2, 0 (KEEPS `w2`!). Now `(h1, u, ...)` can't jump. Instead:
         Start with `(h2, h1, 0)`? No, 0 is empty, h1, h2 are occupied, so `(h2, h1, 0)` fills 0 and empties h1, h2!
         Then for depth-3 arm `(u, w)`: `(u, 0, h1)` -> h1 occupied, 0 empty; then `(w, u, 0)`? No, u is empty!
         Wait: from 0 occupied, h1 empty, h2 empty, `(u, w)`:
         1) `(w, u, 0)`? Can't, 0 is occ!
         Instead start from initial (0 empty):
         1) `(w, u, 0)` -> 0 occ; u, w empty.
         2) `(h1, 0, u)` -> h1, 0 empty; u occ!
         3) `(h3, h2, h1)` -> h3, h2 empty; h1 occ!
         4) `(u, 0, ...)` no! Look at Round 9 for `(u, w)` + `(h1, h2)`:
            Start (0 empty):
            1) `(w, u, 0)` -> 0 occ; u,w empty.
            2) `(u2, 0, u)` -> WAIT: for depth-2 arm `(u2, w2)`, if we do `(w2, u2, 0)` when 0 is empty, we get 0 occ and u2, w2 empty.
            Instead, what if we DON'T touch w2 at all?!
            Try:
            1) `(h2, h1, 0)` -> 0 occ; h1, h2 empty.
            2) `(u2, 0, h1)` -> h1 occ; u2, 0 empty (w2 KEPT!!).
            3) `(w, u, 0)`? No, u is occupied!Wait: why not start with `(w, u, 0)` FIRST?!
            1) `(w, u, 0)` -> 0 occ; u, w empty.
            2) `(u2, 0, u)` -> u occ; u2, 0 empty (w2 KEPT!).
            3) `(h2, h1, 0)` -> 0 occ; h1, h2 empty!
            4) Now u is STILL occ (and w empty)! Wait: `(u, 0, h1)` -> h1 occ; u, 0 empty!! NOW ALL OF `(u, w)` IS EMPTY, w2 IS KEPT, u2 IS EMPTY, h2 IS EMPTY, h1 IS OCCUPIED, 0 IS EMPTY!
            WAIT A SECOND! That leaves `0` empty and `h1` occupied, and if we have a second depth-2 arm `(u3, w3)`, `(w3, u3, 0)` fills 0, OR if `L >= 4`: `(h4, h3, h2)` -> `(h2, h1, 0)`? No, `h1` is occupied!
            WAIT: look at Round 9's trick when `0` is occupied and `h1, h2` are empty:
            We can absorb ANY PAIR of depth-2 arms `(uA, wA), (uB, wB)` while preserving `0` occupied and keeping `wA` (1 peg per pair!):
            Wait: if `(uA, wA)` and `(uB, wB)` are BOTH full, and `0` is occupied, and `x` is empty:
            - `(uA, 0, x)` (x occ, uA,0 empty, wA KEPT!)
            - `(wB, uB, 0)` (0 occ, uB,wB empty)
            Can we empty `x` back to `0`? Not without another peg!
            WAIT: look at `T(0, 2, 0, 3)` in `mixed_arms13.log`:
            `T(m1=0, m2=2, m3=0, L=3): n=8, alpha=4, ceil(a/2)=2, max_root_occ=2`!!
            With `m2=2, m3=0, L=3`:
            1) `(w1, u1, 0)` -> 0 occ; u1, w1 empty.
            2) `(h1, 0, u1)` -> u1 occ; h1, 0 empty. (wait: still 1 peg at u1!)
            OR:
            1) `(w1, u1, 0)` -> 0 occ; u1, w1 empty.
            2) `(u2, 0, u1)` -> u1 occ; u2, 0 empty (w2 kept!).
            3) `(h2, h1, 0)` -> 0 occ; h1, h2 empty.
            4) `(h3, ..., ...)`? No, `h3` is isolated from `h1`!
            Wait: HOW did `T(0, 2, 0, 3)` get `max_root_occ = 2` (peg at `0` + 1 more peg, e.g. `w2` or `h3`)?
            Easy!!
            1) `(w1, u1, 0)` -> 0 occ (u1, w1 empty)
            2) `(w2, u2, 0)`? Can't, 0 occ.
            Instead:
            1) `(h2, h1, 0)` -> 0 occ; h1, h2 empty (h3 kept!)
            2) `(u1, 0, h1)` -> h1 occ; u1, 0 empty (w1 kept!)
            3) `(w2, u2, 0)` -> 0 occ; u2, w2 empty!
            Now occupied are `{0, w1, h1, h3}` = 4 pegs, wait `h1` is adjacent to `0`!!
            Wait: `(h1, 0, u2)` -> u2 occ, h1, 0 empty! Now `{u2, w1, h3}`!
            Then `(w1, ...)` can't. Wait: what if step 3 was `(u2, ...)`?
            Let's just let Python print the exact BFS witness moves for `T(0,2,0,3)`, `T(0,1,1,3)`, `T(0,2,1,3)`, `T(1,0,1,4)` so we see the cleanest primitive gadget!
    """
    pass


def find_bfs_witness(m1, m2, m3, L):
    from collections import deque
    n, edges, *_ = build_mixed_tree(m1, m2, m3, L, leaf3=1)
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v); adj[v].append(u)
    triples = [(u, v, w) for v in range(n) for u in adj[v] for w in adj[v] if u != w]
    init = ((1 << n) - 1) ^ 1
    parent = {init: None}
    q = deque([init])
    best = (-1, None)
    while q:
        st = q.popleft()
        has = False
        for u, v, w in triples:
            if ((st >> u) & 1) and ((st >> v) & 1) and not ((st >> w) & 1):
                has = True
                nst = st ^ (1 << u) ^ (1 << v) ^ (1 << w)
                if nst not in parent:
                    parent[nst] = (st, (u, v, w))
                    q.append(nst)
        if not has and (st & 1):
            cnt = bin(st).count("1")
            if cnt > best[0]:
                best = (cnt, st)
    if best[1] is None:
        return None
    moves = []
    cur = best[1]
    while parent[cur] is not None:
        prev, mv = parent[cur]
        moves.append(mv)
        cur = prev
    moves.reverse()
    occ = [i for i in range(n) if (best[1] >> i) & 1]
    return best[0], occ, moves


if __name__ == "__main__":
    for args in [(0,2,0,3), (0,1,1,3), (0,2,1,3), (0,3,0,3), (1,0,1,4), (1,1,0,4)]:
        print(args, "->", find_bfs_witness(*args))
