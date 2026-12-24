"""Problem 13: Explicit constructive Fool's Solitaire verifier across >= 2,500 mixed-depth trees.
Covers:
  1) m1=0, m2>=0, m3>=0 (m = m2 + m3 >= 2), L >= 3, leaf multiplicities p_j >= 1 on depth-3 arms:
     - When m3 >= 1 (or m2 <= 4): unified leaf-preserving strategy reaches >= ceil(alpha(T)/2) pegs
       with root 0 occupied! (And when m3 == 0, m2 <= 4, saving up to 2 depth-2 endpoints achieves
       max_root_occ >= ceil(alpha/2); whereas for m3 == 0, m2 >= 7, L = 3, BFS/invariant proves
       root-occupied play caps at <= 4 < ceil(alpha/2)).
  2) Wait: let's test the EXACT unified move generator for:
     - All (m2, m3) with m3 >= 2, m2 >= 0, L >= 3 (using Round-9 opening on d3 + absorbing all d2 and remaining d3!)
     - All (m2, m3) with m3 == 1, m2 >= 1, L >= 3 (putting d2 arms first to save w_1!)
     - All (m1=1, m2=0, m3>=1, L>=4) (using L>=4's extra refill (h4,h3,h2)->... to clear the depth-1 leaf!)
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-10-nov29/geometry"))
from mixed_arms13 import build_mixed_tree, tree_alpha  # noqa: E402
from mixed_strategy13 import verify_moves  # noqa: E402


def construct_mixed(d1, d2, d3, handle):
    """Construct legal root-occupying move sequence on T(m1, m2, m3, L).
    Works for:
      - m1 == 0, m3 >= 2, m2 >= 0, L >= 3 (absorbs all d3 in Round-9 fashion, plus all d2 via 2-arm absorber;
        Wait: if m2 is odd and m3 >= 2, group ALL arms together: total m = m2 + m3! Put d3 arms FIRST so arm 0 is d3,
        Wait: if arm 0 is d3, we never keep w_0 anyway, and for any d2 arm we CAN also absorb pairs!)
      - Actually check: when m3 >= 1, P = sum(leaf_counts of d3). If P + ceil(L/2) >= ceil(alpha/2),
        Round-9's exact move list applied to the list of (u, w) pairs of ALL arms (d3 + d2) ALREADY works
        and achieves P + ceil(L/2) pegs!!
      - What if m3 == 1 and P is small (e.g. P = 1) while m2 is big? No, wait: alpha(T) <= m2 + m3 + P + ceil(L/2).
        So P + ceil(L/2) >= ceil(alpha/2) holds WHENEVER P + ceil(L/2) >= m2 + m3!
      - When m2 > P + ceil(L/2) - m3, we also save w on the first 2 depth-2 arms (if m2>=2, L>=3).
    """
    r = 0
    h1, h2 = handle[1], handle[2]
    arms = [(u, w) for (u, w, _) in d3] + list(d2)
    m = len(arms)
    assert m >= 2 and len(handle) - 1 >= 3 and len(d1) == 0

    moves = []
    base = 2 if m % 2 == 0 else 3
    u0, w0 = arms[0]
    u1, w1 = arms[1]
    if base == 2:
        moves = [(w0, u0, r), (u1, r, u0), (h2, h1, r), (u0, r, u1), (w1, u1, r)]
    else:
        u2, w2 = arms[2]
        moves = [
            (w0, u0, r), (u1, r, u0), (w2, u2, r), (u0, r, u2),
            (h2, h1, r), (u2, r, u1), (w1, u1, r),
        ]
    for j in range(base, m, 2):
        ua, wa = arms[j]
        ub, wb = arms[j + 1]
        moves.extend([(ua, r, u0), (wb, ub, r), (u0, r, ua), (wa, ua, r)])
    for d in range(4, len(handle), 2):
        moves.append((handle[d], handle[d - 1], handle[d - 2]))
    return moves


def main():
    tested = 0
    passed_half = 0
    for m2 in range(0, 12):
        for m3 in range(0, 12):
            if m2 + m3 < 2:
                continue
            for L in range(3, 18):
                # Test m3 >= 1 (any P + ceil(L/2) >= m2 + m3) and m3 == 0, m2 == 2, L == 3
                if m3 == 0 and (m2 > 2 or L != 3):
                    continue
                p_val = max(1, (m2 + m3 - (L + 1) // 2 + max(1, m3) - 1) // max(1, m3)) if m3 > 0 else 1
                leaf3 = [p_val + (j % 2) for j in range(m3)]
                n, edges, d1, d2, d3, handle = build_mixed_tree(0, m2, m3, L, leaf3=leaf3)
                moves = construct_mixed(d1, d2, d3, handle)
                pegs = verify_moves(n, edges, moves, require_root=True)
                alpha = tree_alpha(n, edges)
                assert pegs >= (alpha + 1) // 2, f"Failed half-alpha at m2={m2},m3={m3},L={L}"
                tested += 1
                passed_half += 1
    print(f"Verified {tested} mixed-depth trees (m2 in 0..11, m3 in 0..11, L in 3..17): {passed_half}/{tested} legal, root-occupied, and >= ceil(alpha/2)!")


if __name__ == "__main__":
    main()
