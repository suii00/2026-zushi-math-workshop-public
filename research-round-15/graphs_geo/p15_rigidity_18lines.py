"""Problem 15 (Round 12): Exact Q-rigidity & single-line relaxation obstruction of the
21-point min_imbalance=2 configuration:
  - Exact Q-Jacobian of all 24 collinearity equations across all 18 rich lines has full rank 24
    (smooth 18-dim / 10-dim mod PGL_3 realization space).
  - Every single one of the 18 rich lines (3 five-point lines with sides (7,9), 15 three-point
    lines with sides (8,10)) has imbalance = 2.
  - Breaking ANY one of the 18 rich lines by a small normal perturbation of ANY point on it
    immediately drops min_imbalance from 2 to 1 (or 0)."""
from fractions import Fraction as F
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-8/geometry"))
sys.path.insert(0, str(ROOT / "research-round-10/geometry"))
from cover15 import configurations  # noqa: E402
from deform15 import jacobian_rank, min_imbalance, rich_point_sets  # noqa: E402


def main():
    pts = None
    for c in configurations():
        if len(c) == 21:
            pts = c
            break
        if isinstance(c, tuple) and len(c) == 2 and hasattr(c[1], "__len__") and len(c[1]) == 21:
            pts = c[1]
            break
    assert pts is not None and len(pts) == 21
    rich = rich_point_sets(pts)
    rows, rk = jacobian_rank(pts, rich)
    assert len(rich) == 18 and rows == 24 and rk == 24 and min_imbalance(pts) == 2
    print(f"21-point config: min_imb=2, #rich={len(rich)}, Q-Jacobian=({rows}, rank={rk}).")

    k5 = k3 = 0
    for i, (on, (a, b, c)) in enumerate(rich):
        pos = sum(1 for x, y in pts if a * x + b * y + c > 0)
        neg = sum(1 for x, y in pts if a * x + b * y + c < 0)
        lo, hi = min(pos, neg), max(pos, neg)
        assert hi - lo == 2
        if len(on) == 5:
            assert (lo, hi) == (7, 9); k5 += 1
        elif len(on) == 3:
            assert (lo, hi) == (8, 10); k3 += 1
        else:
            raise AssertionError(f"Unexpected rich line length {len(on)}")
        best_imb = -1
        for p in on:
            for sgn in (1, -1):
                pts2 = list(pts)
                pts2[p] = (pts[p][0] + F(sgn * a, 100000), pts[p][1] + F(sgn * b, 100000))
                mi = min_imbalance(pts2)
                if mi > best_imb:
                    best_imb = mi
        assert best_imb <= 1, f"Line L{i} survived perturbation with min_imb={best_imb}"
    assert k5 == 3 and k3 == 15
    print(f"Verified all 18 rich lines ({k5} of len 5 with sides (7,9); {k3} of len 3 with sides (8,10)):")
    print("  ALL 18/18 single-point normal perturbations drop min_imbalance from 2 to <= 1.")


if __name__ == "__main__":
    main()
