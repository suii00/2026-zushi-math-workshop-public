"""Problem 15: Construct explicit finite rational deformations of the 21-point configuration
preserving all 18 rich lines (within the 10-DOF non-projective kernel) and check min_imbalance."""
from fractions import Fraction as F
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-8/geometry"))
from cover15 import configurations  # noqa: E402
from extend15 import line_scores  # noqa: E402
sys.path.insert(0, str(ROOT / "research-round-10-nov29/geometry"))
from deform15 import rich_point_sets, min_imbalance, count_forced_pivots  # noqa: E402


def main():
    pts = list(configurations()[1])
    rich = rich_point_sets(pts)

    # Find points of rich-degree 1, 2, >=4
    deg = [sum(1 for on, _ in rich if i in on) for i in range(len(pts))]
    print("Rich-line degrees per point:", list(enumerate(deg)))

    # 1. Exact non-projective finite deformations moving degree-1 rich points (0, 15, 19)
    # Moving a degree-1 rich point along its unique rich line preserves ALL 18 rich lines,
    # while changing cross-ratios / 2-point lines! Test large rational steps t along those lines!
    deg1 = [i for i, d in enumerate(deg) if d == 1]
    print("Degree-1 rich points:", deg1)
    for idx in deg1:
        on, (a, b, c) = next((on, abc) for on, abc in rich if idx in on)
        dx, dy = -b, a
        xi, yi = pts[idx]
        # Test steps k/7 for k in -5..5 (avoiding colliding with other points on the line)
        preserved = []
        improved = []
        for num in range(-10, 11):
            if num == 0:
                continue
            step = F(num, 7)
            nx, ny = xi + step * dx, yi + step * dy
            if (nx, ny) in pts:
                continue
            cand = pts[:]
            cand[idx] = (nx, ny)
            # Check all 18 rich lines are STILL collinear and no new rich lines appeared (or check min_imbalance)
            new_rich = rich_point_sets(cand)
            imb = min_imbalance(cand)
            preserved.append((step, len(new_rich), imb))
            if imb >= 3:
                improved.append((step, imb))
        print(f"Point {idx} (on {on}): tested {len(preserved)} steps, min_imbalance values={sorted(set(r[2] for r in preserved))}, >=3 count={len(improved)}")

    # 2. Find an exact rational nullvector in the 10-DOF non-projective kernel that moves >1 points
    # Wait: moving ONLY the 3 degree-1 points along their 3 rich lines already gives 3 non-projective DOFs!
    # What are the remaining 7 non-projective DOFs? Let's check degree-2 points!
    # A degree-2 rich point is the unique intersection of 2 rich lines -> fixed by those 2 lines!
    # Wait: why is total DOF = 18 = 8 (PGL3) + 10?!
    # Because 3 degree-1 points have 1 DOF each = 3 DOFs, AND what has the other 7 DOFs?
    # Let's check the Jacobian nullspace basis over Q!
    from deform15 import rref_rank
    n = len(pts)
    rows = []
    for on, _ in rich:
        p0, p1 = on[0], on[1]
        x0, y0 = pts[p0]
        x1, y1 = pts[p1]
        for pk in on[2:]:
            xk, yk = pts[pk]
            row = [F(0)] * (2 * n)
            row[2 * p0] = y1 - yk; row[2 * p0 + 1] = xk - x1
            row[2 * p1] = yk - y0; row[2 * p1 + 1] = x0 - xk
            row[2 * pk] = y0 - y1; row[2 * pk + 1] = x1 - x0
            rows.append(row)
    # Compute RREF to inspect free variables
    m = len(rows)
    cols = 2 * n
    r = 0
    piv_cols = []
    for c in range(cols):
        piv = next((i for i in range(r, m) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = F(1) / rows[r][c]
        rows[r] = [v * inv for v in rows[r]]
        for i in range(m):
            if i != r and rows[i][c] != 0:
                fac = rows[i][c]
                rows[i] = [rows[i][j] - fac * rows[r][j] for j in range(cols)]
        piv_cols.append(c)
        r += 1
    free_cols = [c for c in range(cols) if c not in piv_cols]
    print(f"Free coordinate variables ({len(free_cols)}): {[(c//2, 'x' if c%2==0 else 'y') for c in free_cols]}")

    # Check exact simultaneous move of ALL THREE degree-1 points (0, 15, 19) along their rich lines
    # across a 3D grid {-3/2, -1/2, 1/2, 3/2}^3 (64 finite deformations preserving ALL 18 rich lines!)
    imb_counts = {}
    for s0 in (F(-3, 2), F(-1, 2), F(1, 2), F(3, 2)):
        for s15 in (F(-3, 2), F(-1, 2), F(1, 2), F(3, 2)):
            for s19 in (F(-3, 2), F(-1, 2), F(1, 2), F(3, 2)):
                cand = pts[:]
                for idx, st in ((0, s0), (15, s15), (19, s19)):
                    _, (a, b, _) = next((on, abc) for on, abc in rich if idx in on)
                    xi, yi = pts[idx]
                    cand[idx] = (xi - st * b, yi + st * a)
                if len(set(cand)) < 21:
                    continue
                imb = min_imbalance(cand)
                imb_counts[imb] = imb_counts.get(imb, 0) + 1
    print("Simultaneous 3-point deformation along rich lines (64 configs) min_imbalance counts:", sorted(imb_counts.items()))


if __name__ == "__main__":
    main()
