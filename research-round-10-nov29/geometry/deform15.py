"""Exact rational rigidity and single-point perturbation analysis of the 21-point config (Problem 15)."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-8/geometry"))
from cover15 import configurations, rich_data  # noqa: E402
from extend15 import line_scores  # noqa: E402


def rref_rank(matrix):
    """Exact rank over Q using Gaussian elimination."""
    rows = [row[:] for row in matrix]
    m = len(rows)
    if m == 0:
        return 0
    n = len(rows[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = F(1) / rows[r][c]
        rows[r] = [v * inv for v in rows[r]]
        for i in range(m):
            if i != r and rows[i][c] != 0:
                fac = rows[i][c]
                rows[i] = [rows[i][j] - fac * rows[r][j] for j in range(n)]
        r += 1
    return r


def rich_point_sets(pts):
    """Return list of point-index tuples for all lines with >= 3 points."""
    rich = []
    seen = set()
    for i, j in combinations(range(len(pts)), 2):
        xi, yi = pts[i]
        xj, yj = pts[j]
        a, b, c = yi - yj, xj - xi, xi * yj - yi * xj
        on = tuple(k for k, (xk, yk) in enumerate(pts) if a * xk + b * yk + c == 0)
        if len(on) >= 3 and on not in seen:
            seen.add(on)
            rich.append((on, (a, b, c)))
    return rich


def jacobian_rank(pts, rich):
    """Build exact Jacobian of collinearity det(p_i, p_j, p_k) = 0 over all triples on rich lines."""
    n = len(pts)
    rows = []
    for on, _ in rich:
        p0 = on[0]
        p1 = on[1]
        x0, y0 = pts[p0]
        x1, y1 = pts[p1]
        for pk in on[2:]:
            xk, yk = pts[pk]
            # det([x0,y0,1],[x1,y1,1],[xk,yk,1]) = x0(y1-yk) - y0(x1-xk) + (x1*yk - y1*xk)
            row = [F(0)] * (2 * n)
            row[2 * p0] = y1 - yk
            row[2 * p0 + 1] = xk - x1
            row[2 * p1] = yk - y0
            row[2 * p1 + 1] = x0 - xk
            row[2 * pk] = y0 - y1
            row[2 * pk + 1] = x1 - x0
            rows.append(row)
    return len(rows), rref_rank(rows)


def min_imbalance(pts):
    scores = line_scores(pts)
    return min(abs(v) for v in scores.values())


def count_forced_pivots(pts, max_add=5):
    from pivots15 import lines, may_cover
    ld = lines(pts)
    cov01 = set()
    for ids, d in ld:
        cov01 |= may_cover(ids, d, 0, max_add)
        cov01 |= may_cover(ids, d, 1, max_add)
    return len(set(range(len(pts))) - cov01)


def main():
    pts = list(configurations()[1])
    rich = rich_point_sets(pts)
    print(f"21-point configuration: {len(pts)} points, {len(rich)} rich lines (>=3 pts)")
    eqs, rk = jacobian_rank(pts, rich)
    dof = 2 * len(pts) - rk
    print(f"Jacobian equations={eqs}, exact Q-rank={rk}, total DOF={dof}, non-projective DOF (dof - 8)={dof - 8}")

    # Single-point perturbation analysis:
    # (a) Move p_i off all incident lines by tiny rational generic offset (eps, eps^2) -> breaks all collinearities through p_i
    # (b) Slide p_i along each incident rich line L by a small rational step along L
    base_imb = min_imbalance(pts)
    base_u = count_forced_pivots(pts)
    print(f"Baseline: min_imbalance={base_imb}, forced_pivots(U)={base_u}")

    eps = F(1, 100003)
    eps2 = F(1, 1000003)
    off_summary = []
    slide_summary = []
    for i in range(len(pts)):
        xi, yi = pts[i]
        # Generic off-line perturbation (check no accidental new collinearity)
        pts_off = pts[:]
        pts_off[i] = (xi + eps, yi + eps2)
        imb_off = min_imbalance(pts_off)
        u_off = count_forced_pivots(pts_off)
        inc_rich = [(on, abc) for on, abc in rich if i in on]
        off_summary.append((i, len(inc_rich), imb_off, u_off))

        # Slide along each incident rich line
        for on, (a, b, c) in inc_rich:
            # direction vector along line: (-b, a)
            dx, dy = -b, a
            g = max(abs(dx), abs(dy))
            step = F(1, 10007) / g
            pts_sl = pts[:]
            pts_sl[i] = (xi + dx * step, yi + dy * step)
            imb_sl = min_imbalance(pts_sl)
            u_sl = count_forced_pivots(pts_sl)
            slide_summary.append((i, len(on), imb_sl, u_sl))

    print("Off-line generic perturbation per point (id, deg_rich, min_imb, |U|):")
    for row in off_summary:
        print(" ", row)
    from collections import Counter
    print("Off-line (min_imb, |U|) counts:", sorted(Counter((r[2], r[3]) for r in off_summary).items()))
    print("Slide-along-rich-line (min_imb, |U|) counts:", sorted(Counter((r[2], r[3]) for r in slide_summary).items()))


if __name__ == "__main__":
    main()
