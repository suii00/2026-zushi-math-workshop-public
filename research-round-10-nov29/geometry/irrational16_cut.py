"""Problem 16: Test Shirakawa et al. Fig. 4 finite cube-net clip connectivity
at the exact irrational equilateral slope SLOPE_EXACT = sqrt(2*sqrt(3) - 9/4) / (3/2)
(both unshifted caps and upper-cap-shifted by delta_x), and analyze the cap-tiling obstruction.
"""
from decimal import Decimal, getcontext
from pathlib import Path
import sys

getcontext().prec = 50
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-6/geometry"))
import strip16  # noqa: E402


def main():
    # Exact target slope: VX/VY = sqrt(2*sqrt(3) - 9/4) / (3/2)
    s2 = Decimal(2) * Decimal(3).sqrt()
    vx_exact = (s2 - Decimal("2.25")).sqrt()
    slope_exact = float(vx_exact / Decimal("1.5"))
    slope_rat = float(strip16.SLOPE)  # 185/252 = 0.73412698...
    print(f"Rational slope 185/252 = {slope_rat:.10f}")
    print(f"Exact equilateral slope = {slope_exact:.10f} (diff = {slope_exact - slope_rat:+.10f})")
    print(f"Shift in upper cap horizontal center = {float(vx_exact) - 185/168:+.10f} cube edges")

    # Test clip connectivity on the exact Round-4 finite grid (N=84) using a close rational
    # convergent to slope_exact: 185/252 is already within 0.00045! Let's test nearby rationals
    # e.g. 185113/252000 or 2962/4033 to see if clip connectivity is stable!
    from fractions import Fraction as F
    from collections import defaultdict, Counter

    orig_slope = strip16.SLOPE
    orig_side = strip16.side
    for test_name, sl in [
        ("rational_185_252", F(185, 252)),
        ("exact_approx_1e-6", F(round(slope_exact * 1000000), 1000000)),
        ("exact_approx_1e-8", F(round(slope_exact * 100000000), 100000000)),
    ]:
        N = strip16.N
        LEFT = strip16.LOW[0] - sl * strip16.LOW[1] - 2 * N
        # Temporarily evaluate clip with slope sl
        incidence = defaultdict(list)
        area2 = 0
        faces = 0

        def side_fn(p):
            return p[0] - sl * p[1]

        def clip_fn(poly, cut, sign):
            out = []
            if not poly:
                return out
            for a, b in zip(poly, poly[1:] + poly[:1]):
                h, k = sign * (side_fn(a) - cut), sign * (side_fn(b) - cut)
                if h >= 0:
                    out.append(a)
                if h * k < 0:
                    t = F(h, h - k)
                    out.append(tuple(x + t * (y - x) for x, y in zip(a, b)))
            return out

        for uncut in strip16.material():
            poly = clip_fn(clip_fn(uncut, LEFT, 1), LEFT + 4 * N, -1)
            if len(poly) < 3:
                continue
            boundary = list(zip(poly, poly[1:] + poly[:1]))
            area = abs(sum(x * v - u * y for (x, y), (u, v) in boundary))
            if not area:
                continue
            area2 += area
            for a, b in boundary:
                incidence[tuple(sorted((a, b)))].append(faces)
            faces += 1
        facegraph = {i: [] for i in range(faces)}
        bdry = defaultdict(list)
        for (a, b), cells in incidence.items():
            if len(cells) == 2:
                u, v = cells
                facegraph[u].append(v)
                facegraph[v].append(u)
            else:
                bdry[a].append(b)
                bdry[b].append(a)
        vcount = len({p for e in incidence for p in e})
        chi = vcount - len(incidence) + faces
        fc = strip16.connected(facegraph)
        bc = strip16.connected(bdry)
        print(f"  {test_name}: slope={float(sl):.10f}, area={float(area2/(2*N*N)):.8f}, V,E,F=({vcount},{len(incidence)},{faces}), chi={chi}, face_comp={fc}, bdry_comp={bc}")


if __name__ == "__main__":
    main()
