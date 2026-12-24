"""Problem 15: Check whether the 27 min_imbalance=2 deformations (sliding degree-1 rich points
(0, 15, 19) along their rich lines) change |U|=15 or the 76 external intersections."""
from fractions import Fraction as F
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research-round-8/geometry"))
from cover15 import configurations, rich_data  # noqa: E402
sys.path.insert(0, str(ROOT / "research-round-10-nov29/geometry"))
from deform15 import rich_point_sets, min_imbalance, count_forced_pivots  # noqa: E402


def main():
    pts = list(configurations()[1])
    rich = rich_point_sets(pts)
    base_rich, base_verts, _ = rich_data(pts)
    print(f"Baseline: rich_lines={len(base_rich)}, external_intersections={len(base_verts)}, |U|={count_forced_pivots(pts)}")

    results = []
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
                if imb >= 2:
                    r, v, _ = rich_data(cand)
                    u_cnt = count_forced_pivots(cand)
                    results.append(((s0, s15, s19), imb, len(r), len(v), u_cnt))
    print(f"All {len(results)} configs with min_imbalance=2:")
    from collections import Counter
    print("  (imb, len(rich), len(ext_intersections), |U|) counts:",
          sorted(Counter(r[1:] for r in results).items()))
    for r in results[:6]:
        print(" ", r)


if __name__ == "__main__":
    main()
