"""Problem 16 (Round 12): Independent geometric verification of the central-triangle angle
identity in the equilateral convex hexagon reduction (from Open Math OS `PROVED #2` proof
for Arseneva-Demaine-Kamata-Uehara CCCG 2022 convex simple polygon DCT common unfolding):
  If a convex equilateral hexagon X_0...X_5 has alternating interior angles a_0,b_0,a_1,b_1,a_2,b_2
  with sum(a_k) = sum(b_k) = 2*pi, then the central triangle X_0 X_2 X_4 has side lengths
  2*s*sin(b_k/2), forcing (a_0, a_1, a_2) = (b_1, b_2, b_0).
NOTE (Gate 0 prior-art audit): Demaine-Kamata (arXiv:2612.05415v1 §7, reported by Open Math OS)
proves general nonexistence even without convexity; NO novelty is claimed here."""
import math
import random


def main():
    rng = random.Random(2026)
    max_err = 0.0
    for _ in range(1000):
        # Sample positive beta_0, beta_1, beta_2 with beta_0 + beta_1 + beta_2 = pi and each < pi/2
        # so that b_k = 2*beta_k in (0, pi) and a_k = 2*beta_{k+1} in (0, pi) -> strictly convex equilateral hexagon!
        while True:
            u = rng.uniform(0.15, math.pi / 2 - 0.15)
            v = rng.uniform(0.15, math.pi / 2 - 0.15)
            w = math.pi - u - v
            if 0.15 < w < math.pi / 2 - 0.15:
                betas = [u, v, w]
                break
        # Construct X0, X2, X4 as a triangle with side lengths 2*sin(beta_0), 2*sin(beta_1), 2*sin(beta_2)
        # (opposite angles are beta_0, beta_1, beta_2 by Law of Sines with circumradius R = 1!).
        # Place X0, X2, X4 on the unit circle at angles 0, 2*beta_2, 2*beta_2 + 2*beta_0 (mod 2*pi):
        # Wait: chord(X0, X2) = 2*sin(beta_0), chord(X2, X4) = 2*sin(beta_1), chord(X4, X0) = 2*sin(beta_2).
        ang = [0.0, 2.0 * betas[0], 2.0 * (betas[0] + betas[1])]
        X_even = [(math.cos(t), math.sin(t)) for t in ang]
        # Place X1, X3, X5 outward from each chord at distance 1 from both endpoints:
        X = [None] * 6
        for k in range(3):
            X[2 * k] = X_even[k]
            p, q = X_even[k], X_even[(k + 1) % 3]
            mx, my = 0.5 * (p[0] + q[0]), 0.5 * (p[1] + q[1])
            dx, dy = q[0] - p[0], q[1] - p[1]
            L = math.hypot(dx, dy)
            h = math.sqrt(max(0.0, 1.0 - (L / 2.0) ** 2))
            # Outward normal for CCW polygon is (dy/L, -dx/L)
            X[2 * k + 1] = (mx + h * dy / L, my - h * dx / L)
        # Verify all 6 edge lengths == 1 and compute all 6 interior angles
        for i in range(6):
            p, q = X[i], X[(i + 1) % 6]
            assert abs(math.hypot(q[0] - p[0], q[1] - p[1]) - 1.0) < 1e-12
        angles = []
        for i in range(6):
            prev_p = X[(i - 1) % 6]
            cur_p = X[i]
            next_p = X[(i + 1) % 6]
            v1 = (prev_p[0] - cur_p[0], prev_p[1] - cur_p[1])
            v2 = (next_p[0] - cur_p[0], next_p[1] - cur_p[1])
            dot = max(-1.0, min(1.0, v1[0] * v2[0] + v1[1] * v2[1]))
            cross = v2[0] * v1[1] - v2[1] * v1[0]
            assert cross > 0, "Not strictly convex!"
            angles.append(math.acos(dot))
        a = [angles[0], angles[2], angles[4]]
        b = [angles[1], angles[3], angles[5]]
        err = max(abs(a[0] - b[1]), abs(a[1] - b[2]), abs(a[2] - b[0]))
        max_err = max(max_err, err)
    assert max_err < 1e-12
    print(f"Problem 16 equilateral convex hexagon angle identity verified on 1000/1000 random hexagons: max_err={max_err:.3e}")


if __name__ == "__main__":
    main()
