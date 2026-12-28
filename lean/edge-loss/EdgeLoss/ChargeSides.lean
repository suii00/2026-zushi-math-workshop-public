module

public import Init

@[expose] public section

namespace EdgeLoss.ChargeSides

/-- Start a new second-kind branch after p positive groups. -/
theorem groups {w v p : Int} (single : w + v ≤ 53)
    (cap : v ≤ 22) (pos : 1 ≤ p) :
    w + v*p - 301*p ≤ -248 := by
  have more := Int.mul_le_mul_of_nonneg_right cap (show 0 ≤ p-1 by omega)
  rw [Int.mul_sub, Int.mul_one, Int.mul_sub, Int.mul_one] at more
  omega

/-- Two live children allow a fresh start. One allows a return
with the enhanced bound for positive savings. -/
theorem combine {w u v : Int} (base : w ≤ 32)
    (left : u ≤ -248 + 108) (right : v ≤ -248 + 108) :
    w + u + v ≤ -248 ∧ w + u ≤ -108 := by omega

/-- The two alternatives at the root. a counts ordinary matched pairs. -/
theorem root {a b d τ : Int} (nonneg : 0 ≤ b)
    (branch : a ≤ 12 ∨ a - 301*b ≤ -96)
    (score : 6*d + b + 1 ≤ 4*τ) :
    1806*d + a + 397 ≤ 1204*τ ∧
    (a ≤ 12 → 1806*d + a + 590 ≤ 1204*τ) := by omega

theorem ratio {a d τ n : Int}
    (margin : 1806*d + a + 397 ≤ 1204*τ)
    (matching : 2*d ≤ a + τ)
    (third : 3*d + 2 ≤ 2*(n-τ)) :
    7231*d + 3204 ≤ 2410*n := by omega

/-- Free initial hole, positive cover gap, at least 35 ordinary pairs.
q is the rounded-up number of guaranteed units of savings. -/
theorem free {a b D τ α q : Int} (branch : a - 301*b ≤ -74)
    (score : 6*D + b + 2 ≤ 4*τ)
    (ceil : 301*(q-1) < a+74) :
    6*D + 2 + q ≤ 4*τ ∧ (4*τ-4 ≤ 3*α+q → 2*D ≤ α) := by omega

/-- Exact accounting with the one-hole plays after deleting the root.
A, N, F are sums of independence numbers, matching numbers and scores.
The graph inequalities giving nonnegative residuals are inputs. -/
theorem residual {n τ ν d A N F t : Int}
    (split : n - τ = A + t)
    (margin : 1806*d + (2*ν-τ) + 397 ≤ 1204*τ)
    (plan : d ≤ t - 1 + A - F)
    (avoid : t ≤ 1) (sub : N ≤ ν)
    (third : A ≤ 3*F) (matched : A-F ≤ N) :
    2410*n - 7231*d - 3204 =
      1209*(1-t) + 4*(ν-N) + 1205*(3*F-A) + 4*(N-A+F) +
      3619*(t-1+A-F-d) + 2*(1204*τ-1806*d-(2*ν-τ)-397) ∧
    7231*d + 3204 + 1209*(1-t) + 4*(ν-N) + 1205*(3*F-A) +
      4*(N-A+F) + 3619*(t-1+A-F-d) ≤ 2410*n ∧
    7231*d + 3204 ≤ 2410*n ∧
    (t = 0 → 7231*d + 4413 ≤ 2410*n) := by omega

end EdgeLoss.ChargeSides
