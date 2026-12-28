import EdgeLoss.CombStars
import Mathlib.Tactic.Linarith

namespace Dual29
open EdgeLoss.CombStars

/-- 盤外からの供給を一つの根に限ったときの二つの費用の比較。
    C, D, U, L, O は手の回数、k は同じ終点への比較手順の有料手数の上界。 -/
theorem rows {c d u l o loss a b k n : Nat}
    (root : c ≤ o + d + u + l)
    (other : l ≤ 2 * o + u)
    (simple : d ≤ o + 1)
    (balance : loss + c = o + d + 2 * u)
    (size : loss ≤ n)
    (first : a = o + 2 * u)
    (second : b = o + 2 * (d + l))
    (cheaper : a ≤ 2 * k ∨ b ≤ 2 * k) :
    a ≤ 2 * k + 2 * n ∧ b ≤ 7 * (2 * k + 2 * n) + 2 := by
  omega

/-- 櫛の入口で q = B - loss が正でなければ、奥まで高い費用が伝わる。 -/
theorem combCases {u l c d j w : Nat}
    (h : Counts u l c j w) (start : 0 < d + u) :
    2 * u + 1 ≤ c + d + 2 * l ∨
    (2 * u ≤ c + d + 2 * l + 3 ∧ 2 * j + 1 ≤ w ∧ u ≤ l + 2) := by
  have cap := capacity h
  have cost' := cost h
  by_cases more : l < u
  · exact .inr ⟨by omega, cost'.1 more, cap.1⟩
  by_cases pos : 2 * u + 1 ≤ c + d + 2 * l
  · exact .inl pos
  have expensive := cost'.2 (by omega) (by omega) (by omega)
  omega

/-- 櫛で θ = (j+1)/4 としたときの全手順に対する価格の下界。
    q は符号付き、W は櫛の点を中点とする手の数。 -/
theorem combBound {u l c d j w loss : Nat} {q : Int}
    (h : Counts u l c j w) (start : 0 < d + u)
    (teeth : 3 ≤ j) (cover : j + 1 ≤ loss)
    (balance : loss + c + l = w + u + d)
    (slope : q + 2 * u = (c : Int) + d + 2 * l) :
    5 * ((j : Int) + 1) ≤ 4 * loss + (j + 1 : Int) * q := by
  rcases combCases h start with hi | ⟨low, hw, cap⟩
  · have gain : 0 ≤ ((j : Int) + 1) * (q - 1) :=
      mul_nonneg (by omega) (by omega)
    have : (j : Int) + 1 ≤ loss := by omega
    linarith
  · have save : 0 ≤ ((j : Int) - 3) * (q + 3) :=
      mul_nonneg (by omega) (by omega)
    have : 2 * (j : Int) - 1 ≤ loss + q := by omega
    linarith

/-- 三つの手順だけでも最適な二価格が強制される。t = j+1。 -/
theorem combPrice {t η θ : Rat}
    (first : 5*t/4 ≤ t - η + θ)
    (third : 5*t/4 ≤ 2*t + η - 3*θ)
    (price : 0 ≤ η) :
    η = 0 ∧ θ = t/4 := by
  constructor <;> linarith

/-- 奇数道で D, U がともに最適なら、q = 1 + f_(2k) に対して価格は一意。 -/
theorem pathPrice {η θ z : Rat}
    (first : -η + θ = -z) (second : -2*θ = -z) :
    η = 3*z/2 ∧ θ = z/2 := by
  constructor <;> linarith

end Dual29

#print axioms Dual29.rows
#print axioms Dual29.combCases
#print axioms Dual29.combBound
#print axioms Dual29.combPrice
#print axioms Dual29.pathPrice
