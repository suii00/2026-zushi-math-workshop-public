import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

namespace SpectrumDual29

/-- 距離 s を作るための道と三角形の必要十分条件。-/
theorem decompose {x y e s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 ≤ s) :
    (s ≤ 2*e+x ∧ s ≤ 2*e+y ∧ s ≤ 3*e) ↔
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 2*a+3*b = s ∧ b ≤ x ∧ b ≤ y ∧ a+b ≤ e := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    by_cases t : s ≤ 2*e
    · refine ⟨s/2, 0, ?_, le_rfl, ?_, hx, hy, ?_⟩ <;> linarith
    · refine ⟨3*e-s, s-2*e, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨a, b, _, _, ha, hb, hc, hd⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- 価格を固定したときの最小語は、A,B の片方を抑えれば短くできる。-/
theorem length {a b n m j : ℕ} (total : 2*m = a+b)
    (sa : a ≤ b+2*n) (sb : b ≤ 7*a+2)
    (cost : a ≤ n+j ∨ b ≤ n+j) : m ≤ 4*(n+j)+1 := by omega

/-- 一座標だけを指定したとき、三角形の余りは比率 1/4 で吸収できる。-/
theorem projected (s b v : ℝ) :
    (s+b)/2 + (1-s-2*b)*v = s/2 + 2*b*(1/4) + (1-s-2*b)*v := by linarith

/-- 通常の予算証明で使う二つの非負長の評価。-/
theorem bound {η θ c n a b : ℝ} (ea : 0 ≤ η) (eb : 0 ≤ θ) (pos : 0 < η+θ)
    (cost : (1-η-θ)*c + η*a + θ*b ≤ n) (nn : 0 ≤ c) (small : c ≤ n) :
    (η+θ)*a ≤ n+(η+θ)*n ∨ (η+θ)*b ≤ n+(η+θ)*n := by
  have h : 0 ≤ (η+θ)*(n-c) := mul_nonneg pos.le (sub_nonneg.mpr small)
  rcases le_total a b with h' | h'
  · left
    linarith [mul_le_mul_of_nonneg_left h' eb]
  · right
    linarith [mul_le_mul_of_nonneg_left h' ea]

end SpectrumDual29

#print axioms SpectrumDual29.decompose
#print axioms SpectrumDual29.length
#print axioms SpectrumDual29.projected
#print axioms SpectrumDual29.bound
