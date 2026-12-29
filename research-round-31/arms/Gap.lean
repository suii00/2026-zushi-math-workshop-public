import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace ArmGap

/-- 二つの一次式を切り替える点での上界。a は端数の価格を切り上げた値以上の整数、
    g は切り上げ後にも残る正の差を表す。 -/
theorem crossing {M g k l r a e : ℤ}
    (hg : 1 ≤ g) (hk : 1 ≤ k) (ha : 1 ≤ a)
    (he : e = 0 ∨ e = 1)
    (half : 2*k ≤ l) (width : l - k ≤ M - 3*e)
    (charge : r*k ≤ a*l) (hi : g+a ≤ k+e) (lo : 2*(g+a) ≤ r+1) :
    g < M ∧ 4*M*g ≤ (M+1-g)^2 := by
  have h : (g+a-e)*(2*g+a-1) ≤ a*(M-3*e) := by
    have h₁ := mul_le_mul_of_nonneg_right (show 2*g+2*a-1 ≤ r by omega)
      (show 0 ≤ k by omega)
    have h₂ := mul_le_mul_of_nonneg_left (show l ≤ M-3*e+k by omega)
      (show 0 ≤ a by omega)
    have h₃ := mul_le_mul_of_nonneg_right (show g+a-e ≤ k by omega)
      (show 0 ≤ 2*g+a-1 by omega)
    linarith
  constructor
  · omega
  rcases he with h₀ | h₁
  · subst e
    linarith [sq_nonneg (2*(g+a)-(M+1-g))]
  · subst e
    have d : 0 ≤ (M-1-g)^2 - 4*g*(M-4) - 4 := by
      linarith [sq_nonneg (2*(g+a)-(M-1-g))]
    have small : 5*g ≤ M+1 := by
      by_contra! bad
      have h₀ := mul_nonneg (show 0 ≤ M+1 by omega) (show 0 ≤ M-4 by omega)
      have h₁ := mul_pos (show 0 < 5*g-M-1 by omega)
        (show 0 < 29*M-91-5*g by omega)
      linarith
    linarith

/-- 下界を与える追加手数 k の選択。七点の木を 2k-1 本使う。 -/
theorem witness {M g : ℤ} (hg : 1 ≤ g) (small : g < M)
    (bound : 4*M*g ≤ (M+1-g)^2) :
    ∃ k : ℤ, 1 ≤ k ∧ k ≤ M ∧ (2*k-1)*k ≤ (k-g)*(M+k) := by
  let k := (M+1-g)/2
  refine ⟨k, by omega, by omega, ?_⟩
  have eq : 2*k = M+1-g ∨ 2*k+1 = M+1-g := by omega
  rcases eq with even | odd
  · nlinarith [congrArg (fun x : ℤ => x^2) even]
  · have pb : (2*k+1)^2 = (M+1-g)^2 := congrArg (fun x : ℤ => x^2) odd
    have aux : M*g ≤ k*(k+1) := by linarith
    linarith [congrArg (fun x : ℤ => x*k) odd]

noncomputable def candidate (M : ℤ) : ℝ :=
  3*(M : ℝ)+1 - 2 * Real.sqrt ((M : ℝ)*(2*(M : ℝ)+1))

/-- 根号を用いた式と整数不等式の同値。 -/
theorem radical {M g : ℤ} (hM : 1 ≤ M) :
    g ≤ ⌊candidate M⌋ ↔ g < M ∧ 4*M*g ≤ (M+1-g)^2 := by
  have pos : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have sq := Real.sq_sqrt (show 0 ≤ (M : ℝ)*(2*(M : ℝ)+1) by nlinarith)
  have ns := Real.sqrt_nonneg ((M : ℝ)*(2*(M : ℝ)+1))
  have s : candidate M < (M : ℝ) := by
    unfold candidate
    by_contra! big
    have h := mul_nonneg
      (show 0 ≤ 2*(M : ℝ)+1-2 * Real.sqrt ((M : ℝ)*(2*(M : ℝ)+1)) by linarith)
      (show 0 ≤ 2*(M : ℝ)+1+2 * Real.sqrt ((M : ℝ)*(2*(M : ℝ)+1)) by linarith)
    nlinarith
  rw [Int.le_floor]
  constructor
  · intro h
    have lt : (g : ℝ) < M := lt_of_le_of_lt h s
    refine ⟨by exact_mod_cast lt, ?_⟩
    unfold candidate at h
    have bound := mul_nonneg
      (show 0 ≤ 3*(M : ℝ)+1-g-2 * Real.sqrt ((M : ℝ)*(2*(M : ℝ)+1)) by linarith)
      (show 0 ≤ 3*(M : ℝ)+1-g+2 * Real.sqrt ((M : ℝ)*(2*(M : ℝ)+1)) by linarith)
    have real : 4*(M : ℝ)*g ≤ ((M : ℝ)+1-g)^2 := by linarith
    exact_mod_cast real
  · rintro ⟨lt, h⟩
    have lt' : (g : ℝ) < M := by exact_mod_cast lt
    have hh : 4*(M : ℝ)*g ≤ ((M : ℝ)+1-g)^2 := by exact_mod_cast h
    unfold candidate
    by_contra! big
    have bound := mul_pos
      (show 0 < 2 * Real.sqrt ((M : ℝ)*(2*(M : ℝ)+1))-(3*(M : ℝ)+1-g) by linarith)
      (show 0 < 3*(M : ℝ)+1-g+2 * Real.sqrt ((M : ℝ)*(2*(M : ℝ)+1)) by linarith)
    linarith

/-- 本文 (3)〜(5) の切替条件を満たす正の差を決める。
    対象は算術部分で、合法手順から条件を導く部分は手証明。 -/
theorem exact_threshold {M g : ℤ} (hM : 1 ≤ M) (hg : 1 ≤ g) :
    (∃ k l r a e : ℤ, 1 ≤ k ∧ 1 ≤ a ∧ (e = 0 ∨ e = 1) ∧
      1 ≤ r ∧ r < l ∧ 2*k ≤ l ∧ l - k ≤ M - 3*e ∧ r*k ≤ a*l ∧
      g+a ≤ k+e ∧ 2*(g+a) ≤ r+1) ↔ g ≤ ⌊candidate M⌋ := by
  rw [radical hM]
  constructor
  · rintro ⟨k, l, r, a, e, hk, ha, he, _, _, half, width, charge, hi, lo⟩
    exact crossing hg hk ha he half width charge hi lo
  · rintro ⟨small, bound⟩
    obtain ⟨k, hk, km, fits⟩ := witness hg small bound
    have ha : 1 ≤ k-g := by
      by_contra! bad
      have non := mul_nonpos_of_nonpos_of_nonneg (show k-g ≤ 0 by omega)
        (show 0 ≤ M+k by omega)
      have pos := mul_pos (show 0 < 2*k-1 by omega) (show 0 < k by omega)
      linarith
    refine ⟨k, M+k, 2*k-1, k-g, 0, hk, ha, Or.inl rfl, ?_, ?_, ?_, ?_, fits, ?_, ?_⟩
    all_goals omega

#print axioms crossing
#print axioms witness
#print axioms radical
#print axioms exact_threshold
end ArmGap
