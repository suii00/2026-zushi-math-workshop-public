module

public import Mathlib

@[expose] public section

/-! Binary sizes of graph codes. The term log₂(n!) must cancel even for
    isomorphism classes. All bounds below use explicit finite exponents. -/
noncomputable section
namespace EdgeLoss
open Real Filter Asymptotics
open scoped goldenRatio Topology

def L (n : ℕ) := logb φ n
def D (n : ℕ) := logb 2 n
def bits (n : ℕ) : ℝ := (n.choose 2 : ℝ) - (n:ℝ) * D n

lemma square_small {b : ℝ} (hb : 1 < b) :
    ∀ᶠ n : ℕ in atTop, (logb b n)^2 ≤ (n:ℝ) := by
  have hp := log_pos hb
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).bound hp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with n hn hn'
  have h1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn'
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (log_nonneg h1),
    ← Real.sqrt_eq_rpow, abs_of_nonneg (sqrt_nonneg _)] at hn
  have hh : logb b n ≤ √(n:ℝ) := (div_le_iff₀ hp).mpr (by linarith)
  nlinarith [sq_sqrt (by positivity : (0:ℝ) ≤ n), logb_nonneg hb h1]

lemma scales : ∀ᶠ n : ℕ in atTop, 16 ≤ n ∧ 0 ≤ L n ∧ 0 ≤ D n ∧
    L n ^ 2 ≤ (n:ℝ) ∧ D n ^ 2 ≤ (n:ℝ) ∧ (2 * L n + D n ≤ (n:ℝ)) := by
  filter_upwards [square_small one_lt_goldenRatio,
    square_small (by norm_num : (1:ℝ)<2), eventually_ge_atTop 16] with n ha hb hn
  have hn' : (16:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : (1:ℝ) ≤ (n:ℝ) := by linarith
  refine ⟨hn, logb_nonneg one_lt_goldenRatio ht, logb_nonneg (by norm_num) ht,ha,hb,?_⟩
  unfold D L
  nlinarith [sq_nonneg (logb φ n - 2),sq_nonneg (logb 2 n - 2)]

lemma digit_bounds (n : ℕ) (hn : 0 < n) :
    (Nat.log 2 n:ℝ) ≤ D n ∧ D n ≤ (Nat.log 2 n:ℝ)+1 := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · apply (le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) h).mpr
    rw [rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  · apply (logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) h).mpr
    rw [← Nat.cast_succ, rpow_natCast]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le

lemma pow2_log (q : ℕ) : logb 2 ((2:ℝ)^q) = q := by
  rw [← rpow_natCast, logb_rpow (by norm_num) (by norm_num)]

lemma log_lower (b a m n : ℕ) (hn : 0 < n)
    (hc : 2 ^ m.choose 2 ≤ 2 ^ b * a * n.factorial) :
    0 < a ∧ (m.choose 2 : ℝ) - b - n * D n ≤ logb 2 a := by
  have ha : 0 < a := by
    by_contra! h
    have : a = 0 := by omega
    rw [this,mul_zero, zero_mul] at hc
    exact (not_le.mpr (by positivity)) hc
  have h : (2:ℝ)^m.choose 2 ≤ 2 ^ b * (a:ℝ) * (n:ℝ)^n := by
    exact_mod_cast hc.trans (Nat.mul_le_mul_left _ (Nat.factorial_le_pow n))
  have q := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h
  rw [logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
      pow2_log, pow2_log, logb_pow] at q
  unfold D
  exact ⟨ha,by linarith⟩

lemma loss_lower (k : ℝ) {a n m : ℕ} (hn : 0 < n) (hm : m ≤ n)
    (hd : (n:ℝ) - m ≤ L n + k)
    (hc : 2 ^ m.choose 2 ≤ 2 * a * n.factorial) :
    0 < a ∧ bits n - n * L n - (k+1)*n ≤ logb 2 a := by
  obtain ⟨ha, h⟩ := log_lower 1 a m n hn (by simpa using hc)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hm
  refine ⟨ha,?_⟩
  unfold bits
  rw [Nat.cast_choose_two]
  rw [Nat.cast_choose_two, Nat.cast_one] at h
  nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ n),
    sq_nonneg ((n:ℝ)-m)]

end EdgeLoss
