module

public import EdgeLoss.Main

@[expose] public section

/-! ## Counting overhead below the linear scale

Use more distinguished vertices than in `core_upper` and keep the
factorial from the multiset code. At least m² row names make the cost
of repetitions bounded, leaving only the cost of distinguishing d points.
-/

namespace EdgeLoss

open Real Filter Counting

private lemma inflate {m : ℕ} {x : ℝ} (hx : 0 < x) (hm : (m : ℝ)^2 ≤ x) :
    (x + m)^m ≤ x^m * 2^2 := by
  have step : x + m ≤ x * exp (m / x) := by
    calc
      _ = x * (m / x + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) hx.le
  have small : (m : ℝ) * (m / x) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hx, one_mul, ← sq]
    exact hm
  refine (pow_le_pow_left₀ (by positivity) step m).trans ?_
  rw [mul_pow, ← exp_natCast_mul]
  exact mul_le_mul_of_nonneg_left
    ((exp_le_exp.mpr small).trans (by linarith [exp_one_lt_d9])) (by positivity)

/-- At most d log₂ n + 2 bits beyond the labelled count divided by n!. -/
theorem distinguished_bits {n d m : ℕ} (hn : 0 < n) (hs : n = d + m)
    (hm : m^2 ≤ 2^d) (hi : 0 < i n) :
    logb 2 (i n) + logb 2 n.factorial ≤ (n.choose 2 : ℝ) + d * D n + 2 := by
  have hf : n.factorial ≤ m.factorial * n^d := by
    rw [← Nat.factorial_mul_descFactorial (by omega : d ≤ n), show n - d = m by omega]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n d)
  have hu : i n ≤ 2^d.choose 2 * (2^m.choose 2 * (2^d+m-1).choose m) := by
    rw [hs]
    exact upper_choose _ _
  have hc : m.factorial * (2^d+m-1).choose m ≤ (2^d + m)^m := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ 1) m)
  have hnat : i n * n.factorial ≤
      2^d.choose 2 * (2^m.choose 2 * (2^d + m)^m) * n^d := by
    refine (Nat.mul_le_mul hu hf).trans ?_
    rw [← mul_assoc, mul_assoc (2^d.choose 2), mul_assoc (2^m.choose 2), mul_comm _ m.factorial]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc))
  have hreal : (i n : ℝ) * n.factorial ≤
      2^d.choose 2 * (2^m.choose 2 * (((2 : ℝ)^d)^m * 2^2)) * (n : ℝ)^d := by
    have hh : (i n : ℝ) * n.factorial ≤
        2^d.choose 2 * (2^m.choose 2 * ((2:ℝ)^d + m)^m) * (n : ℝ)^d := by
      exact_mod_cast hnat
    have hin := inflate (x := (2:ℝ)^d) (m := m) (by positivity) (by exact_mod_cast hm)
    apply hh.trans
    gcongr
  have fn := Nat.factorial_pos n
  have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hreal
  rw [logb_mul (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
      pow2_log, pow2_log, logb_pow _ _ m, pow2_log, pow2_log, logb_pow] at h
  refine h.trans (le_of_eq ?_)
  unfold D
  rw [hs]
  simp only [Nat.cast_choose_two, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem sharp_count : ∀ᶠ n : ℕ in atTop, Real.logb 2 (Counting.i n) +
    Real.logb 2 n.factorial ≤ (n.choose 2 : ℝ) + 10 * (D n)^2 := by
  filter_upwards [scales, class_bits] with n hs hi
  obtain ⟨hn,_,_,_,hd,_⟩ := hs
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : 1 ≤ D n := by
    rw [← logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  let d := 2 * (Nat.log 2 n + 1)
  have hsize : (d : ℝ) ≤ 2 * (D n + 1) := by
    unfold d
    push_cast
    linarith [(digit_bounds n (by omega)).1]
  have hdn : d ≤ n := by
    exact_mod_cast (show (d : ℝ) ≤ n by nlinarith [sq_nonneg (D n - 2)])
  obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le hdn
  have hm : m^2 ≤ 2^d := by
    unfold d
    rw [mul_comm 2, pow_mul]
    exact Nat.pow_le_pow_left ((show m ≤ n by omega).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le) 2
  apply (distinguished_bits (by omega) he hm hi.1).trans
  nlinarith [mul_le_mul_of_nonneg_right hsize (by linarith : 0 ≤ D n)]

open scoped Topology

theorem sharp_error :
    Tendsto (fun n : ℕ => (1 + 10 * (D n)^2) / (n : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => log (n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, rpow_one, rpow_ofNat] using
      (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := tendsto_one_div_atTop_nhds_zero_nat.add (h.const_mul (10 / (log 2)^2))
  simp only [mul_zero, add_zero] at hh
  apply hh.congr
  intro n
  unfold D Real.logb
  ring

/-- The bounded remainder after removing the golden-ratio term. -/
noncomputable def remainder (k n : ℕ) : ℝ :=
  logb 2 ((ED k n : ℝ) / Counting.i n) / n + L n

/-- A construction over at least half the labelled N-vertex cores
costs at most n − N in the normalized remainder, up to a vanishing error. -/
theorem remainder_lower : ∀ᶠ n : ℕ in atTop, ∀ (k N : ℕ), N ≤ n →
    2^N.choose 2 ≤ 2 * ED k n * n.factorial →
    L n - (n - (N:ℝ)) - (1 + 10 * D n ^ 2) / n ≤ remainder k n := by
  filter_upwards [sharp_count, class_bits, eventually_gt_atTop 0] with n h hi hn
  intro k N hN hc
  have hi' := hi.1
  have he := (log_lower 1 (ED k n) N n hn (by simpa using hc)).1
  have hf := Nat.factorial_pos n
  have hl : (2 : ℝ)^N.choose 2 ≤ 2 * (ED k n : ℝ) * n.factorial := by
    exact_mod_cast hc
  have hr := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hl
  rw [pow2_log, logb_mul (by positivity) (by positivity),
    logb_mul (by positivity) (by positivity), logb_self_eq_one (by norm_num)] at hr
  have hn' : (0 : ℝ) < n := by positivity
  have hN' : (N : ℝ) ≤ n := by exact_mod_cast hN
  rw [Nat.cast_choose_two] at h hr
  unfold remainder
  rw [logb_div (by positivity) (by positivity)]
  field_simp
  nlinarith only [h, hr, hN', sq_nonneg ((n:ℝ) - N)]

#print axioms remainder_lower
#print axioms sharp_error
#print axioms sharp_count

end EdgeLoss
