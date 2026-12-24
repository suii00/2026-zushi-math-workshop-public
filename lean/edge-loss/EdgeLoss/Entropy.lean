module

public import EdgeLoss.Scale
public import EdgeLoss.Counting

@[expose] public section

noncomputable section
namespace EdgeLoss
open Real Filter Counting
open scoped goldenRatio

/-- Floor on the binary logarithm costs at most one bit per vertex.
    This works simultaneously for all exteriors of size ≤ 2L. -/
theorem core_upper : ∀ᶠ n : ℕ in atTop, ∀ m t : ℕ, n = m+t → (t:ℝ) ≤ 2 * L n →
    0 < i m ∧ logb 2 (i m) ≤ bits n - (n:ℝ)*t + 10*n := by
  filter_upwards [scales] with n h
  obtain ⟨h16, hL, hD, hL2, hD2, hsum⟩ := h
  have hn : 0 < n := by omega
  let d := Nat.log 2 n
  obtain ⟨hd, hd'⟩ := digit_bounds n hn
  change (d:ℝ) ≤ _ at hd
  change _ ≤ (d:ℝ)+1 at hd'
  intro m t he ht
  have het : (n:ℝ) = m + (t:ℝ) := by exact_mod_cast he
  have hdm : d ≤ m := by exact_mod_cast (show (d:ℝ) ≤ m by linarith)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hdm
  have hr' : (m:ℝ) = d + (r:ℝ) := by exact_mod_cast hr
  have hpow : ((2^d : ℕ):ℝ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hpos : 0 < i m := by
    have q := lower m
    by_contra! hh
    rw [show i m = 0 by omega, zero_mul] at q
    exact (not_le.mpr (by positivity)) q
  have hcode : i m ≤ 2 ^ (d.choose 2 + r.choose 2 + 2^d + r) := by rw [hr]; exact upper d r
  have hcode' : (i m:ℝ) ≤ (2:ℝ) ^ (d.choose 2 + r.choose 2 + 2^d + r) := by
    exact_mod_cast hcode
  refine ⟨hpos, (logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hpos) hcode').trans ?_⟩
  rw [pow2_log]
  unfold bits
  simp only [Nat.cast_add, Nat.cast_choose_two]
  have hs : (d:ℝ)^2 ≤ n := (pow_le_pow_left₀ (by positivity) hd 2).trans hD2
  have ht2 : (t:ℝ)^2 ≤ 4*n := by
    have := pow_le_pow_left₀ (by positivity) ht 2
    nlinarith
  have hn' : (t:ℝ) + d ≤ n := by linarith
  have hrem : (r:ℝ) = n - (t:ℝ) - d := by linarith
  have hrd : (r:ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) d]
  rw [hrem] at hrd ⊢
  nlinarith only [ht2, hs, hpow, hrd, hn', sq_nonneg ((t:ℝ)-d),
    mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α := ℝ) n)]

/-- The number of isomorphism classes to within a linear error in the exponent. -/
theorem class_bits : ∀ᶠ n : ℕ in atTop, 0 < i n ∧
    bits n ≤ logb 2 (i n) ∧ logb 2 (i n) ≤ bits n + 10*n := by
  filter_upwards [scales, core_upper] with n h hcore
  obtain ⟨hn,hL,_⟩ := h
  obtain ⟨hp,hb⟩ := log_lower 0 (i n) n n (by omega) (by simpa using lower n)
  have q := (hcore n 0 rfl (by simp; linarith)).2
  exact ⟨hp,by simpa [bits] using hb,by simpa using q⟩

/-- Code size, including an allowance for the restored edge. -/
def coverSize (n s u : ℕ) :=
  i (n - (s+u)) * 2 ^ ((s+u).choose 2 + (n/4)*u + 2*n)

theorem cover_log : ∀ᶠ n : ℕ in atTop, ∀ s u : ℕ, (s:ℝ)+u ≤ 2 * L n →
    0 < coverSize n s u ∧
    logb 2 (coverSize n s u) ≤ bits n - n*((s:ℝ)+3/4*u) + 14*n := by
  filter_upwards [scales,core_upper] with n h hc
  obtain ⟨_,_,hd,hL2,_,hsum⟩ := h
  intro s u ht
  have ht' : ((s+u:ℕ):ℝ) ≤ 2*L n := by push_cast; exact ht
  have htn : s+u ≤ n := by exact_mod_cast (show ((s+u:ℕ):ℝ) ≤ n by linarith)
  obtain ⟨hi, hb⟩ := hc (n-(s+u)) (s+u) (by omega) ht'
  unfold coverSize
  refine ⟨by positivity, ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, logb_mul (by positivity) (by positivity), pow2_log]
  have hdiv : ((n/4:ℕ):ℝ) * 4 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 4
  have hs : ((s:ℝ)+u)^2 ≤ 4*n := by
    have := pow_le_pow_left₀ (by positivity) ht 2
    nlinarith
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_choose_two, Nat.cast_ofNat] at hb ⊢
  nlinarith only [hb, hs, Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) u,
    mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg (α := ℝ) u)]

end EdgeLoss
