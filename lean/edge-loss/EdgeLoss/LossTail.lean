module

public import EdgeLoss.Uniform

@[expose] public section

/-!
# Large losses among boards that admit any loss

The integer in the deep-vertex count and the even integer in the
construction share the same logarithm. Comparing the two roundings
before taking limits preserves part of a bit per vertex.
-/

namespace EdgeLoss
open Real Filter Counting
open scoped goldenRatio Topology

theorem compare_roundings {n k j : ℕ} (hl : 0 ≤ L n)
    (ha : depthOffset k ≤ -20 - (j:ℝ)) :
    ceilingOffset k n + 20 - logb φ (3-φ) + rounding (-logb φ (3-φ)) n ≤ 1/4 - j := by
  let a : ℝ := -logb φ (3-φ)
  have ha' : a ≤ 0 := neg_nonpos.mpr (logb_nonneg one_lt_goldenRatio
    (by linarith [goldenRatio_lt_two]))
  have he : (evenLength a n : ℝ) < L n + 2 := by
    unfold evenLength
    by_cases hx : 0 ≤ (L n + a)/2
    · push_cast
      linarith [Nat.ceil_lt_add_one hx]
    rw [Nat.ceil_eq_zero.mpr (le_of_not_ge hx)]
    push_cast
    linarith
  have h : evenLength a n + 18 + j < ⌈L n - depthOffset k⌉₊ := by
    apply Nat.lt_ceil.mpr
    push_cast
    linarith
  have hh := Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt h)
  push_cast at hh
  unfold a at hh
  unfold rounding ceilingOffset
  linarith

theorem tail_bits_at :
    ∀ᶠ n : ℕ in atTop, ∀ w k j : ℕ, 0 < w → (w:ℝ) ≤ L n / 2 →
      0 < k → k ≤ w → (2*(w-1) < 3*k + 2*(buffer w/2) ∨ 3*(w-1) < 5*k + 3*((buffer w-1)/2)) →
      depthOffset w ≤ -20 - (j:ℝ) →
      0 < ED 1 n ∧ 0 < ED k n ∧
      logb 2 ((ED k n : ℝ) / ED 1 n) ≤ (1/4 - (j:ℝ))*n + (1 + 58*D n^2) := by
  filter_upwards [uniform_phase,uniform_bounds_at,class_bits,scales,eventually_ge_atTop 100]
    with n hp hu hi hs hn
  intro w k j hw hl hk hkw hscale ha
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h₁,h⟩ := hp 1 one_pos (by
    push_cast
    nlinarith [hs.2.2.2.1,sq_nonneg (L n-2)])
  norm_num [parityShift,parityCost] at h
  obtain ⟨h₂,_,h'⟩ := hu w k hw hl hk hkw hscale
  have hh := compare_roundings hs.2.1 ha
  refine ⟨h₁,h₂,?_⟩
  have hb := hi.1
  have hn₀ : (0:ℝ) < n := by positivity
  unfold remainder at h h'
  rw [logb_div (by positivity) (by positivity)] at h h' ⊢
  field_simp at h h' hh
  linarith only [h,h',mul_le_mul_of_nonneg_right hh hn₀.le]

theorem tail_bits :
    ∀ᶠ n : ℕ in atTop, ∀ k j : ℕ, 0 < k → (k:ℝ) ≤ L n / 2 →
      depthOffset k ≤ -20 - (j:ℝ) →
      0 < ED 1 n ∧ 0 < ED k n ∧
      logb 2 ((ED k n : ℝ) / ED 1 n) ≤ (1/4 - (j:ℝ))*n + (1 + 58*D n^2) := by
  filter_upwards [tail_bits_at] with n h
  intro k j hk hl
  exact h k k j hk hl hk le_rfl (by omega)

private lemma small_offset (k : ℕ) (h : 63 ≤ k) (h' : k ≤ 64) :
    depthOffset k ≤ 42 - (k:ℝ) ∧ 9 ≤ buffer k := by
  have hv : (1618:ℝ)/1000 ≤ φ := by nlinarith [one_lt_goldenRatio,goldenRatio_sq]
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hb : buffer k ≤ 9 := by
    apply Nat.ceil_le.mpr
    apply (logb_le_iff_le_rpow one_lt_goldenRatio hk).mpr
    rw [rpow_natCast]
    exact (show (k:ℝ) ≤ 64 by exact_mod_cast h').trans
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hv _))
  have hg : 8 < buffer k := by
    apply Nat.lt_ceil.mpr
    apply (lt_logb_iff_rpow_lt one_lt_goldenRatio hk).mpr
    rw [rpow_natCast]
    have hv' : φ ≤ (162:ℝ)/100 := by nlinarith [goldenRatio_sq,one_lt_goldenRatio]
    exact lt_of_le_of_lt (pow_le_pow_left₀ goldenRatio_pos.le hv' _)
      (lt_of_lt_of_le (by norm_num) (show (63:ℝ) ≤ k by exact_mod_cast h))
  have hp : (((k-1-buffer k:ℕ):ℝ) + φ^2) ≤ 58 := by
    have hm : ((k-1-buffer k:ℕ):ℝ) ≤ 55 := by exact_mod_cast (by omega : k-1-buffer k ≤ 55)
    rw [goldenRatio_sq]
    linarith [goldenRatio_lt_two]
  have hl : logb φ 51000 + logb φ (((k-1-buffer k:ℕ):ℝ) + φ^2) ≤ 31 := by
    rw [← logb_mul (by norm_num) (by positivity)]
    apply (logb_le_iff_le_rpow one_lt_goldenRatio (by positivity)).mpr
    rw [show (31:ℝ) = ((31:ℕ):ℝ) by norm_num,rpow_natCast]
    refine le_trans (b := (51000:ℝ)*58) (by linarith) ?_
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hv _)
  have hu := Nat.cast_le (α := ℝ) |>.mpr hb
  push_cast at hu
  refine ⟨?_,by omega⟩
  unfold depthOffset
  linarith

theorem tail_rate_at {w k j : ℕ} (hw : 0 < w) (hkw : k ≤ w)
    (hscale : (2*(w-1) < 3*k + 2*(buffer w/2) ∨ 3*(w-1) < 5*k + 3*((buffer w-1)/2))) (hk : 0 < k) (ha : depthOffset w ≤ -20 - (j:ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < ED 1 n ∧
      (ED k n : ℝ) / ED 1 n ≤ 2 ^ ((1/4 - (j:ℝ) + ε) * n) := by
  have hl : Tendsto L atTop atTop :=
    (tendsto_logb_atTop one_lt_goldenRatio).comp tendsto_natCast_atTop_atTop
  filter_upwards [tail_bits_at,hl.eventually (eventually_ge_atTop (2*(w:ℝ))),
    (sharp_error.add upper_error).eventually (gt_mem_nhds (by simpa using hε : (0:ℝ)+0 < ε)),
    eventually_gt_atTop 0] with n h hn he hp
  obtain ⟨h₁,h₂,h₃⟩ := h w k j hw (by linarith) hk hkw hscale ha
  refine ⟨h₁,(logb_le_iff_le_rpow (by norm_num) (by positivity)).mp ?_⟩
  change (1 + 10*D n^2)/n + 48*D n^2/n < ε at he
  field_simp at he
  linarith

theorem tail_rate {k j : ℕ} (hk : 0 < k) (ha : depthOffset k ≤ -20 - (j:ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < ED 1 n ∧
      (ED k n : ℝ) / ED 1 n ≤ 2 ^ ((1/4 - (j:ℝ) + ε) * n) :=
  tail_rate_at hk le_rfl (by omega) hk ha hε

/-- Using both plays and four disjoint pairs of layers, the same
exponents hold already at 39 and 40. -/
theorem conditional_paired :
    ∀ᶠ n : ℕ in atTop, 0 < ED 1 n ∧
      (ED 39 n : ℝ) / ED 1 n ≤ 2 ^ (-(n:ℝ)/2) ∧
      (ED 40 n : ℝ) / ED 1 n ≤ 2 ^ (-3*(n:ℝ)/2) := by
  obtain ⟨h₁,g₁⟩ := small_offset 63 le_rfl (by decide)
  obtain ⟨h₂,g₂⟩ := small_offset 64 (by decide) le_rfl
  have a := tail_rate_at (w := 63) (k := 39) (j := 1) (by decide) (by decide)
    (by omega) (by decide) (by norm_num at h₁ ⊢; exact h₁) (show (0:ℝ) < 1/4 by norm_num)
  have b := tail_rate_at (w := 64) (k := 40) (j := 2) (by decide) (by decide)
    (by omega) (by decide) (by norm_num at h₂ ⊢; exact h₂) (show (0:ℝ) < 1/4 by norm_num)
  filter_upwards [a,b] with n ha hb
  refine ⟨ha.1,ha.2.trans_eq ?_,hb.2.trans_eq ?_⟩ <;> congr 1 <;> push_cast <;> ring

/-- Using the cover also on the layer next to the far end. -/
theorem conditional_reserve :
    ∀ᶠ n : ℕ in atTop, 0 < ED 1 n ∧
      (ED 35 n : ℝ) / ED 1 n ≤ 2 ^ (-(n:ℝ)/2) ∧
      (ED 36 n : ℝ) / ED 1 n ≤ 2 ^ (-3*(n:ℝ)/2) := by
  obtain ⟨h₁,g₁⟩ := small_offset 63 le_rfl (by decide)
  obtain ⟨h₂,g₂⟩ := small_offset 64 (by decide) le_rfl
  have a := tail_rate_at (w := 63) (k := 35) (j := 1) (by decide) (by decide)
    (by omega) (by decide) (by norm_num at h₁ ⊢; exact h₁) (show (0:ℝ) < 1/4 by norm_num)
  have b := tail_rate_at (w := 64) (k := 36) (j := 2) (by decide) (by decide)
    (by omega) (by decide) (by norm_num at h₂ ⊢; exact h₂) (show (0:ℝ) < 1/4 by norm_num)
  filter_upwards [a,b] with n ha hb
  refine ⟨ha.1,ha.2.trans_eq ?_,hb.2.trans_eq ?_⟩ <;> congr 1 <;> push_cast <;> ring

/-- Among classes with at least one losing deletion, all but an
exponentially small fraction lose at most 62 pegs on *every*
connectivity-preserving deletion. The cutoff is not claimed sharp. -/
theorem conditional_tail :
    ∀ᶠ n : ℕ in atTop, 0 < ED 1 n ∧
      (ED 63 n : ℝ) / ED 1 n ≤ 2 ^ (-(n:ℝ)/2) ∧
      (ED 64 n : ℝ) / ED 1 n ≤ 2 ^ (-3*(n:ℝ)/2) := by
  have a := tail_rate (k := 63) (j := 1) (by decide)
    (by have h := (small_offset 63 le_rfl (by decide)).1; norm_num at h ⊢; exact h) (show (0:ℝ) < 1/4 by norm_num)
  have b := tail_rate (k := 64) (j := 2) (by decide)
    (by have h := (small_offset 64 (by decide) le_rfl).1; norm_num at h ⊢; exact h) (show (0:ℝ) < 1/4 by norm_num)
  filter_upwards [a,b] with n ha hb
  refine ⟨ha.1,ha.2.trans_eq ?_,hb.2.trans_eq ?_⟩ <;> congr 1 <;> push_cast <;> ring

#print axioms conditional_reserve
#print axioms conditional_paired
#print axioms tail_bits
#print axioms conditional_tail
end EdgeLoss
