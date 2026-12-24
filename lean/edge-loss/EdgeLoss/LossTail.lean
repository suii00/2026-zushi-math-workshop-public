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
    (ha : depthOffset k ≤ -22 - (j:ℝ)) :
    ceilingOffset k n + 22 + rounding 2 n ≤ 1/4 - j := by
  have hr := Nat.ceil_lt_add_one (show 0 ≤ (L n + 2)/2 by linarith)
  have he : (evenLength 2 n : ℝ) < L n + 4 := by
    unfold evenLength; push_cast; linarith
  have h : evenLength 2 n + 18 + j < ⌈L n - depthOffset k⌉₊ := by
    apply Nat.lt_ceil.mpr
    push_cast
    linarith
  have hh := Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt h)
  push_cast at hh
  unfold rounding ceilingOffset
  linarith

theorem tail_bits :
    ∀ᶠ n : ℕ in atTop, ∀ k j : ℕ, 0 < k → (k:ℝ) ≤ L n / 2 →
      depthOffset k ≤ -22 - (j:ℝ) →
      0 < ED 1 n ∧ 0 < ED k n ∧
      logb 2 ((ED k n : ℝ) / ED 1 n) ≤ (1/4 - (j:ℝ))*n + (1 + 58*D n^2) := by
  filter_upwards [uniform_phase,uniform_bounds,class_bits,scales,eventually_ge_atTop 100]
    with n hp hu hi hs hn
  intro k j hk hl ha
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h₁,h⟩ := hp 1 one_pos (by
    push_cast
    nlinarith [hs.2.2.2.1,sq_nonneg (L n-2)])
  norm_num [parityShift,parityCost,odd_one] at h
  obtain ⟨h₂,_,h'⟩ := hu k hk hl
  have hh := compare_roundings hs.2.1 ha
  refine ⟨h₁,h₂,?_⟩
  have hb := hi.1
  have hn₀ : (0:ℝ) < n := by positivity
  unfold remainder at h h'
  rw [logb_div (by positivity) (by positivity)] at h h' ⊢
  field_simp at h h'
  linarith only [h,h',mul_le_mul_of_nonneg_right hh hn₀.le]

private lemma constants :
    logb φ 100000 ≤ 24 ∧ logb φ 70 ≤ 9 := by
  have hv : (161:ℝ)/100 ≤ φ := by nlinarith [one_lt_goldenRatio,goldenRatio_sq]
  constructor
  · apply (logb_le_iff_le_rpow one_lt_goldenRatio (by norm_num)).mpr
    rw [show (24:ℝ) = ((24:ℕ):ℝ) by norm_num,rpow_natCast]
    have hv' : (1618:ℝ)/1000 ≤ φ := by nlinarith [one_lt_goldenRatio,goldenRatio_sq]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hv' _)
  · apply (logb_le_iff_le_rpow one_lt_goldenRatio (by norm_num)).mpr
    rw [show (9:ℝ) = ((9:ℕ):ℝ) by norm_num,rpow_natCast]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hv _)

theorem tail_rate {k j : ℕ} (hk : 0 < k) (ha : depthOffset k ≤ -22 - (j:ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < ED 1 n ∧
      (ED k n : ℝ) / ED 1 n ≤ 2 ^ ((1/4 - (j:ℝ) + ε) * n) := by
  have hl : Tendsto L atTop atTop :=
    (tendsto_logb_atTop one_lt_goldenRatio).comp tendsto_natCast_atTop_atTop
  filter_upwards [tail_bits,hl.eventually (eventually_ge_atTop (2*(k:ℝ))),
    (sharp_error.add upper_error).eventually (gt_mem_nhds (by simpa using hε : (0:ℝ)+0 < ε)),
    eventually_gt_atTop 0] with n h hn he hp
  obtain ⟨h₁,h₂,h₃⟩ := h k j hk (by linarith) ha
  refine ⟨h₁,(logb_le_iff_le_rpow (by norm_num) (by positivity)).mp ?_⟩
  change (1 + 10*D n^2)/n + 48*D n^2/n < ε at he
  field_simp at he
  linarith

/-- Among classes with at least one losing deletion, all but an
exponentially small fraction lose at most 66 pegs on *every*
connectivity-preserving deletion. The cutoff is not claimed sharp. -/
theorem conditional_tail :
    ∀ᶠ n : ℕ in atTop, 0 < ED 1 n ∧
      (ED 67 n : ℝ) / ED 1 n ≤ 2 ^ (-(n:ℝ)/2) ∧
      (ED 68 n : ℝ) / ED 1 n ≤ 2 ^ (-3*(n:ℝ)/2) := by
  have bd (k : ℕ) (h : 67 ≤ k) (h' : k ≤ 68) : depthOffset k ≤ 44 - (k:ℝ) := by
    have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hb : buffer k ≤ 9 := by
      apply Nat.ceil_le.mpr
      push_cast
      exact (logb_le_logb_of_le one_lt_goldenRatio hk
        (by exact_mod_cast (by omega : k ≤ 70))).trans constants.2
    have hp : (((k-1:ℕ):ℝ) + φ^2) ≤ 70 := by
      have hm : ((k-1:ℕ):ℝ) ≤ 67 := by exact_mod_cast (by omega : k-1 ≤ 67)
      rw [goldenRatio_sq]
      linarith [goldenRatio_lt_two]
    have hl := (logb_le_logb_of_le one_lt_goldenRatio (by positivity) hp).trans constants.2
    unfold depthOffset
    have hu := Nat.cast_le (α := ℝ) |>.mpr hb
    push_cast at hu
    linarith [constants.1]
  have a := tail_rate (k := 67) (j := 1) (by decide)
    (by have h := bd 67 le_rfl (by decide); norm_num at h ⊢; exact h) (show (0:ℝ) < 1/4 by norm_num)
  have b := tail_rate (k := 68) (j := 2) (by decide)
    (by have h := bd 68 (by decide) le_rfl; norm_num at h ⊢; exact h) (show (0:ℝ) < 1/4 by norm_num)
  filter_upwards [a,b] with n ha hb
  refine ⟨ha.1,ha.2.trans_eq ?_,hb.2.trans_eq ?_⟩ <;> congr 1 <;> push_cast <;> ring

#print axioms tail_bits
#print axioms conditional_tail
end EdgeLoss
