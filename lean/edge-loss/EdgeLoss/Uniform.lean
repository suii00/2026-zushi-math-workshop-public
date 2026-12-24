module

public import EdgeLoss.Offset
public import EdgeLoss.ThinCount
public import EdgeLoss.UniformLower

@[expose] public section

/-!
# Two-sided bounds on the remainder, uniform in the loss

The two envelopes have different roundings. The lower envelope comes
from a construction, the upper from a necessary number of deep vertices.
No equality between either envelope and the remainder is asserted.
-/

namespace EdgeLoss
open Real Filter Counting
open scoped goldenRatio Topology

theorem uniform_bounds_at :
    ∀ᶠ n : ℕ in atTop, ∀ w k : ℕ, 0 < w → (w:ℝ) ≤ L n / 2 →
      0 < k → k ≤ w → (2*(w-1) < 3*k + 2*(buffer w/2) ∨ 3*(w-1) < 5*k + 3*((buffer w-1)/2)) →
      0 < ED k n ∧
      -(9*(k:ℝ)+13) - (1 + 10*D n^2)/n ≤ remainder k n ∧
      remainder k n ≤ ceilingOffset w n + 48*D n^2/n := by
  filter_upwards [uniform_lower, loss_window_at, thin_explicit, class_bits, eventually_gt_atTop 0]
    with n hl hw hc hi hn
  intro w k hw₁ hwl hk hkw hscale
  have hkl : (k:ℝ) ≤ L n / 2 := (Nat.cast_le.mpr hkw).trans hwl
  obtain ⟨hp,hr⟩ := hl k hk (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have ha : -L n ≤ ceilingOffset w n := by
    linarith [(ceiling_bounds hw₁ hwl).1,Nat.cast_nonneg (α := ℝ) k]
  have he := hc (ceilingOffset w n) ha (exceptions k n) (by
    rintro c ⟨G,hG,h⟩
    exact ⟨G,hG,hw w hw₁ hwl k hk hscale G h⟩)
  have hbits := (logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr hp)).mpr he
  have h₀ := hi.1
  refine ⟨hp,hr,?_⟩
  unfold remainder
  rw [logb_div (by positivity) (by positivity)]
  field_simp
  linarith only [hbits]

theorem uniform_bounds :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ) ≤ L n / 2 →
      0 < ED k n ∧
      -(9*(k:ℝ)+13) - (1 + 10*D n^2)/n ≤ remainder k n ∧
      remainder k n ≤ ceilingOffset k n + 48*D n^2/n := by
  filter_upwards [uniform_bounds_at] with n h
  intro k hk hl
  exact h k k hk hl hk le_rfl (by omega)

theorem upper_error : Tendsto (fun n : ℕ => 48*D n^2/n) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (by intro; positivity)) _ (show
      Tendsto (fun n : ℕ => 5 * ((1+10*D n^2)/n)) atTop (𝓝 0) by
        simpa using sharp_error.const_mul 5)
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp
  nlinarith [sq_nonneg (D n)]

private theorem ceil_gain (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, ceilingOffset k n ≤ depthOffset k - 7/4 + ε := by
  rw [frequently_atTop]
  intro B
  obtain ⟨n,hB,_,hn⟩ := frequently_atTop.mp (rounding_jump (-depthOffset k) he) B
  refine ⟨n+1,by omega,?_⟩
  let x := L (n+1) - depthOffset k
  have h : 2*⌈x/2⌉₊ ≤ ⌈x⌉₊ + 1 := by
    have hv : ⌈x/2⌉₊ ≤ (⌈x⌉₊+1)/2 := by
      apply Nat.ceil_le.mpr
      have hu : ⌈x⌉₊ ≤ 2*((⌈x⌉₊+1)/2) := by omega
      have ht := Nat.cast_le (α := ℝ) |>.mpr hu
      rw [Nat.cast_mul,Nat.cast_ofNat] at ht
      linarith [Nat.le_ceil x]
    omega
  have hh := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_add,Nat.cast_one] at hh
  unfold x at hh
  unfold rounding evenLength at hn
  rw [← sub_eq_add_neg] at hn
  unfold ceilingOffset
  linarith

theorem upper_limits {k : ℕ} (hk : 0 < k) :
    liminf (remainder k) atTop ≤ depthOffset k - 7/4 ∧
    limsup (remainder k) atTop ≤ depthOffset k - 3/4 := by
  have hb : IsBoundedUnder (· ≥ ·) atTop (remainder k) :=
    ⟨_,eventually_map.mpr (phase_parity hk one_pos).1⟩
  have hl : Tendsto L atTop atTop :=
    (tendsto_logb_atTop one_lt_goldenRatio).comp tendsto_natCast_atTop_atTop
  have hh : ∀ᶠ n : ℕ in atTop, remainder k n ≤ ceilingOffset k n + 48*D n^2/n ∧
      ceilingOffset k n ≤ depthOffset k - 3/4 := by
    filter_upwards [uniform_bounds, hl.eventually (eventually_ge_atTop (2*(k:ℝ)))] with n h hn
    exact ⟨(h k hk (by linarith)).2.2,(ceiling_bounds hk (by linarith : (k:ℝ) ≤ L n/2)).2⟩
  constructor <;> apply le_of_forall_pos_le_add <;> intro ε he
  · refine liminf_le_of_frequently_le ?_ hb
    apply ((ceil_gain k (half_pos he)).and_eventually
      (hh.and (upper_error.eventually (gt_mem_nhds (half_pos he))))).mono
    rintro n ⟨h,⟨hu,_⟩,he'⟩
    linarith
  · refine limsup_le_of_le hb.isCoboundedUnder_le ?_
    filter_upwards [hh,upper_error.eventually (gt_mem_nhds he)] with n h hu
    linarith [h.1,h.2]

/-- The additive term beyond −k grows at most logarithmically. -/
theorem smooth_bound {k : ℕ} (hk : 0 < k) :
    depthOffset k - 3/4 ≤ logb φ 51000 + 17/4 + 2*L k - k := by
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (((k-1:ℕ):ℝ) + φ^2) ≤ (k:ℝ)*φ^2 := by
    rw [Nat.cast_sub hk,Nat.cast_one,goldenRatio_sq]
    nlinarith [goldenRatio_pos]
  have h' : ((k-1-buffer k:ℕ):ℝ) + φ^2 ≤ (k:ℝ)*φ^2 :=
    (add_le_add_left (Nat.cast_le.mpr (Nat.sub_le (k-1) (buffer k))) _).trans hk'
  have h := logb_le_logb_of_le one_lt_goldenRatio (by positivity) h'
  rw [logb_mul (by positivity) (by positivity),logb_pow,
    logb_self_eq_one one_lt_goldenRatio] at h
  have hb := (buffer_bound hk).2
  unfold L at hb
  unfold depthOffset L
  push_cast at h
  linarith

/-- Count the complement of the independent set from the penultimate
layer onwards. Credit every other layer in the remaining strip. -/
theorem reserve_upper :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ) ≤ L n / 6 →
      remainder k n ≤ logb φ 51000 + 45/4 + 3/2 * L k - 5/3 * k + 48*D n^2/n := by
  filter_upwards [uniform_bounds_at] with n h
  intro k hk hl
  let w := (5*k+2)/3 + (buffer k-1)/2
  have hkw : k ≤ w := by unfold w; omega
  have hw : 0 < w := lt_of_lt_of_le hk hkw
  have hlog : L k ≤ L w := logb_le_logb_of_le one_lt_goldenRatio
    (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr hkw)
  have hb : buffer k ≤ buffer w := Nat.ceil_mono hlog
  have sc : 3*(w-1) < 5*k + 3*((buffer w-1)/2) := by unfold w at hb ⊢; omega
  have bnd : buffer k ≤ 2*k := by
    apply Nat.ceil_le.mpr
    apply (logb_le_iff_le_rpow one_lt_goldenRatio (Nat.cast_pos.mpr hk)).mpr
    rw [rpow_natCast,pow_mul]
    have hp : (2:ℝ) ≤ φ^2 := by linarith [goldenRatio_sq,one_lt_goldenRatio]
    exact le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le : (k:ℝ) ≤ 2^k)
      (pow_le_pow_left₀ (by norm_num) hp _)
  have h₁ : (w:ℝ) ≤ 3*k := by exact_mod_cast (show w ≤ 3*k by unfold w; omega)
  have h₂ : (10:ℝ)*k + 3*buffer k ≤ 6*w+6 := by
    exact_mod_cast (show 10*k + 3*buffer k ≤ 6*w+6 by unfold w; omega)
  have h₃ : L k ≤ (buffer k:ℝ) := Nat.le_ceil _
  have h₄ : L w ≤ L k + 3 := by
    have hφ : (3:ℝ) ≤ φ^3 := by
      rw [pow_succ,goldenRatio_sq]
      nlinarith [goldenRatio_sq,one_lt_goldenRatio]
    have hp : (w:ℝ) ≤ k*φ^3 := h₁.trans (by
      rw [mul_comm (3:ℝ)]
      exact mul_le_mul_of_nonneg_left hφ (by positivity))
    have h' := logb_le_logb_of_le one_lt_goldenRatio (Nat.cast_pos.mpr hw) hp
    rw [logb_mul (by positivity) (by positivity),logb_pow,logb_self_eq_one one_lt_goldenRatio] at h'
    simpa [L] using h'
  have wl : (w:ℝ) ≤ L n / 2 := by linarith
  refine (h w k hw wl hk hkw (.inr sc)).2.2.trans ?_
  linarith only [(ceiling_bounds hw wl).2,smooth_bound hw,h₂,h₃,h₄]

#print axioms reserve_upper
#print axioms uniform_bounds_at
#print axioms uniform_bounds
#print axioms upper_limits
#print axioms smooth_bound
end EdgeLoss
