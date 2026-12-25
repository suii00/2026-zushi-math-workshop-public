module

public import EdgeLoss.Scale

@[expose] public section

/-! The weighted layer estimate for the loss exponent. The graph
construction supplies a budget in each layer prior to the cut. -/

noncomputable section

namespace EdgeLoss.Slope
open Real Filter Set
open scoped goldenRatio Topology

/-- Numbers of free fills, double removals and local transfers in a
component are denoted by c, u, l. Its initial weight is w. -/
theorem outside_credit {c u l w n a d g ρ : ℝ} (hc : 0 ≤ c) (hl : 0 ≤ l)
    (cost : φ * u ≤ w + c) (balance : g = a - d + c - u + l)
    (rate : d ≤ ρ * n) : a - ρ * n - w / φ ≤ g := by
  rw [sub_le_comm, le_div_iff₀ goldenRatio_pos]
  have hx := mul_nonneg (sub_nonneg.mpr one_lt_goldenRatio.le) hc
  have hy := mul_nonneg goldenRatio_pos.le hl
  have hz := mul_le_mul_of_nonneg_right rate goldenRatio_pos.le
  rw [balance]
  linarith

/-- The layer size v, the size s of the tail, and its discounted
weight w. There is at least one vertex per layer before i. -/
structure Layers (i : ℕ) (v s w : ℕ → ℝ) : Prop where
  positive : ∀ j < i, 1 ≤ v j
  weight : ∀ j < i, v j ≤ w j ∧ w j ≤ s j
  size_step : ∀ j, j + 1 < i → s j = v j + s (j+1)
  weight_step : ∀ j, j + 1 < i → w j = v j + (φ - 1) * w (j+1)

private lemma phi_est : 1 + 6 * φ ≤ 30 * (2 - φ) := by
  nlinarith [one_lt_goldenRatio, goldenRatio_sq, sq_nonneg (φ - 8/5)]

private lemma contract {p x v w : ℝ}
    (hv : v ≤ w) (hw : 0 ≤ w)
    (budget : p - x ≤ 6 * (v + (φ-1) * w)) :
    p - x + (φ - 1) * w ≤ 29/30 * (p - x + w) := by
  linarith [mul_le_mul_of_nonneg_right phi_est hw]

variable {i : ℕ} {v s w : ℕ → ℝ} {p : ℝ}
    (layers : Layers i v s w)
    (budget : ∀ j < i, p - s j ≤ 6 * (v j + (φ - 1) * w j))

include layers budget in
private lemma shrink (a t : ℕ) (ht : a + t < i) :
    p - s a + w a ≤ (29/30 : ℝ)^t * p := by
  induction t generalizing a with
  | zero =>
    rw [pow_zero, one_mul]
    linarith [(layers.weight a ht).2]
  | succ t ih =>
    have h : a + 1 < i := by omega
    have hw := (layers.weight _ h).1
    have hh := contract hw (le_trans (by norm_num) ((layers.positive _ h).trans hw))
      (budget _ h)
    rw [layers.size_step a h, layers.weight_step a h, pow_succ']
    have step := mul_le_mul_of_nonneg_left (ih (a+1) (by omega))
      (by norm_num : (0:ℝ) ≤ 29/30)
    linarith

include layers budget in
/-- A geometric number of steps suffices to bound the loss of length.
The cut may be just beyond the last layer. -/
theorem layer_bound (hp : p ≤ s 0) (t : ℕ) (ht : (29/30 : ℝ)^t * p ≤ 1) :
    p + i ≤ s 0 + t + 2 := by
  by_cases hi : i ≤ t
  · have : (i:ℝ) ≤ t := by exact_mod_cast hi
    linarith
  let a := i - 1 - t
  have he : i = a + t + 1 := by unfold a; omega
  have ha : a < i := by omega
  have hpos := (layers.positive _ ha).trans (layers.weight _ ha).1
  have hs := (shrink layers budget a t (by omega)).trans ht
  have head : ∀ j < i, (j:ℝ) + s j ≤ s 0 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h : j < i := by omega
      have hstep := layers.size_step j hj
      push_cast
      linarith [ih h, layers.positive _ h]
  have hcast : (i:ℝ) = (a:ℝ) + (t:ℝ) + 1 := by exact_mod_cast he
  linarith [head a ha]

/-- The upper comparisons may use a different constant for each
finite component, and no component attaining the infimum is needed. -/
theorem slope_limit (ratios : Set ℝ) (h : ratios.Nonempty)
    (cost : ℕ → ℝ) (C : ℝ)
    (lower : ∀ᶠ k : ℕ in atTop,
      k * sInf ratios ≤ cost k + C * (Real.log k + 1))
    (upper : ∀ r ∈ ratios, ∃ B : ℝ, ∀ᶠ k : ℕ in atTop, cost k ≤ k * r + B) :
    Tendsto (fun k : ℕ => cost k / k) atTop (𝓝 (sInf ratios)) := by
  have hz (x : ℝ) : Tendsto (fun k : ℕ => x / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop x
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hsmall : Tendsto (fun k : ℕ => Real.log k / (k:ℝ)) atTop (𝓝 0) := by
      have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
      simpa [Function.comp_def] using hl.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hs : Tendsto (fun k : ℕ => C * (Real.log k / (k:ℝ) + 1 / (k:ℝ)))
        atTop (𝓝 0) := by simpa using (hsmall.add (hz 1)).const_mul C
    filter_upwards [lower, hs.eventually (gt_mem_nhds (sub_pos.mpr ha)),
      eventually_gt_atTop 0] with k hlo hsm hk
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    rw [← add_div, ← mul_div_assoc, div_lt_iff₀ hk'] at hsm
    rw [lt_div_iff₀ hk']
    linarith
  · intro a ha
    obtain ⟨r,hr,hr'⟩ := exists_lt_of_csInf_lt h ha
    obtain ⟨B,hb⟩ := upper r hr
    filter_upwards [hb, (hz B).eventually (gt_mem_nhds (sub_pos.mpr hr')),
      eventually_gt_atTop 0] with k hhi hsm hk
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    rw [div_lt_iff₀ hk'] at hsm ⊢
    linarith

end EdgeLoss.Slope
