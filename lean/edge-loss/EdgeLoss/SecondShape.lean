module

public import EdgeLoss.Profile

@[expose] public section

/-! Phase shifts in the shape count. This file treats the profile of the
ratio, independently of the underlying combinatorial counting estimates. -/

noncomputable section
namespace EdgeLoss.Profile
open Real Set Filter
open scoped goldenRatio Topology

/-- The entropy part, with saturation once the permitted density reaches half. -/
def height (t : ℝ) := binEntropy (min (1/2) (φ ^ t - 1)) / log 2

lemma height_strict (t : ℝ) : height t < 1 ↔ t < cap := by
  unfold height
  rw [div_lt_one (log_pos (by norm_num : (1:ℝ) < 2)), binEntropy_lt_log_two, one_div]
  have h : φ ^ cap = (3:ℝ)/2 := by
    exact rpow_logb goldenRatio_pos one_lt_goldenRatio.ne' (by norm_num)
  constructor
  · intro ht
    by_contra! ge
    have := rpow_le_rpow_of_exponent_le one_lt_goldenRatio.le ge
    rw [h] at this
    exact ht (min_eq_left (by linarith))
  · intro ht
    have := rpow_lt_rpow_of_exponent_lt one_lt_goldenRatio ht
    rw [h] at this
    exact (lt_of_le_of_lt (min_le_right _ _) (by linarith)).ne

/-- All phases including the seam and saturation points. -/
theorem shift_range {d : ℝ} (hd : d ∈ Icc (0:ℝ) 1) :
    range (change d) = Icc (-height d) (height (1-d) - 1) := by
  have he : wave (-d) = wave (1-d) := by
    rw [wave,wave,sub_eq_add_neg, Int.fract_one_add]
  rw [change_range, he, wave_on hd,
    wave_on (x := 1-d) ⟨by linarith [hd.2],by linarith [hd.1]⟩,
    profile_formula,profile_formula]
  unfold height
  congr 1 <;> ring

/-- The exponent stays uniformly between 0 and minus one exactly in this regime. -/
theorem shift_separation {d : ℝ} (hd : d ∈ Icc (0:ℝ) 1) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ t, -1+ε ≤ change d t ∧ change d t ≤ -ε) ↔
      1-cap < d ∧ d < cap := by
  have h := shift_range hd
  constructor
  · rintro ⟨ε,hε,hall⟩
    let t : ℝ := 0
    have ht' : change d t ∈ Icc (-height d) (height (1-d)-1) := h ▸ mem_range_self t
    obtain ⟨s,hs⟩ : -height d ∈ range (change d) := by rw [h]; exact left_mem_Icc.mpr (ht'.1.trans ht'.2)
    obtain ⟨u,hu⟩ : height (1-d)-1 ∈ range (change d) := by rw [h]; exact right_mem_Icc.mpr (ht'.1.trans ht'.2)
    have ha : d < cap := (height_strict _).mp (by linarith [(hall s).1])
    have hb : 1-d < cap := (height_strict _).mp (by linarith [(hall u).2])
    exact ⟨by linarith,ha⟩
  · rintro ⟨ha,hb⟩
    let ε := min (1-height d) (1-height (1-d))
    have he : 0 < ε := lt_min (sub_pos.mpr ((height_strict d).mpr hb))
      (sub_pos.mpr ((height_strict _).mpr (by linarith)))
    refine ⟨ε,he,fun t => ?_⟩
    have ht : change d t ∈ Icc (-height d) (height (1-d)-1) := h ▸ mem_range_self t
    have h₁ : ε ≤ 1-height d := min_le_left _ _
    have h₂ : ε ≤ 1-height (1-d) := min_le_right _ _
    constructor <;> linarith [ht.1,ht.2]

/-- Shift from two arms to three arms. -/
def tripleShift := 2 - logb φ 2

lemma triple_powers : φ ^ tripleShift = φ^2/2 ∧ φ ^ (1-tripleShift) = 2/φ := by
  have hh := rpow_logb goldenRatio_pos one_lt_goldenRatio.ne' (show (0:ℝ) < 2 by norm_num)
  constructor
  · rw [tripleShift,rpow_sub goldenRatio_pos,hh,rpow_two]
  · rw [tripleShift,show (1:ℝ)-(2-logb φ 2) = logb φ 2-1 by ring,
      rpow_sub goldenRatio_pos,hh,rpow_one]

theorem triple_interior : 1-cap < tripleShift ∧ tripleShift < cap := by
  have h : φ ^ cap = (3:ℝ)/2 := by
    exact rpow_logb goldenRatio_pos one_lt_goldenRatio.ne' (by norm_num)
  have hp : (3:ℝ)/2 < φ := by nlinarith [one_lt_goldenRatio,goldenRatio_sq]
  have hl : φ < 2 := by nlinarith [goldenRatio_sq]
  constructor
  · have hr : φ ^ (1-tripleShift) < φ ^ cap := by
      rw [triple_powers.2,h,div_lt_iff₀ goldenRatio_pos]
      linarith
    have := (rpow_lt_rpow_left_iff one_lt_goldenRatio).mp hr
    linarith
  · apply (rpow_lt_rpow_left_iff one_lt_goldenRatio).mp
    rw [triple_powers.1,h,goldenRatio_sq]
    linarith

lemma triple_unit : tripleShift ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith [triple_interior.1,cap_range.2],by linarith [triple_interior.2,cap_range.2]⟩

theorem triple_gap :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t, -1+ε ≤ change tripleShift t ∧ change tripleShift t ≤ -ε :=
  (shift_separation triple_unit).mpr triple_interior

theorem triple_range :
    range (change tripleShift) =
      Icc (-(binEntropy ((φ-1)/2) / log 2)) (binEntropy (2/φ-1) / log 2 - 1) := by
  have hp : (3:ℝ)/2 < φ := by nlinarith [one_lt_goldenRatio,goldenRatio_sq]
  have hl : φ < 2 := by nlinarith [goldenRatio_sq]
  have ha : 2/φ-1 ≤ (1:ℝ)/2 := by
    rw [sub_le_iff_le_add,div_le_iff₀ goldenRatio_pos]
    linarith
  rw [shift_range triple_unit,height,height,triple_powers.1,triple_powers.2,
    goldenRatio_sq,show (φ+1)/2-1=(φ-1)/2 by ring,
    min_eq_right (by linarith : (φ-1)/2 ≤ 1/2),min_eq_right ha]

/-- Transfer to the normalized log count. The counting asymptotic
itself is a hypothesis, not part of the formalization. -/
theorem triple_limits {u : ℕ → ℝ} {a : ℝ} (h : Approx u a tripleShift) (z : ℝ) :
    (∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧ Tendsto (u ∘ s) atTop (𝓝 z)) ↔
      z ∈ Icc (-(binEntropy ((φ-1)/2) / log 2)) (binEntropy (2/φ-1) / log 2 - 1) := by
  rw [limits h, ← change_range, triple_range]

end EdgeLoss.Profile
