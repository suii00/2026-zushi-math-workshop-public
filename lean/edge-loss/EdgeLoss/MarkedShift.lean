module

public import Mathlib

@[expose] public section

/-!
# The finite shift of a fair binomial distribution

Moving the threshold by h and adding w trials have a combined first order
coefficient h + w / 2. The explicit error uses only unimodality and Pascal's
identity. This result does not assume any random-graph estimates.
-/

namespace EdgeLoss.MarkedShift

open Finset

noncomputable def mass (m k : ℕ) : ℝ := (m.choose k : ℝ) / 2 ^ m

noncomputable def cdf (m d : ℕ) : ℝ := ∑ k ∈ range (d + 1), mass m k

private lemma lower_half {n k i : ℕ} (h : k ≤ i) (hi : i ≤ n / 2) :
    n.choose k ≤ n.choose i := by
  induction i, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma central_interval {n k : ℕ} (h : 2 * k ≤ n) :
    (n - 2 * k) * n.choose k ≤ 2 ^ n := by
  calc
    _ ≤ #(Icc k (n-k)) * n.choose k := by
      rw [Nat.card_Icc]
      exact Nat.mul_le_mul_right _ (by omega)
    _ = ∑ _i ∈ Icc k (n-k), n.choose k := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ Icc k (n-k), n.choose i := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hl, hu⟩ := mem_Icc.mp hi
      by_cases ht : i ≤ n / 2
      · exact lower_half hl ht
      · rw [← Nat.choose_symm (show i ≤ n by omega)]
        exact lower_half (by omega) (by omega)
    _ ≤ ∑ i ∈ range (n+1), n.choose i := by
      apply sum_le_sum_of_subset
      intro i hi
      rw [mem_range]
      obtain ⟨_, hu⟩ := mem_Icc.mp hi
      omega
    _ = _ := Nat.sum_range_choose n

private lemma weighted_mass (n k : ℕ) :
    |(2 * k - n : ℝ) * mass n k| ≤ 1 := by
  unfold mass
  rw [← mul_div_assoc, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ n by positivity),
    div_le_iff₀ (by positivity), one_mul, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ n.choose k by positivity)]
  by_cases hk : k ≤ n
  · by_cases h : 2 * k ≤ n
    · have hr : (2 * k : ℝ) ≤ n := by exact_mod_cast h
      rw [abs_of_nonpos (sub_nonpos.mpr hr), neg_sub]
      have hm := central_interval h
      have q : ((n - 2 * k : ℕ) : ℝ) * n.choose k ≤ 2 ^ n := by exact_mod_cast hm
      rw [Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat] at q
      exact q
    · have hr : (n : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : n ≤ 2 * k)
      rw [abs_of_nonneg (sub_nonneg.mpr hr)]
      have hm := central_interval (n := n) (k := n-k) (by omega)
      rw [Nat.choose_symm hk, show n - 2 * (n-k) = 2*k-n by omega] at hm
      have q : ((2 * k - n : ℕ) : ℝ) * n.choose k ≤ 2 ^ n := by exact_mod_cast hm
      rw [Nat.cast_sub (by omega : n ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat] at q
      exact q
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k), Nat.cast_zero, mul_zero]
    positivity

/-- At a fixed site, adding one trial changes its mass by at most 1/(m+1). -/
theorem trial_step (m k : ℕ) :
    |mass (m+1) k - mass m k| ≤ 1 / ((m : ℝ) + 1) := by
  have hm : 0 < (m : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hm, ← abs_of_pos hm, ← abs_mul]
  have id : (mass (m+1) k - mass m k) * ((m : ℝ) + 1) =
      (2 * k - ((m+1 : ℕ) : ℝ)) * mass (m+1) k := by
    unfold mass
    by_cases h : k ≤ m+1
    · have hh : (m.choose k : ℝ) * (m+1) =
          ((m+1).choose k : ℝ) * (((m+1)-k : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_mul_succ_eq m k
      rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one] at hh
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
      linarith
    · rw [Nat.choose_eq_zero_of_lt (by omega : m+1 < k),
          Nat.choose_eq_zero_of_lt (by omega : m < k)]
      simp
  rw [id]
  exact weighted_mass _ _

private lemma pascal (m k : ℕ) :
    mass (m+1) (k+1) = (mass m k + mass m (k+1)) / 2 := by
  unfold mass
  rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
  ring

/-- Moving the site by one changes its mass by at most 2/(m+1). -/
theorem site_step (m k : ℕ) :
    |mass m (k+1) - mass m k| ≤ 2 / ((m : ℝ) + 1) := by
  have h := trial_step m (k+1)
  rw [pascal, abs_le] at h
  rw [show (2 : ℝ) / (m+1) = 2 * (1 / (m+1)) by ring]
  apply abs_le.mpr
  constructor <;> linarith

private lemma cdf_step (m k : ℕ) :
    cdf m (k+1) = cdf m k + mass m (k+1) := sum_range_succ _ _

private lemma cdf_trial (m k : ℕ) :
    cdf (m+1) k = cdf m k - mass m k / 2 := by
  induction k with
  | zero =>
    simp [cdf, mass, pow_succ]
    ring
  | succ k ih => rw [cdf_step, ih, cdf_step, pascal]; ring

private lemma site_steps (m d h : ℕ) :
    |mass m (d+h) - mass m d| ≤ 2*h / ((m : ℝ)+1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    refine (abs_sub_le _ (mass m (d+h)) _).trans ?_
    refine (add_le_add (site_step m (d+h)) ih).trans ?_
    push_cast
    exact le_of_eq (by ring)

private lemma move_site (m d h : ℕ) :
    |cdf m (d+h) - cdf m d - (h : ℝ) * mass m d| ≤
      h * ((h : ℝ)+1) / ((m : ℝ)+1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have add : cdf m (d+h.succ) - cdf m d - (h.succ : ℝ) * mass m d =
        (cdf m (d+h) - cdf m d - (h : ℝ) * mass m d) +
          (mass m (d+h.succ) - mass m d) := by
      rw [Nat.add_succ, cdf_step, Nat.cast_succ]
      ring
    rw [add]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add ih (site_steps m d h.succ)).trans ?_
    push_cast
    exact le_of_eq (by ring)

/-- The trial count and the threshold can be shifted independently. -/
theorem shift (m d h w : ℕ) :
    |cdf m (d+h) - cdf (m+w) d - (h + (w : ℝ)/2) * mass (m+w) d| ≤
      (h * ((h : ℝ)+1) + h*w + w * ((w : ℝ)+1)/4) / ((m : ℝ)+1) := by
  induction w with
  | zero => simpa using move_site m d h
  | succ w ih =>
    have add : cdf m (d+h) - cdf (m+w.succ) d -
        (h + (w.succ : ℝ)/2) * mass (m+w.succ) d =
        (cdf m (d+h) - cdf (m+w) d - (h + (w : ℝ)/2) * mass (m+w) d) +
          (h + (w.succ : ℝ)/2) * (mass (m+w) d - mass (m+w.succ) d) := by
      rw [Nat.add_succ, cdf_trial, Nat.cast_succ]
      ring
    have t : |mass (m+w) d - mass (m+w.succ) d| ≤ 1 / ((m : ℝ)+1) := by
      rw [abs_sub_comm]
      refine (trial_step (m+w) d).trans ?_
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith
    rw [add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ h + (w.succ : ℝ)/2 by positivity)]
    refine (add_le_add ih (mul_le_mul_of_nonneg_left t (by positivity))).trans ?_
    push_cast
    exact le_of_eq (by ring)

/-- Correction for a marked member of a w-set. -/
theorem marked_shift (m d w : ℕ) :
    |cdf m (d+(w+2)) - cdf (m+w) d - (3*(w : ℝ)/2+2) * mass (m+w) d| ≤
      (9 * (w : ℝ)^2 + 29 * w + 24) / (4 * ((m : ℝ)+1)) := by
  have h := shift m d (w+2) w
  push_cast at h
  convert h using 1
  · ring_nf
  · field_simp
    ring

/-- Finite counting form of the comparison with marked sets. The sample
space s already satisfies Y > 0. B counts eligible points in the intersection
of the Y sets, Z counts them in all the sets with multiplicity. The hypothesis
`degree` is the only probabilistic input. -/
theorem forced_count {α : Type*} (s : Finset α) (Y : α → ℕ) (Z B : α → ℝ)
    (w p δ : ℝ) (hw : 0 ≤ w) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (positive : ∀ i ∈ s, 0 < Y i)
    (count : ∀ i ∈ s, 0 ≤ B i ∧ B i ≤ Z i ∧ Z i ≤ w * Y i)
    (unique : ∀ i ∈ s, Y i = 1 → B i = Z i)
    (degree : |∑ i ∈ s, (Z i - w * p * (Y i : ℝ))| ≤ w * δ * ∑ i ∈ s, (Y i : ℝ)) :
    |(∑ i ∈ s, B i) - w * p * #s| ≤
      w * (δ * (∑ i ∈ s, (Y i : ℝ)) + ∑ i ∈ s, (Y i : ℝ) * (Y i - 1 : ℝ)) := by
  let err (i : α) := (B i - Z i) + w * p * (Y i - 1 : ℝ)
  have h : |∑ i ∈ s, err i| ≤ w * ∑ i ∈ s, (Y i : ℝ) * (Y i - 1 : ℝ) := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i hi
    by_cases h1 : Y i = 1
    · simp [err, h1, unique i hi h1]
    have h2 : (2 : ℝ) ≤ Y i := by
      exact_mod_cast (show 2 ≤ Y i by have := positive i hi; omega)
    have he : 1 ≤ (Y i - 1 : ℝ) := by linarith
    obtain ⟨hu, hv, hz⟩ := count i hi
    have t : 0 ≤ w * p * (Y i - 1 : ℝ) :=
      mul_nonneg (mul_nonneg hw hp.1) (by linarith)
    have y : w * p * (Y i - 1 : ℝ) ≤ w * (Y i * (Y i - 1 : ℝ)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hp.2.trans (by linarith)) (by linarith)) hw
    have z : w * (Y i : ℝ) ≤ w * (Y i * (Y i - 1 : ℝ)) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) he
    unfold err
    rw [abs_le]
    constructor <;> linarith
  have split : (∑ i ∈ s, B i) - w * p * #s =
      (∑ i ∈ s, (Z i - w * p * (Y i : ℝ))) + ∑ i ∈ s, err i := by
    unfold err
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  rw [split, mul_add, ← mul_assoc]
  exact (abs_add_le _ _).trans (add_le_add degree h)

/-- Compare the true conditional mean over the nonempty family with a model
probability p. The first and second factorial moment estimates and the
degree comparison are hypotheses. The conclusion includes the cost of
conditioning on at least one witness. -/
theorem conditional_mean {α : Type*} (s : Finset α) (Y : α → ℕ) (Z B : α → ℝ)
    (w p t δ ρ η : ℝ) (hw : 0 < w) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ht : 0 < t) (hr : 0 ≤ ρ) (he : 0 ≤ η) (hh : 0 < 1 - δ - η/2)
    (positive : ∀ i ∈ s, 0 < Y i)
    (count : ∀ i ∈ s, 0 ≤ B i ∧ B i ≤ Z i ∧ Z i ≤ w * Y i)
    (unique : ∀ i ∈ s, Y i = 1 → B i = Z i)
    (degree : |∑ i ∈ s, (Z i - w * p * (Y i : ℝ))| ≤ w * ρ * ∑ i ∈ s, (Y i : ℝ))
    (first : t * (1-δ) ≤ ∑ i ∈ s, (Y i : ℝ))
    (upper : (∑ i ∈ s, (Y i : ℝ)) ≤ t)
    (second : (∑ i ∈ s, (Y i : ℝ) * (Y i - 1 : ℝ)) ≤ t * η) :
    t * (1 - δ - η/2) ≤ #s ∧
      |(∑ i ∈ s, B i) / (w * #s) - p| ≤ (ρ + η) / (1 - δ - η/2) := by
  have bound : t * (1 - δ - η/2) ≤ #s := by
    have a : (∑ i ∈ s, (2 * (Y i : ℝ) - 2)) ≤
        ∑ i ∈ s, (Y i : ℝ) * (Y i - 1 : ℝ) := by
      apply sum_le_sum
      intro i hi
      by_cases h : Y i = 1
      · simp [h]
      have h2 : (2 : ℝ) ≤ Y i := by
        exact_mod_cast (show 2 ≤ Y i by have := positive i hi; omega)
      nlinarith
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at a
    linarith
  refine ⟨bound, ?_⟩
  have hs : 0 < (#s : ℝ) := (mul_pos ht hh).trans_le bound
  have hw' : 0 < w * (#s : ℝ) := mul_pos hw hs
  rw [div_sub' hw'.ne', abs_div, abs_of_pos hw', div_le_div_iff₀ hw' hh]
  have c := forced_count s Y Z B w p ρ hw.le hp positive count unique degree
  rw [show w * (#s : ℝ) * p = w * p * #s by ring]
  calc
    _ ≤ (w * (ρ * t + t * η)) * (1 - δ - η/2) := by
      refine mul_le_mul_of_nonneg_right (c.trans ?_) hh.le
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left upper hr) second) hw.le
    _ = (ρ + η) * w * (t * (1 - δ - η/2)) := by ring
    _ ≤ (ρ + η) * w * #s := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring

end EdgeLoss.MarkedShift
