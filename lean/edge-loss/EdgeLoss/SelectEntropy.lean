module

public import EdgeLoss.ReadTwo

@[expose] public section

/-!
# Exponential moments and changes of measure on the finite cube

Each summand may read the bits incident to its vertex. A normalized
nonnegative density can read all the bits and may vanish.
-/

namespace EdgeLoss.SelectEntropy

open EdgeLoss.ReadTwo Finset MeasureTheory ProbabilityTheory Real

noncomputable section

variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V]

private lemma integral_cube (f : (E → Bool) → ℝ) :
    (∫ x, f x ∂uniformOn Set.univ) = mean f := by
  have eq : uniformOn (Set.univ : Set (E → Bool)) =
      (Fintype.card (E → Bool) : ENNReal)⁻¹ • Measure.count := by
    ext s
    rw [uniformOn_univ, smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
  rw [eq, integral_smul_measure, integral_count]
  simp [mean, div_eq_mul_inv, mul_comm]

private lemma single (f : (E → Bool) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    mean (fun x => exp (t * (f x - mean f)) ^ 2) ≤ exp (t^2 / 2) := by
  have h := (hasSubgaussianMGF_of_mem_Icc
    (μ := uniformOn Set.univ) (measurable_of_finite f).aemeasurable
    (Filter.Eventually.of_forall hf)).mgf_le (2*t)
  rw [mgf, integral_cube, integral_cube] at h
  simp only [← exp_natCast_mul]
  convert h using 1
  · congr 1
    funext x
    push_cast
    ring_nf
  · norm_num
    ring_nf

/-- Uniform exponential moment bound for the sum of the centered statistics. -/
theorem exponential (left right : E → V) (ne : ∀ e, left e ≠ right e)
    (f : V → (E → Bool) → ℝ) (hf : ∀ i x, f i x ∈ Set.Icc (0:ℝ) 1)
    (reads : ∀ i (x y : E → Bool),
      (∀ e, i = left e ∨ i = right e → x e = y e) → f i x = f i y) (t : ℝ) :
    mean (fun x => exp (t * ∑ i, (f i x - mean (f i)))) ≤
      exp (Fintype.card V * t^2 / 4) := by
  let g (i : V) (x : E → Bool) := exp (t * (f i x - mean (f i)))
  have h := read_two left right ne g (fun _ _ => (exp_pos _).le)
    (fun i x y h => by simp only [g, reads i x y h])
  have hprod : (∏ i, mean (fun x => (g i x)^2)) ≤ ∏ _i : V, exp (t^2/2) := by
    apply Finset.prod_le_prod₀
    · intro i _
      unfold mean
      positivity
    · intro i _
      exact single (f i) (hf i) t
  suffices hr : (∏ _i : V, exp (t^2/2)) = exp (Fintype.card V * t^2 / 4)^2 by
    have eq : (fun x => exp (t * ∑ i, (f i x - mean (f i)))) =
        (fun x => ∏ i, g i x) := by
      funext x
      rw [mul_sum, exp_sum]
    rw [eq]
    exact le_of_abs_le (by simpa only [abs_of_pos (exp_pos _)] using sq_le_sq.mp ((h.trans hprod).trans_eq hr))
  rw [prod_const, card_univ, ← exp_natCast_mul, ← exp_natCast_mul]
  congr 1
  push_cast
  ring

private lemma young (r z : ℝ) (hr : 0 ≤ r) :
    r*z - r*log r + r ≤ exp z := by
  rcases hr.eq_or_lt with h | h
  · rw [← h]
    simpa using (exp_pos z).le
  have b := add_one_le_exp (z - log r)
  rw [exp_sub, exp_log h] at b
  linarith [(le_div_iff₀ h).mp b]

private lemma tilt (z r : (E → Bool) → ℝ)
    (hr : ∀ x, 0 ≤ r x) (norm : mean r = 1) (t b : ℝ)
    (h : mean (fun x => exp (t*z x)) ≤ exp b) :
    t * mean (fun x => r x * z x) - mean (fun x => r x * log (r x)) ≤ b := by
  have ma : mean (fun x => r x * (t*z x - b) - r x * log (r x) + r x) ≤
      mean (fun x => exp (t*z x - b)) := mean_mono fun x => young _ _ (hr x)
  have eq : mean (fun x => exp (t*z x - b)) =
      mean (fun x => exp (t*z x)) / exp b := by
    simp only [mean, exp_sub, ← sum_div]
    ring
  rw [eq] at ma
  have ub := ma.trans ((div_le_one (exp_pos b)).mpr h)
  have expand :
      mean (fun x => r x * (t*z x - b) - r x * log (r x) + r x) =
      t * mean (fun x => r x * z x) - b * mean r -
        mean (fun x => r x * log (r x)) + mean r := by
    simp only [mean, ← mul_div_assoc, mul_sum, ← sub_div, ← add_div,
      ← sum_sub_distrib, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [expand, norm] at ub
  linarith

/-- A density of mean one shifts the mean of the sum by at most
the square root of the number of summands times relative entropy. -/
theorem selected (left right : E → V) (ne : ∀ e, left e ≠ right e)
    (f : V → (E → Bool) → ℝ) (hf : ∀ i x, f i x ∈ Set.Icc (0:ℝ) 1)
    (reads : ∀ i (x y : E → Bool),
      (∀ e, i = left e ∨ i = right e → x e = y e) → f i x = f i y)
    (r : (E → Bool) → ℝ) (hr : ∀ x, 0 ≤ r x) (norm : mean r = 1) :
    mean (fun x => r x * ∑ i, (f i x - mean (f i))) ^ 2 ≤
      Fintype.card V * mean (fun x => r x * log (r x)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  let z (x : E → Bool) := ∑ i, (f i x - mean (f i))
  let a := mean (fun x => r x * z x)
  let m : ℝ := Fintype.card V
  have pos : 0 < m := by unfold m; positivity
  have key := tilt z r hr norm (2*a/m) _ (exponential left right ne f hf reads _)
  change 2*a/m*a - _ ≤ m * (2*a/m)^2 / 4 at key
  change a^2 ≤ m * _
  have id : 2*a/m*a - m * (2*a/m)^2 / 4 = a^2 / m := by field_simp; ring
  rw [mul_comm, ← div_le_iff₀ pos, ← id]
  linarith

/-- Event selection, without any independence between the event and the sum. -/
theorem on_event (left right : E → V) (ne : ∀ e, left e ≠ right e)
    (f : V → (E → Bool) → ℝ) (hf : ∀ i x, f i x ∈ Set.Icc (0:ℝ) 1)
    (reads : ∀ i (x y : E → Bool),
      (∀ e, i = left e ∨ i = right e → x e = y e) → f i x = f i y)
    (w : (E → Bool) → ℝ) (hw : ∀ x, w x = 0 ∨ w x = 1) (pos : 0 < mean w) :
    (mean (fun x => w x * ∑ i, (f i x - mean (f i))) / mean w)^2 ≤
      Fintype.card V * log (1 / mean w) := by
  let r (x : E → Bool) := w x / mean w
  have norm : mean r = 1 := by
    have eq : mean r = mean w / mean w := by
      simp only [r, mean, ← sum_div]
      ring
    exact eq.trans (div_self pos.ne')
  have hr (x) : 0 ≤ r x := by
    apply div_nonneg _ pos.le
    rcases hw x with h | h <;> simp [h]
  have bound := selected left right ne f hf reads r hr norm
  have ent : mean (fun x => r x * log (r x)) = log (1 / mean w) := by
    have eq : (fun x => r x * log (r x)) = (fun x => r x * log (1 / mean w)) := by
      funext x
      rcases hw x with h | h <;> simp [r, h]
    rw [eq, show mean (fun x => r x * log (1 / mean w)) =
        mean r * log (1 / mean w) by unfold mean; rw [← sum_mul, div_mul_eq_mul_div],
      norm, one_mul]
  rw [ent] at bound
  convert bound using 2
  simp only [r, mean, div_mul_eq_mul_div, ← sum_div]
  ring

end

end EdgeLoss.SelectEntropy
