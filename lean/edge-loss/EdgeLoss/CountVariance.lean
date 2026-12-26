module

public import EdgeLoss.ReadTwo

@[expose] public section

/-!
# Variance and selection for statistics of a random graph

One independent fair bit per potential edge. A summand reads only bits
incident to its vertex. The selection weight may depend on every bit.
-/
namespace EdgeLoss.ReadTwo

open Finset

noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

private def excess (a : V → ℝ) := (∑ i, a i)^2 - 2 * ∑ i, (a i)^2

private theorem sparse (a : V → ℝ) (i j : V) (ne : i ≠ j)
    (zero : ∀ v, v ≠ i → v ≠ j → a v = 0) : excess a ≤ 0 := by
  classical
  have two (g : V → ℝ) (hg : ∀ v, v ≠ i → v ≠ j → g v = 0) :
      ∑ v, g v = g i + g j := by
    rw [← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm, mem_univ j⟩)]
    suffices h : ∑ v ∈ (univ.erase i).erase j, g v = 0 by rw [h, add_zero]
    refine sum_eq_zero fun v hv => ?_
    simp at hv
    exact hg v hv.2 hv.1
  unfold excess
  rw [two _ zero, two (fun v => a v ^ 2) (fun v h1 h2 => by simp [zero v h1 h2])]
  nlinarith [sq_nonneg (a i - a j)]

private theorem midpoint (a b : V → ℝ) (i j : V) (ne : i ≠ j)
    (same : ∀ v, v ≠ i → v ≠ j → a v = b v) :
    (excess a + excess b) / 2 ≤ excess (fun v => (a v + b v) / 2) := by
  have h := sparse (fun v => a v - b v) i j ne
    (fun v hv hw => sub_eq_zero.mpr (same v hv hw))
  have aux : (∑ v, ((a v + b v) / 2)^2) =
      ((∑ v, a v ^ 2) + (∑ v, b v ^ 2)) / 2 - (∑ v, (a v - b v)^2) / 4 := by
    rw [← sum_add_distrib, sum_div, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  unfold excess at *
  rw [sum_sub_distrib] at h
  rw [aux, ← sum_div, sum_add_distrib]
  linarith

private theorem contract (left right : E → V) (ne : ∀ e, left e ≠ right e)
    (s : Finset E) (f : V → (E → Bool) → ℝ)
    (center : ∀ i, mean (f i) = 0)
    (reads : ∀ i (x y : E → Bool),
      (∀ e ∈ s, i = left e ∨ i = right e → x e = y e) → f i x = f i y) :
    mean (fun x => excess (fun i => f i x)) ≤ 0 := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have z (i : V) (x : E → Bool) : f i x = 0 := by
      have eq : f i = fun _ => f i x := funext fun y => reads i y x (by simp)
      have h := center i
      rw [eq, mean_const] at h
      exact h
    simp [z, excess]
  | @insert e s he ih =>
    let g (i : V) (x : E → Bool) :=
      (f i (Function.update x e false) + f i (Function.update x e true)) / 2
    have gc (i) : mean (g i) = 0 := (mean_average e (f i)).trans (center i)
    have gr (i : V) (x y : E → Bool)
        (agree : ∀ a ∈ s, i = left a ∨ i = right a → x a = y a) :
        g i x = g i y := by
      have eq (b : Bool) : f i (Function.update x e b) = f i (Function.update y e b) := by
        apply reads
        intro a ha hi
        rcases mem_insert.mp ha with rfl | ha
        · simp
        have ae : a ≠ e := by rintro rfl; contradiction
        simpa only [Function.update_of_ne ae] using agree a ha hi
      unfold g
      rw [eq, eq]
    rw [← mean_average e (fun x => excess (fun i => f i x))]
    refine le_trans (mean_mono ?_) (ih g gc gr)
    intro x
    refine midpoint (fun i => f i (Function.update x e false))
        (fun i => f i (Function.update x e true)) (left e) (right e) (ne e) ?_
    intro i hl hr
    apply reads
    intro a _ h
    have ae : a ≠ e := by rintro rfl; exact h.elim hl hr
    simp only [Function.update_of_ne ae]

private theorem linear (f : (E → Bool) → ℝ) (a b : ℝ) :
    mean (fun x => a * f x + b) = a * mean f + b := by
  have t : mean (fun _ : E → Bool => b) = b := mean_const _
  unfold mean at *
  rw [sum_add_distrib, add_div, ← mul_sum, mul_div_assoc, t]

private theorem center_bound (f : (E → Bool) → ℝ) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    mean (fun x => (f x - mean f)^2) ≤ 1/4 := by
  refine le_trans (b := mean (fun x => (1-2*mean f)*f x + (mean f)^2)) (mean_mono ?_) ?_
  · intro x
    nlinarith [(h x).1, (h x).2]
  · rw [linear]
    nlinarith [sq_nonneg (mean f - 1/2)]

def deviation (f : V → (E → Bool) → ℝ) (x : E → Bool) :=
  (∑ i, f i x) - ∑ i, mean (f i)

/-- Variance of the sum of bounded local observables of fair edge bits. -/
theorem variance (left right : E → V) (ne : ∀ e, left e ≠ right e)
    (f : V → (E → Bool) → ℝ) (unit : ∀ i x, f i x ∈ Set.Icc (0:ℝ) 1)
    (reads : ∀ i (x y : E → Bool),
      (∀ e, i = left e ∨ i = right e → x e = y e) → f i x = f i y) :
    mean (fun x => (deviation f x)^2) ≤ (Fintype.card V : ℝ) / 2 := by
  let g (i : V) (x : E → Bool) := f i x - mean (f i)
  have gc (i) : mean (g i) = 0 := by
    simpa [g, sub_eq_add_neg] using linear (f i) 1 (-mean (f i))
  have h := contract left right ne univ g gc
    (fun i x y h => by simp only [g, reads i x y (fun e => h e (mem_univ e))])
  have aux : mean (fun x => (deviation f x)^2) ≤
      2 * ∑ i, mean (fun x => (g i x)^2) := by
    have id (x) : deviation f x = ∑ i, g i x := by simp [deviation, g, sum_sub_distrib]
    simp only [id]
    unfold mean excess at *
    rw [sum_sub_distrib, ← mul_sum, sum_comm (s := univ) (t := univ)
      (f := fun x i => (g i x)^2)] at h
    rw [← sum_div, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    apply sub_nonpos.mp
    simpa only [zero_mul] using (div_le_iff₀ (by positivity)).mp h
  refine aux.trans ((mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) (fun i _ => center_bound (f i) (unit i)))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  simp only [sum_const, nsmul_eq_mul, card_univ]
  exact le_of_eq (by ring)

private theorem mean_sq (f g : (E → Bool) → ℝ) :
    mean (fun x => f x * g x) ^ 2 ≤
    mean (fun x => f x ^ 2) * mean (fun x => g x ^ 2) := by
  unfold mean
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq univ f g) (by positivity)

/-- Selection may use the whole graph. The constant reference level for
the likelihood ratio is one, so there is no need to evaluate its mean
when bounding the second moment on the right. -/
theorem selected (left right : E → V) (ne : ∀ e, left e ≠ right e)
    (f : V → (E → Bool) → ℝ) (unit : ∀ i x, f i x ∈ Set.Icc (0:ℝ) 1)
    (reads : ∀ i (x y : E → Bool),
      (∀ e, i = left e ∨ i = right e → x e = y e) → f i x = f i y)
    (r : (E → Bool) → ℝ) (pos : 0 < mean r) :
    (mean (fun x => (∑ i, f i x) * r x) / mean r - ∑ i, mean (f i)) ^ 2 ≤
      (Fintype.card V : ℝ) / 2 * mean (fun x => (r x - 1) ^ 2) / mean r ^ 2 := by
  let a := ∑ i, mean (f i)
  have agg : mean (fun x => ∑ i, f i x) = a := by
    unfold a mean
    rw [sum_comm, sum_div]
  have id : mean (fun x => deviation f x * (r x - 1)) =
      mean (fun x => (∑ i, f i x) * r x) - a * mean r := by
    have z : mean (deviation f) = 0 := by
      change mean (fun x => (∑ i, f i x) - a) = 0
      simpa only [one_mul, ← sub_eq_add_neg, agg, sub_self] using
        linear (fun x => ∑ i, f i x) 1 (-a)
    have aux (x) : deviation f x * (r x - 1) =
        (∑ i, f i x) * r x - a * r x - deviation f x := by
      change ((∑ i, f i x) - a) * (r x - 1) = _ - _ - ((∑ i, f i x) - a)
      ring
    simp only [aux]
    unfold mean at *
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sub_div, z, sub_zero,
      sub_div, mul_div_assoc]
  change (mean _ / mean r - a)^2 ≤ _
  rw [div_sub' pos.ne', div_pow, mul_comm (mean r) a, ← id]
  have nonneg : 0 ≤ mean (fun x => (r x - 1)^2) :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  exact div_le_div_of_nonneg_right
    ((mean_sq (deviation f) (fun x => r x - 1)).trans
      (mul_le_mul_of_nonneg_right (variance left right ne f unit reads) nonneg))
    (sq_nonneg _)

variable [DecidableEq V]

/-- Indicator for having at most k incident edges with bit true. -/
def low (left right : E → V) (k : ℕ) (v : V) (x : E → Bool) : ℝ :=
  if #(univ.filter fun e => (v = left e ∨ v = right e) ∧ x e = true) ≤ k then 1 else 0

/-- A finite estimate for the selected number of low-degree vertices. -/
theorem selected_low (left right : E → V) (ne : ∀ e, left e ≠ right e)
    (k : ℕ) (r : (E → Bool) → ℝ) (pos : 0 < mean r) :
    (mean (fun x => (∑ i, low left right k i x) * r x) / mean r -
        ∑ i, mean (low left right k i)) ^ 2 ≤
      (Fintype.card V : ℝ) / 2 * mean (fun x => (r x - 1) ^ 2) / mean r ^ 2 := by
  refine selected left right ne _ ?_ ?_ r pos
  · intro i x
    unfold low
    split <;> simp
  · intro i x y agree
    have h : (univ.filter fun e => (i = left e ∨ i = right e) ∧ x e = true) =
        (univ.filter fun e => (i = left e ∨ i = right e) ∧ y e = true) := by
      ext e
      simp only [mem_filter, mem_univ, true_and]
      by_cases hi : i = left e ∨ i = right e
      · rw [agree e hi]
      · simp [hi]
    unfold low
    rw [h]

end
end EdgeLoss.ReadTwo
