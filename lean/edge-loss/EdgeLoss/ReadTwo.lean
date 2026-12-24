module

public import Mathlib

@[expose] public section

/-!
# A read-two estimate for independent fair bits

A bit has two distinct endpoints and is read only by the factors at
those endpoints.  Averaging that bit and applying Cauchy--Schwarz
replaces each endpoint factor by a root mean square.  This removes
the bit without changing the second moment of any factor.
-/

namespace EdgeLoss.ReadTwo
open Finset

variable {V E : Type*}

private noncomputable def rms (a b : ℝ) : ℝ := Real.sqrt ((a^2 + b^2) / 2)

private lemma rms_sq (a b : ℝ) : rms a b ^ 2 = (a^2 + b^2) / 2 :=
  Real.sq_sqrt (by positivity)

private lemma pair (a b c d : ℝ) :
    (a*c + b*d) / 2 ≤ rms a b * rms c d := by
  have h : ((a*c + b*d) / 2)^2 ≤ (rms a b * rms c d)^2 := by
    rw [mul_pow, rms_sq, rms_sq]
    nlinarith [sq_nonneg (a*d-b*c)]
  have pos : 0 ≤ rms a b * rms c d := by unfold rms; positivity
  exact le_of_abs_le (by simpa [abs_of_nonneg pos] using (sq_le_sq.mp h))

variable [Fintype V]

private lemma pair_prod (a b : V → ℝ) (i j : V) (ne : i ≠ j)
    (ha : ∀ v, 0 ≤ a v) (same : ∀ v, v ≠ i → v ≠ j → a v = b v) :
    ((∏ v, a v) + (∏ v, b v)) / 2 ≤ ∏ v, rms (a v) (b v) := by
  classical
  let s := (univ.erase i).erase j
  have expand (f : V → ℝ) : ∏ v, f v = (f i * f j) * ∏ v ∈ s, f v := by
    rw [← mul_prod_erase univ f (mem_univ i),
      ← mul_prod_erase (univ.erase i) f (mem_erase.mpr ⟨ne.symm, mem_univ j⟩), mul_assoc]
  have eq (v) (hv : v ∈ s) : a v = b v := by
    simp [s] at hv
    exact same v hv.2 hv.1
  have e : ∏ v ∈ s, a v = ∏ v ∈ s, b v := prod_congr rfl eq
  have r : ∏ v ∈ s, rms (a v) (b v) = ∏ v ∈ s, a v := by
    refine prod_congr rfl fun v hv => ?_
    rw [← eq v hv]
    unfold rms
    rw [show ((a v)^2 + (a v)^2) / 2 = (a v)^2 by ring, Real.sqrt_sq (ha v)]
  rw [expand a, expand b, expand (fun v => rms (a v) (b v)), ← e, r,
    ← add_mul, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (pair _ _ _ _) (prod_nonneg fun v _ => ha v)

variable [Fintype E] [DecidableEq E]

/-- Uniform average over all assignments of one fair bit per index. -/
noncomputable def mean (f : (E → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / 2 ^ Fintype.card E

@[simp] theorem mean_const (a : ℝ) : mean (fun _ : E → Bool => a) = a := by
  simp [mean]

theorem mean_mono {f g : (E → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

private def flip (e : E) (x : E → Bool) := Function.update x e (!(x e))

private lemma mean_average (e : E) (f : (E → Bool) → ℝ) :
    mean (fun x => (f (Function.update x e false) + f (Function.update x e true)) / 2)
      = mean f := by
  have inv : Function.Involutive (flip e) := by
    intro x
    funext i
    by_cases h : i = e <;> simp [flip, h]
  have reflected : (∑ x, f (flip e x)) = ∑ x, f x :=
    Equiv.sum_comp (inv.toPerm (flip e)) f
  have point (x : E → Bool) :
      (f (Function.update x e false) + f (Function.update x e true)) / 2 =
        (f x + f (flip e x)) / 2 := by
    have upd : Function.update x e (x e) = x := by simp
    cases h : x e <;> rw [h] at upd <;> simp [flip, h, upd, add_comm]
  unfold mean
  simp_rw [point]
  rw [← sum_div, sum_add_distrib, reflected]
  ring

private theorem eliminate (left right : E → V) (ne : ∀ e, left e ≠ right e)
    (s : Finset E) (f : V → (E → Bool) → ℝ) (pos : ∀ i x, 0 ≤ f i x)
    (reads : ∀ i (x y : E → Bool),
      (∀ e ∈ s, i = left e ∨ i = right e → x e = y e) → f i x = f i y) :
    mean (fun x => ∏ i, f i x) ^ 2 ≤ ∏ i, mean (fun x => (f i x)^2) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have eq (i : V) (x : E → Bool) : f i x = f i (fun _ => false) :=
      reads i _ _ (by simp)
    have fixed : f = fun i _ => f i (fun _ => false) :=
      funext fun i => funext (eq i)
    -- Eliminate the dependence on the assignment before computing the means.
    conv_lhs => rw [fixed]
    conv_rhs => rw [fixed]
    simp only [mean_const, prod_pow, le_refl]
  | @insert e s he ih =>
    let g (i : V) (x : E → Bool) :=
      rms (f i (Function.update x e false)) (f i (Function.update x e true))
    have gp (i x) : 0 ≤ g i x := Real.sqrt_nonneg _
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
    have moment (i : V) :
        mean (fun x => (g i x)^2) = mean (fun x => (f i x)^2) := by
      simp only [g, rms_sq]
      exact mean_average e (fun x => (f i x)^2)
    have bound : mean (fun x => ∏ i, f i x) ≤ mean (fun x => ∏ i, g i x) := by
      rw [← mean_average e (fun x => ∏ i, f i x)]
      apply mean_mono
      intro x
      refine pair_prod (fun i => f i (Function.update x e false))
        (fun i => f i (Function.update x e true))
        (left e) (right e) (ne e) (fun i => pos i _) ?_
      intro i hl hr
      apply reads
      intro a _ h
      have ae : a ≠ e := by rintro rfl; exact h.elim hl hr
      simp only [Function.update_of_ne ae]
    have nonneg : 0 ≤ mean (fun x => ∏ i, f i x) :=
      div_nonneg (sum_nonneg fun x _ => prod_nonneg fun i _ => pos i x) (by positivity)
    calc
      _ ≤ mean (fun x => ∏ i, g i x) ^ 2 := pow_le_pow_left₀ nonneg bound _
      _ ≤ ∏ i, mean (fun x => (g i x)^2) := ih g gp gr
      _ = _ := prod_congr rfl fun i _ => moment i

/-- Each bit can be used by its two endpoints and by no other factor.
It is harmless if one or both of the endpoint factors ignore the bit. -/
theorem read_two (left right : E → V) (ne : ∀ e, left e ≠ right e)
    (f : V → (E → Bool) → ℝ) (pos : ∀ i x, 0 ≤ f i x)
    (reads : ∀ i (x y : E → Bool),
      (∀ e, i = left e ∨ i = right e → x e = y e) → f i x = f i y) :
    mean (fun x => ∏ i, f i x) ^ 2 ≤ ∏ i, mean (fun x => (f i x)^2) :=
  eliminate left right ne univ f pos fun i x y h =>
    reads i x y fun e => h e (mem_univ e)

end EdgeLoss.ReadTwo
