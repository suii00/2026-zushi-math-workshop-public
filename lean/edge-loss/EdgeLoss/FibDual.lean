module

public import EdgeLoss.Cone

@[expose] public section

/-!
# Optimal propagation of an additive weight along a sparse path

When level 0 and level 1 prices are fixed, choosing Fibonacci equality
maximizes target price minus the sum of occupied positive-level prices.
This is a statement about the whole difference. Increasing the target
price alone need not improve a test if occupied vertices also get dearer.
-/

namespace EdgeLoss.Delivery

open Finset Nat
open scoped Classical

variable {Q : Type} {r : ℕ} {p : Finset (Vertex Q r)}

/-- The unique Fibonacci extension of the two initial prices. -/
noncomputable def fibPrices (u v : ℝ) : ℕ → ℝ
  | 0 => u
  | i+1 => fib (i+1) * v + fib i * u

theorem fibPrices_step (u v : ℝ) (i : ℕ) :
    fibPrices u v (i+2) = fibPrices u v i + fibPrices u v (i+1) := by
  cases i with
  | zero => simp [fibPrices, Nat.fib_add_two,add_comm]
  | succ j =>
    simp only [fibPrices, Nat.fib_add_two, Nat.cast_add]
    ring

private theorem superfib_sparse (f : ℕ → ℝ) (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (hs : ∀ i : ℕ, i < r → f i + f (i+1) ≤ f (i+2))
    {s : Finset (Vertex Q r)} (hn : ∀ x ∈ s, 0 < level x)
    (h : ∀ x ∈ s, ∀ y ∈ s, level y ≠ level x + 1)
    (k : ℕ) (hk : k ≤ r+1) (hl : ∀ x ∈ s, level x < k) :
    (∑ x ∈ s, f (level x)) ≤ f k := by
  have nonneg (i : ℕ) (hi : i ≤ r+1) : 0 ≤ f i := by
    induction i using Nat.twoStepInduction with
    | zero => exact h₀.ge
    | one => exact h₁.ge
    | more i ih₁ ih₂ =>
      exact (add_nonneg (ih₁ (by omega)) (ih₂ (by omega))).trans (hs i (by omega))
  have mono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ r+1) : f i ≤ f j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      refine (ih (by omega)).trans ?_
      cases j with
      | zero => exact h₀.trans_le h₁.ge
      | succ j =>
        exact (le_add_of_nonneg_left (nonneg j (by omega))).trans (hs j (by omega))
  induction s using Finset.strongInductionOn generalizing k with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using nonneg k hk
    obtain ⟨v,hv,hm⟩ := s.exists_max_image level hs'
    have hv0 := hn v hv
    have hvk := hl v hv
    have le : s.erase v ⊆ s := erase_subset v s
    have hi := ih (s.erase v) (erase_ssubset hv) (fun x hx => hn x (le hx))
      (fun x hx y hy => h x (le hx) y (le hy)) (level v - 1) (by omega) (by
        intro x hx
        have hmax := hm x (le hx)
        have hsep := h x (le hx) v hv
        have hne : level x ≠ level v := fun he => (mem_erase.mp hx).1 (unique_pos he hv0)
        omega)
    have hstep := hs (level v - 1) (by omega)
    rw [show level v - 1 + 2 = level v + 1 by omega, Nat.sub_add_cancel hv0] at hstep
    rw [← sum_erase_add _ _ hv]
    exact (add_le_add_left hi _).trans (hstep.trans (mono _ k hvk hk))

/-- Every sub-Fibonacci sequence, even with signs allowed, gives at
most the same net price as its Fibonacci extension on this sparse word. -/
theorem fib_dual {w : ℕ → ℝ}
    (hc : ∀ i : ℕ, i < r → w (i+2) ≤ w i + w (i+1))
    (ht : target Q r ∉ p)
    (hi : ∀ x ∈ p, ∀ y ∈ p, 0 < level x → level y ≠ level x + 1) :
    w (r+1) - (∑ x ∈ p.filter (fun x => 0 < level x), w (level x)) ≤
      ((fib (r+1):ℝ) - spineMass 0 p) * w 1 +
      ((fib r:ℝ) - (∑ x ∈ p.filter (fun x => 0 < level x), fib (level x - 1) : ℕ)) * w 0 := by
  let f (i : ℕ) := fibPrices (w 0) (w 1) i - w i
  have hs (i : ℕ) (h : i < r) : f i + f (i+1) ≤ f (i+2) := by
    unfold f
    rw [fibPrices_step]
    linarith [hc i h]
  let S := p.filter fun x => 0 < level x
  have hn (x) (hx : x ∈ S) := (mem_filter.mp hx).2
  have h := superfib_sparse f (by simp [f,fibPrices]) (by simp [f,fibPrices]) hs hn
    (fun x hx y hy => hi x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (hn x hx))
    (r+1) le_rfl (by
      intro x hx
      have h₁ := level_le x
      have h₂ : level x ≠ r+1 := fun he =>
        ht (unique_pos (y := target Q r) he (Nat.succ_pos r) ▸ (mem_filter.mp hx).1)
      omega)
  have split : (∑ x ∈ S, f (level x)) =
      (spineMass 0 p : ℝ) * w 1 + ((∑ x ∈ S, fib (level x - 1) : ℕ) : ℝ) * w 0 -
        ∑ x ∈ S, w (level x) := by
    unfold spineMass
    rw [Nat.cast_sum,Nat.cast_sum,sum_mul,sum_mul,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro x hx
    have hpos := hn x hx
    unfold f
    cases e : level x with
    | zero => omega
    | succ i => simp [fibPrices]
  rw [split] at h
  simp only [f,fibPrices] at h
  unfold S at h
  linarith

#print axioms fib_dual

end EdgeLoss.Delivery
