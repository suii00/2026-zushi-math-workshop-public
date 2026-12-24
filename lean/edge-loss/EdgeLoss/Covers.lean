module

public import EdgeLoss.Cone
public import EdgeLoss.Pagoda

@[expose] public section

/-!
# Fractional vertex covers as pagoda functions

A fractional cover of the occupied spares extends to the entire cone:
truncate it at one, pay one at the remaining spares, and use the
Fibonacci numbers on the path starting with one at the connector.
-/

namespace EdgeLoss.Delivery
open SimpleGraph Finset Nat
open scoped Classical
noncomputable section

variable {Q : Type} {r : ℕ} {H : SimpleGraph (Vertex Q r)} {p : Finset (Vertex Q r)}

/-- Every fractional vertex cover of the occupied spares, together
with the occupied positive levels, pays for one visit to the target. -/
def Fractional (H : SimpleGraph (Vertex Q r)) (p : Finset (Vertex Q r)) : Prop :=
  ∀ f : Vertex Q r → ℝ, (∀ x ∈ spares p, 0 ≤ f x) →
    (∀ x ∈ spares p, ∀ y ∈ spares p, H.Adj x y → 1 ≤ f x + f y) →
    (fib (r+1) : ℝ) ≤ (∑ x ∈ spares p, f x) + spineMass 0 p

private def extension (p : Finset (Vertex Q r)) (f : Vertex Q r → ℝ)
    (x : Vertex Q r) : ℝ :=
  if x ∈ spares p then min 1 (f x) else max 1 (fib (level x) : ℝ)

private lemma extension_pos (p : Finset (Vertex Q r)) (f : Vertex Q r → ℝ)
    {x : Vertex Q r} (hx : 0 < level x) :
    extension p f x = fib (level x) := by
  have he : x ∉ spares p := by simp [spares,hx.ne']
  rw [extension, ite_eq_right he, max_eq_right]
  exact_mod_cast (fib_pos.mpr hx : 1 ≤ fib (level x))

private lemma extension_pagoda (hs : H ≤ board Q r) (f : Vertex Q r → ℝ)
    (hn : ∀ x ∈ spares p, 0 ≤ f x)
    (hc : ∀ x ∈ spares p, ∀ y ∈ spares p, H.Adj x y → 1 ≤ f x + f y) :
    Pagoda H (extension p f) := by
  have low (x) : (fib (level x) : ℝ) ≤ extension p f x := by
    unfold extension
    split_ifs with hx
    · rw [(mem_filter.mp hx).2, fib_zero, Nat.cast_zero]
      exact le_min zero_le_one (hn x hx)
    · exact le_max_right _ _
  have nn (x) := (Nat.cast_nonneg _).trans (low x)
  refine ⟨nn,fun x y z e d _ => ?_⟩
  by_cases hz : level z ≤ 1
  · have top : extension p f z ≤ 1 := by
      unfold extension
      split
      · exact min_le_left _ _
      · apply max_le le_rfl
        exact_mod_cast (fib_mono hz : fib (level z) ≤ 1)
    apply top.trans
    have limit (v) : 1 ≤ extension p f v ∨ v ∈ spares p ∧ extension p f v = f v := by
      by_cases hv : v ∈ spares p
      · rw [extension,ite_eq_left hv]
        rcases le_total 1 (f v) with h | h
        · exact Or.inl (le_min le_rfl h)
        · exact Or.inr ⟨hv,min_eq_right h⟩
      · rw [extension,ite_eq_right hv]
        exact Or.inl (le_max_left _ _)
    rcases limit x with hx | ⟨hx,ex⟩
    · exact hx.trans (le_add_of_nonneg_right (nn y))
    rcases limit y with hy | ⟨hy,ey⟩
    · exact hy.trans (le_add_of_nonneg_left (nn x))
    rw [ex,ey]
    exact hc x hx y hy e
  rw [extension_pos p f (by omega)]
  refine le_trans ?_ (add_le_add (low x) (low y))
  have a := (hs e).2.2
  have b := (hs d).2.2
  have h := fib_mono b
  rw [show level y + 1 = level y - 1 + 2 by omega, fib_add_two,
    show level y - 1 + 1 = level y by omega] at h
  exact_mod_cast h.trans (Nat.add_le_add_right (fib_mono (show level y - 1 ≤ level x by omega)) _)

/-- Every configuration passing all nonnegative additive pagoda tests
passes both the ordinary mass test and every fractional cover test. -/
theorem cover_necessary (hs : Cone H)
    (htest : ∀ w, Pagoda H w → w (target Q r) ≤ ∑ x ∈ p, w x) :
    fib (r+3) ≤ mass p ∧ Fractional H p := by
  constructor
  · have hw : Pagoda H (fun x => (weight x : ℝ)) := by
      refine ⟨fun x => Nat.cast_nonneg _, fun x y z e d _ => ?_⟩
      simp only [weight]
      exact_mod_cast numeric _ _ _ (hs.sub e).2.2 (hs.sub d).2.2
    have h := htest _ hw
    change (fib (r+3) : ℝ) ≤ ∑ x ∈ p, (weight x : ℝ) at h
    unfold mass
    exact_mod_cast h
  intro f hn hc
  have h := htest _ (extension_pagoda hs.sub f hn hc)
  rw [extension_pos p f (x := target Q r) (Nat.succ_pos r)] at h
  refine h.trans ?_
  unfold spares spineMass
  rw [Nat.cast_sum,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  by_cases he : level x = 0
  · simp [extension,spares,hx,he]
  · simp [extension_pos p f (Nat.pos_of_ne_zero he),Nat.pos_of_ne_zero he,he]

#print axioms cover_necessary
end
end EdgeLoss.Delivery
