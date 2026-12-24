module

public import EdgeLoss.Dual
public import EdgeLoss.SmallCover
public import EdgeLoss.NoPagoda

@[expose] public section

/-!
# Minimum size of a cone on which all pagoda tests miss an obstruction

An integral gap at the required threshold needs at least three units
of missing Fibonacci weight. The alternating error in the ratio between
the two Fibonacci sequences then forces at least eight occupied spares.
-/

namespace EdgeLoss.Delivery
open Finset Real
open Nat (fib fib_add_two)
open scoped Classical goldenRatio
noncomputable section

variable {Q : Type} {r : ℕ} {H : SimpleGraph (Vertex Q r)}
  {p : Finset (Vertex Q r)}

private def err (i : ℕ) : ℝ := fib (i+2) - φ^2 * (fib i : ℝ)

private lemma err_add (k : ℕ) :
    min (err k) (err (k+1)) + max 0 (err (k+1)) ≤ min (err (k+1)) (err (k+2)) := by
  have ha : err (k+2) = err k + err (k+1) := by
    unfold err
    rw [fib_add_two (n := k+2),fib_add_two (n := k),Nat.cast_add,Nat.cast_add]
    ring
  have hb : err (k+1) = (1-φ)*err k := by
    unfold err
    rw [fib_add_two (n := k+1),fib_add_two (n := k),Nat.cast_add,Nat.cast_add,goldenRatio_sq]
    linear_combination (-(fib k : ℝ)) * goldenRatio_sq
  have hp : 1-φ ≤ 0 := sub_nonpos.mpr one_lt_goldenRatio.le
  rcases le_total (err k) 0 with h | h
  · have h' : 0 ≤ err (k+1) := hb.ge.trans' (mul_nonneg_of_nonpos_of_nonpos hp h)
    rw [min_eq_left (h.trans h'),max_eq_right h',ha]
    exact le_min (add_le_of_nonpos_left h) le_rfl
  · have h' : err (k+1) ≤ 0 := hb.trans_le (mul_nonpos_of_nonpos_of_nonneg hp h)
    rw [min_eq_right (h'.trans h),max_eq_left h',add_zero,ha]
    exact le_min le_rfl (le_add_of_nonneg_left h)

/-- Each positive level is available at most once, with either sign
of its error. The upper bound charges all positive errors. -/
private lemma err_sum (k : ℕ) (s : Finset (Vertex Q r))
    (hn : ∀ x ∈ s, 0 < level x) (hl : ∀ x ∈ s, level x ≤ k) :
    ∑ x ∈ s, err (level x) ≤ φ - 1 + min (err k) (err (k+1)) := by
  induction k generalizing s with
  | zero =>
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => (hn x hx).not_ge (hl x hx))
    rw [he,sum_empty,← sub_le_iff_le_add']
    unfold err
    norm_num [fib_add_two,goldenRatio_sq]
    rw [min_eq_right (by linarith [one_lt_goldenRatio])]
    linarith
  | succ k ih =>
    have h := add_le_add_right (err_add k) (φ - 1)
    rw [← add_assoc] at h
    apply le_trans _ h
    by_cases hv : ∃ x ∈ s, level x = k+1
    · obtain ⟨v,hv,he⟩ := hv
      have hs := ih (s.erase v) (fun x hx => hn x (mem_erase.mp hx).2) (by
        intro x hx
        obtain ⟨hx',hx⟩ := mem_erase.mp hx
        have hle := hl x hx
        have hne : level x ≠ level v := fun h => hx' (unique_pos h (hn v hv))
        omega)
      rw [← sum_erase_add _ _ hv,he]
      exact add_le_add hs (le_max_right _ _)
    · have hs := ih s hn (fun x hx =>
        Nat.le_of_lt_succ ((hl x hx).lt_of_ne (fun e => hv ⟨x,hx,e⟩)))
      exact hs.trans (le_add_of_nonneg_right (le_max_left _ _))

/-- A bound for every occupied word, with no sparsity requirement. -/
theorem missing_mass (ht : target Q r ∉ p) (hm : fib (r+3) ≤ mass p) :
    φ^2 * ((fib (r+1):ℝ) - spineMass 0 p) - (φ - 1) ≤ (spares p).card := by
  let S := p.filter fun x => 0 < level x
  have h := err_sum r S (fun _ hx => (mem_filter.mp hx).2) (by
    intro x hx
    have h₁ := level_le x
    have h₂ : level x ≠ r+1 := fun he =>
      ht (unique_pos (y := target Q r) he (Nat.succ_pos r) ▸ (mem_filter.mp hx).1)
    omega)
  have hi := h.trans (add_le_add_right (min_le_right _ _) _)
  have he : (∑ x ∈ S, err (level x)) = (spineMass 2 p:ℝ) - φ^2 * spineMass 0 p := by
    simp only [S,err,spineMass,Nat.cast_sum,mul_sum,sum_sub_distrib,add_zero]
  rw [he,err] at hi
  rw [mass_parts] at hm
  have hm' : (fib (r+3):ℝ) ≤ (spares p).card + (spineMass 2 p:ℝ) := by exact_mod_cast hm
  linarith only [hm',hi]

/-- If the additive inequalities cannot detect a failed delivery,
there must be at least three missing units in the reserve test. -/
theorem pagoda_deficit (hs : Cone H) (hr : ¬ reaches H p)
    (ht : ∀ w, Pagoda H w → w (target Q r) ≤ ∑ x ∈ p, w x) :
    3 + spineMass 0 p ≤ fib (r+1) := by
  obtain ⟨hm,hf⟩ := cover_necessary hs ht
  have hu : reserve H p < fib (r+1) := lt_of_not_ge fun h => hr ((cone_iff hs).mpr ⟨hm,h⟩)
  rw [reserve_parts] at hu
  by_contra! h
  obtain ⟨f,hn,hc,hl⟩ := small_cover (H := H) (S := spares p) (by omega)
  have he : (matchNum H (spares p):ℝ) + 1 + spineMass 0 p ≤ fib (r+1) := by
    exact_mod_cast (by omega : matchNum H (spares p) + 1 + spineMass 0 p ≤ fib (r+1))
  linarith only [he,hl,hf f hn hc]

/-- Every counterexample has an arm of at least three edges and
at least eight occupied spare vertices. -/
theorem pagoda_size (hs : Cone H) (hr : ¬ reaches H p)
    (ht : ∀ w, Pagoda H w → w (target Q r) ≤ ∑ x ∈ p, w x) :
    3 ≤ r ∧ 8 ≤ (spares p).card := by
  have hd := pagoda_deficit hs hr ht
  refine ⟨?_,?_⟩
  · by_contra! h
    have : fib (r+1) ≤ 2 := Nat.fib_mono (show r+1 ≤ 3 by omega)
    omega
  have he : target Q r ∉ p := fun h => hr ⟨p,.refl,h⟩
  have hm := missing_mass he (cover_necessary hs ht).1
  have hd' : (3:ℝ) + spineMass 0 p ≤ fib (r+1) := by exact_mod_cast hd
  have hφ : (3:ℝ) < 2*φ := by
    by_contra! h
    nlinarith only [goldenRatio_sq,h,one_lt_goldenRatio]
  have hc : (7:ℝ) < (spares p).card := by
    linarith only [hm,hφ,goldenRatio_sq,mul_le_mul_of_nonneg_left hd' (sq_nonneg φ)]
  exact_mod_cast hc

/-- With the port included, at least twelve vertices are needed. -/
theorem pagoda_minimum [Fintype Q] (hs : Cone H) (hr : ¬ reaches H p)
    (ht : ∀ w, Pagoda H w → w (target Q r) ≤ ∑ x ∈ p, w x) :
    12 ≤ Fintype.card (Vertex Q r) := by
  obtain ⟨hr',hc⟩ := pagoda_size hs hr ht
  have hu : spares p ⊆ univ.map (Function.Embedding.inl : Q ↪ Vertex Q r) := by
    intro x hx
    have hz := (mem_filter.mp hx).2
    cases x <;> simp [level] at hz ⊢
  have he := card_le_card hu
  rw [card_map,card_univ] at he
  rw [Fintype.card_sum,Fintype.card_fin]
  omega

/-- The two triangles and two isolated spares attain the bound. -/
theorem pagoda_sharp :
    Fintype.card NoPagoda.Node = 12 ∧ Cone NoPagoda.graph ∧
    ¬ reaches NoPagoda.graph NoPagoda.initial ∧
    ∀ w, Pagoda NoPagoda.graph w →
      w (target (Fin 8) 3) ≤ ∑ x ∈ NoPagoda.initial, w x :=
  ⟨by simp [NoPagoda.Node, Vertex],NoPagoda.no_pagoda⟩

#print axioms missing_mass
#print axioms pagoda_size
#print axioms pagoda_minimum
#print axioms pagoda_sharp

end
end EdgeLoss.Delivery
