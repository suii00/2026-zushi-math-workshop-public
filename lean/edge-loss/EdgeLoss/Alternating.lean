module
public import EdgeLoss.MatchNumber

@[expose] public section

/-! The short augmenting path exclusion and the count of charges.
The oriented tree, the two-play score and the projection onto copies
remain separate inputs to the proof in Alternating.md. -/

namespace EdgeLoss.Alternating

open SimpleGraph Finset Delivery

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Finset V}

/-- The two free ends next to a matched edge must coincide. Removing
the edge from the given maximum matching supplies the residual pairing. -/
theorem free_ends {a b p q : V} (ab : G.Adj a b) (pa : G.Adj p a)
    (bq : G.Adj b q) (ha : a ∈ S) (hb : b ∈ S) (hp : p ∉ S) (hq : q ∉ S)
    (rest : Paired G ((S.erase a).erase b) (matchNum G univ - 1)) : p = q := by
  by_contra ne
  have sub : (S.erase a).erase b ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have first := rest.step pa (fun h => hp (sub h)) (by simp)
  have bp : b ≠ p := by rintro rfl; exact hp hb
  have qa : q ≠ a := by rintro rfl; exact hq ha
  have second := first.step bq (by simp [bp, ab.ne']) (by simp [Ne.symm ne,qa,hq])
  have bound := second.le_match (subset_univ _)
  omega

/-- Each extra charge picks a child pair. The pairing precludes a
second charge at that child. The two images fit into the nonroot pairs. -/
theorem count {ι : Type} [DecidableEq ι] (pairs extra : Finset ι)
    (a b p : ι → V) (child : ι → ι)
    (inside : extra ⊆ pairs) (down : ∀ i ∈ extra, child i ∈ pairs)
    (inj : Set.InjOn child ↑extra)
    (edge : ∀ i ∈ extra, G.Adj (a i) (b i))
    (covered : ∀ i ∈ extra, a i ∈ S ∧ b i ∈ S)
    (residual : ∀ i ∈ extra, Paired G ((S.erase (a i)).erase (b i)) (matchNum G univ - 1))
    (free : ∀ i ∈ extra, p i ∉ S)
    (first : ∀ i ∈ extra, G.Adj (b i) (p i))
    (second : ∀ i ∈ extra, G.Adj (p i) (a (child i)))
    (distinct : ∀ i ∈ extra, child i ∈ extra → p i ≠ p (child i)) :
    extra.card ≤ pairs.card / 2 := by
  have dis : Disjoint extra (extra.image child) := by
    apply Finset.disjoint_left.mpr
    intro j hj hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact distinct i hi hj (free_ends (edge _ hj) (second i hi) (first _ hj)
      (covered _ hj).1 (covered _ hj).2 (free i hi) (free _ hj) (residual _ hj))
  have bound := card_le_card (union_subset inside (image_subset_iff.mpr down))
  rw [card_union_of_disjoint dis,card_image_of_injOn inj] at bound
  omega

theorem ratio {α τ ν d r : ℤ} (third : 3*d ≤ 2*α) (neighbours : d ≤ ν)
    (score : 6*d ≤ 4*τ+r) (pairs : 2*r ≤ τ-ν) :
    53*d ≤ 18*(α+τ) ∧ (r ≤ 3 ∨ τ-ν ≤ 7 → 3*d ≤ α+τ) := by
  omega

theorem finite {α τ ν D r : ℤ} (third : 3*D ≤ 2*α) (neighbours : D ≤ ν)
    (score : 6*D ≤ 4*τ+r-1) (nonroot : 2*r ≤ τ-ν-1) :
    53*D+6 ≤ 18*(α+τ) ∧ (r ≤ 4 ∨ τ-ν ≤ 10 → 3*D ≤ α+τ) := by
  omega

end EdgeLoss.Alternating
