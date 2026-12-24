module

public import EdgeLoss.Prepare
public import EdgeLoss.Play
public import EdgeLoss.Endgame

@[expose] public section

/-! The cost inequality gives genuine plays. In fact every inclusion-maximal
independent set is reachable as a final position. -/

namespace EdgeLoss
open SimpleGraph Finset Relation
open scoped Classical goldenRatio

private lemma finish_reversed {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {I : Finset V} {x : V} (hi : H.IsIndepSet (I : Set V))
    (hp : ReflTransGen (Jump H) ({x} : Finset V)ᶜ I) : Finish H I := by
  refine ⟨⟨x,?_⟩,no_jump hi⟩
  convert hp using 1
  ext; simp

variable {n b : ℕ} {H : SimpleGraph (Fin n)} {T : Finset (Fin n)}
  (hb : 5 ≤ b) (ht : T.card < n) (hc : H.Connected)
  (hdeg : ∀ x ∉ T, 60*b ≤ (Tᶜ.filter (H.Adj x)).card)
  (hcut : ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card → ∃ x ∈ A, ∃ y ∈ B, H.Adj x y)
  (hcost : (6:ℝ)+5*(∑ v ∈ T, φ ^ depth H T v) ≤ b)

include hb ht hc hdeg hcut hcost

theorem reach_maximal {I : Finset (Fin n)}
    (hI : Maximal (fun J : Finset (Fin n) => H.IsIndepSet (J : Set (Fin n))) I) :
    Finish H I := by
  have h : 6 + ∑ v ∈ T, Cost.M (depth H T v) ≤ b := by
    exact_mod_cast (Cost.total_cost_bound T (depth H T)).trans hcost
  obtain ⟨p,hp,hr⟩ := prepare hb ht hdeg hcut hI
  obtain ⟨q,hq,hready,hd,_⟩ := clear_set hb hdeg hcut hc ht T (Subset.refl _) (hr.weaken (by omega))
  obtain ⟨h₁,h₂⟩ := hready
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Tᶜ \ q).card by omega)
  obtain ⟨hxt,hxq⟩ := mem_sdiff.mp hx
  obtain ⟨v,hv⟩ := endgame hb ht hdeg hcut hd (by omega) ⟨x,mem_compl.mp hxt,hxq⟩
  have back := reverse_play ((hp.trans hq).trans hv)
  rw [compl_compl] at back
  exact finish_reversed hI.1 back

theorem reach_maximum {I : Finset (Fin n)}
    (hi : H.IsIndepSet (I : Set (Fin n))) (hI : I.card = H.indepNum) :
    Finish H I := by
  apply reach_maximal hb ht hc hdeg hcut hcost
  refine ⟨hi,?_⟩
  intro J hJ hsub
  exact (eq_of_subset_of_card_le hsub (hJ.card_le_indepNum.trans_eq hI.symm)).ge

theorem clearance : F H = H.indepNum := by
  obtain ⟨I,hi,hI⟩ := exists_isNIndepSet_indepNum (G := H)
  exact le_antisymm (F_le_indepNum hc) (hI ▸ le_F (reach_maximum hb ht hc hdeg hcut hcost hi hI))

#print axioms reach_maximal
#print axioms clearance
end EdgeLoss
