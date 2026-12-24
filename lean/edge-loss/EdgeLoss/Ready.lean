module

public import EdgeLoss.Geometry
public import EdgeLoss.Terminal

@[expose] public section

/-! Store enough vacant core vertices in advance. A jump can fill at most
one of them and increases the total number of holes by just one. -/

namespace EdgeLoss
open SimpleGraph Finset Relation
open scoped Classical
variable {n b r : ℕ} {H : SimpleGraph (Fin n)} {T p q : Finset (Fin n)}

def Ready (T : Finset (Fin n)) (b r : ℕ) (p : Finset (Fin n)) : Prop :=
  r + 2 ≤ (Tᶜ \ p).card ∧ (pᶜ).card + r ≤ 5*b

lemma jump_fin : Jump H p q ↔
    ∃ a b c, H.Adj a b ∧ H.Adj b c ∧ a ∈ p ∧ b ∈ p ∧ c ∉ p ∧
      q = insert c ((p.erase a).erase b) := by
  unfold Jump
  have h : (fun a b : Fin n => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin n)) := Subsingleton.elim _ _
  rw [h]

lemma holes_le (hj : Jump H p q) : (qᶜ).card ≤ (pᶜ).card + 1 := by
  obtain ⟨u,v,w,_,_,_,_,hw,rfl⟩ := jump_fin.mp hj
  have hs : (insert w ((p.erase u).erase v))ᶜ ⊆ insert u (insert v (pᶜ.erase w)) := by
    intro x
    simp only [mem_compl, mem_insert, mem_erase]
    tauto
  have h₁ := card_le_card hs
  have h₂ := card_insert_le u (insert v (pᶜ.erase w))
  have h₃ := card_insert_le v (pᶜ.erase w)
  have h₄ := card_erase_of_mem (mem_compl.mpr hw)
  have h₅ := card_pos.mpr (show pᶜ.Nonempty from ⟨w,mem_compl.mpr hw⟩)
  apply h₁.trans
  omega

lemma Ready.step (h : Ready T b (r+1) p) (hj : Jump H p q) : Ready T b r q := by
  have h₁ := holes_le hj
  obtain ⟨u,v,w,_,_,_,_,_,rfl⟩ := jump_fin.mp hj
  have hs : Tᶜ \ p ⊆ insert w (Tᶜ \ insert w ((p.erase u).erase v)) := by
    intro x
    simp only [mem_sdiff, mem_insert, mem_erase]
    tauto
  have h₂ := card_le_card hs
  have h₃ := card_insert_le w (Tᶜ \ insert w ((p.erase u).erase v))
  refine ⟨?_,by unfold Ready at h; omega⟩
  suffices r + 2 ≤ (Tᶜ \ insert w ((p.erase u).erase v)).card from this
  unfold Ready at h
  omega

lemma Ready.weaken {s : ℕ} (h : Ready T b r p) (hs : s ≤ r) : Ready T b s p := by
  unfold Ready at *
  omega

end EdgeLoss
