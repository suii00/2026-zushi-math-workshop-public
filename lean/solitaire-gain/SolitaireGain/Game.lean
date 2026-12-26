import SolitaireGain.Rules

namespace EdgeLoss
open SimpleGraph Finset Relation
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : Finset V}

theorem le_F {G : SimpleGraph V} {p : Finset V} (h : Finish G p) : p.card ≤ F G :=
  le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem F_le {G : SimpleGraph V} {k : ℕ} (h : ∀ p, Finish G p → p.card ≤ k) :
    F G ≤ k := Finset.sup_le fun p hp => h p (mem_filter.mp hp).2

/-- An empty vertex is still available after every jump. -/
lemma hole_of_finish (hf : Finish G p) : ∃ x, x ∉ p := by
  obtain ⟨⟨v,h⟩,_⟩ := hf
  induction h with
  | refl => exact ⟨v, by simp⟩
  | tail _ hj _ =>
    obtain ⟨x,y,z,_,_,hx,_,hz,rfl⟩ := hj
    exact ⟨x,by simp [show x ≠ z by rintro rfl; contradiction]⟩

/-- An occupied edge propagates occupancy along *every* walk on a board
with no legal jump. Connectivity would leave no hole at all. -/
theorem finish_independent (hc : G.Connected) (hf : Finish G p) :
    G.IsIndepSet (p : Set V) := by
  intro a ha b hb _ hab
  obtain ⟨x,hx⟩ := hole_of_finish hf
  have walk := (reachable_iff_reflTransGen a x).mp (hc.preconnected a x)
  suffices x ∈ p ∧ ∃ y ∈ p, G.Adj y x from hx this.1
  clear hx
  induction walk with
  | refl => exact ⟨ha,b,hb,hab.symm⟩
  | @tail v w _ hvw ih =>
    obtain ⟨hv,u,hu,huv⟩ := ih
    refine ⟨?_,v,hv,hvw⟩
    by_contra hw
    exact hf.2 ⟨_,u,v,w,huv,hvw,hu,hv,hw,rfl⟩

omit [Fintype V] in
theorem no_jump (hp : G.IsIndepSet (p : Set V)) : ¬ ∃ q, Jump G p q := by
  rintro ⟨_,a,b,_,hab,_,ha,hb,_⟩
  exact hp ha hb hab.ne hab

section
variable {n : ℕ} {H : SimpleGraph (Fin n)} {p q : Finset (Fin n)}

lemma jump_fin : Jump H p q ↔
    ∃ a b c, H.Adj a b ∧ H.Adj b c ∧ a ∈ p ∧ b ∈ p ∧ c ∉ p ∧
      q = insert c ((p.erase a).erase b) := by
  unfold Jump
  have h : (fun a b : Fin n => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin n)) := Subsingleton.elim _ _
  rw [h]
end

end EdgeLoss
