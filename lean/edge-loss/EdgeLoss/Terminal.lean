module

public import EdgeLoss.Game

@[expose] public section

namespace EdgeLoss
open SimpleGraph Finset Relation
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {p q : Finset V}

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

lemma F_le_subgraph_indepNum (hc : G.Connected) {H : SimpleGraph V} (hle : H ≤ G) :
    F G ≤ H.indepNum := by
  apply F_le
  intro p hp
  have hi : H.IsIndepSet (p : Set V) :=
    fun _ hx _ hy hne h => finish_independent hc hp hx hy hne (hle h)
  exact hi.card_le_indepNum

theorem F_le_indepNum (hc : G.Connected) : F G ≤ G.indepNum :=
  F_le_subgraph_indepNum hc le_rfl

theorem loss_forces_defect {k : ℕ} (hk : 0 < k) (h : Loss k G) :
    ∃ e ∈ G.edgeSet, (G.deleteEdges {e}).Connected ∧
      F (G.deleteEdges {e}) < (G.deleteEdges {e}).indepNum := by
  obtain ⟨hc,e,he,hd,hs⟩ := h
  exact ⟨e,he,hd,lt_of_lt_of_le (Nat.lt_add_of_pos_right hk)
    (hs.trans (F_le_subgraph_indepNum hc (deleteEdges_le _)))⟩

#print axioms finish_independent
#print axioms loss_forces_defect
end EdgeLoss
