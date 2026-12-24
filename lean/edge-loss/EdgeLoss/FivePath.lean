module

public import EdgeLoss.Terminal

@[expose] public section

namespace EdgeLoss.DiameterFour
open SimpleGraph Relation Finset

private theorem path_diam (n : ℕ) : (pathGraph (n+1)).diam = n := by
  have hc := connected_pathGraph_add_one n
  apply le_antisymm
  · obtain ⟨u,v,h⟩ := (pathGraph (n+1)).exists_dist_eq_diam
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist u v
    have nodup := (p.isPath_of_length_eq_dist hp).support_nodup
    have hb := card_le_univ p.support.toFinset
    rw [List.toFinset_card_of_nodup nodup,p.length_support,Fintype.card_fin,hp,h] at hb
    omega
  · have aux {u v : Fin (n+1)} (p : (pathGraph (n+1)).Walk u v) :
        v.val ≤ u.val + p.length := by
      induction p with
      | nil => simp
      | cons e p ih =>
        rw [SimpleGraph.Walk.length_cons]
        have := pathGraph_adj.mp e
        omega
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist 0 (Fin.last n)
    have h := aux p
    rw [Fin.val_last,Fin.val_zero,zero_add,hp] at h
    exact h.trans (dist_le_diam (connected_iff_ediam_ne_top.mp hc))

private lemma last {V : Type} [Fintype V] {G : SimpleGraph V} {p : Finset V}
    (h : Finish G p) (small : p.card+1 < Fintype.card V) :
    ∃ a ∉ p, ∃ b ∉ p, G.Adj a b := by
  classical
  obtain ⟨⟨x,play⟩,_⟩ := h
  cases play with
  | refl =>
    rw [card_erase_of_mem (mem_univ x),card_univ] at small
    omega
  | tail _ hj =>
    obtain ⟨a,b,c,ab,_,ha,hb,hc,rfl⟩ := hj
    exact ⟨a,by simp [show a ≠ c by rintro rfl; contradiction],
      b,by simp [show b ≠ c by rintro rfl; contradiction],ab⟩

/-- A diameter-four counterexample proved directly from Jump, without
assuming the numerical formula for diameter-four trees. -/
theorem five_path :
    (pathGraph 5).IsTree ∧ (pathGraph 5).diam = 4 ∧
    (pathGraph 5).indepNum = 3 ∧ F (pathGraph 5) = 2 := by
  have hc := connected_pathGraph_add_one 4
  have classify : ∀ S : Finset (Fin 5), (pathGraph 5).IsIndepSet (S : Set (Fin 5)) →
      3 ≤ S.card → S = {0,2,4} := by decide +kernel
  refine ⟨isTree_pathGraph_add_one 4,path_diam 4,?_,?_⟩
  · obtain ⟨S,hs,he⟩ := (pathGraph 5).exists_isNIndepSet_indepNum
    have hi : (pathGraph 5).IsIndepSet (↑({0,2,4} : Finset (Fin 5)) : Set (Fin 5)) := by decide
    have hh := hi.card_le_indepNum
    rw [show ({0,2,4} : Finset (Fin 5)).card = 3 by decide] at hh
    rw [← he, classify S hs (he.symm ▸ hh)]
    decide
  apply le_antisymm
  · apply F_le
    intro S h
    by_contra! big
    have eq := classify S (finish_independent hc h) big
    subst S
    obtain ⟨a,ha,b,hb,ab⟩ := last h (by decide)
    have no : ∀ a ∉ ({0,2,4} : Finset (Fin 5)), ∀ b ∉ ({0,2,4} : Finset (Fin 5)),
        ¬ (pathGraph 5).Adj a b := by decide
    exact no a ha b hb ab
  have m₁ : Jump (pathGraph 5) (univ.erase 1) {0,1,4} :=
    ⟨3,2,1,by decide,by decide,by decide,by decide,by decide,by
      ext v; simp only [mem_insert,mem_singleton,mem_erase,mem_univ]; fin_cases v <;> decide⟩
  have m₂ : Jump (pathGraph 5) {0,1,4} {2,4} :=
    ⟨0,1,2,by decide,by decide,by decide,by decide,by decide,by
      ext v; simp only [mem_insert,mem_singleton,mem_erase]; fin_cases v <;> decide⟩
  have h : Finish (pathGraph 5) {2,4} :=
    ⟨⟨1,by convert (ReflTransGen.single m₁).tail m₂ using 1; ext; simp⟩,no_jump (by decide)⟩
  exact (show 2 ≤ ({2,4} : Finset (Fin 5)).card by decide).trans (le_F h)

#print axioms five_path
end EdgeLoss.DiameterFour
