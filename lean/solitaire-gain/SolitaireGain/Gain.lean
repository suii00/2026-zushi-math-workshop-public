import SolitaireGain.Repair

namespace EdgeLoss
open SimpleGraph Finset Relation
open scoped Classical

namespace TargetRepair
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {Z : Finset (Fin n)}

/-- If all the new edges meet Z, adding them costs at most two pegs
per vertex of Z, regardless of the degrees in either graph. -/
theorem adding (hn : 2 ≤ n) (hc : H.Connected) (sub : H ≤ G)
    (hit : ∀ x y, G.Adj x y → ¬ H.Adj x y → x ∈ Z ∨ y ∈ Z) :
    F H ≤ F G + 2*Z.card := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  apply F_le
  intro P hp
  have hi := finish_independent hc hp
  have o : OpenAt G P := by
    intro x hx
    obtain ⟨y,hy⟩ := hc.preconnected.exists_adj_of_nontrivial x
    exact ⟨y,sub hy,fun yp => hi hx yp hy.ne hy⟩
  have z : Hit G P Z := fun x hx y hy e => hit x y e (hi hx hy e.ne)
  obtain ⟨Q,play,stop,bound⟩ := repair o z
  obtain ⟨⟨h,start⟩,_⟩ := hp
  have lifted : Jump H ≤ Jump G := by
    rintro p q ⟨a,b,c,ab,bc,ap,bp,cp,hq⟩
    exact ⟨a,b,c,sub ab,sub bc,ap,bp,cp,hq⟩
  have hf : Finish G Q := ⟨⟨h,(ReflTransGen.mono lifted _ _ start).trans play⟩,stop⟩
  exact bound.trans (Nat.add_le_add_right (le_F hf) _)

end TargetRepair

/-- Deleting one edge while preserving connectivity increases the maximum
terminal count by at most two, with the starting hole free on both boards. -/
theorem gain_le_two {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n))
    (hn : 2 ≤ n) (he : e ∈ G.edgeSet) (hc : (G.deleteEdges {e}).Connected) :
    F (G.deleteEdges {e}) ≤ F G + 2 := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hit : ∀ x y, G.Adj x y → ¬ (G.deleteEdges {s(a,b)}).Adj x y →
        x ∈ ({a} : Finset (Fin n)) ∨ y ∈ ({a} : Finset (Fin n)) := by
      intro x y hxy h
      have eq : s(x,y) = s(a,b) := by
        by_contra ne
        exact h (deleteEdges_adj.mpr ⟨hxy,ne⟩)
      have ha : a ∈ s(x,y) := eq.symm ▸ Sym2.mem_mk_left a b
      simpa only [mem_singleton, eq_comm (a := a)] using Sym2.mem_iff.mp ha
    simpa using TargetRepair.adding hn hc (deleteEdges_le _) hit

end EdgeLoss
