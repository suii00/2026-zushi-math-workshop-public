module

public import EdgeLoss.Free

@[expose] public section

/-!
# The capacity with the hub edge retained

Each root with its two leaves contributes at most two occupied vertices.
The hubs and the central vertex form a triangle. Projecting to a single
attachment after deletion retains independence on the path and the core.
-/

namespace EdgeLoss.Gadget

open EdgeLoss.Path Finset
open scoped Classical

variable {l : ℕ} {Q : Type} [Fintype Q] {G : SimpleGraph Q} {A : Set Q}

theorem before_cap (m : ℕ) (hl : Even l) (hp : 2 ≤ l) (hc : G.Connected) (hA : A.Nonempty) :
    F (extended l m G A true) ≤ 4*m + l/2 + 1 + G.indepNum := by
  apply F_le
  intro p h
  have hi := finish_independent (extended_connected (by omega) hc hA) h
  obtain ⟨c,hcA⟩ := hA
  have hs : Independent G c (project p) := by
    apply project_independent
    intro x hx y hy hne he
    apply hi hx hy hne
    apply board_le_extended hcA
    rw [← delete_bridge] at he
    exact (SimpleGraph.deleteEdges_adj.mp he).1
  have hb : bit (project p).1 (hub true) + bit (project p).1 (hub false) ≤ 1 := by
    unfold bit
    split_ifs with hx hy
    · have he : (extended l m G A true).Adj (sp (hub true)) (sp (hub false)) :=
        ⟨c,hcA,.bridge true rfl⟩
      exact (hi (mem_filter.mp hx).2 (mem_filter.mp hy).2 he.ne he).elim
    all_goals decide
  have hr : (∑ i, branchPegs ((project p).2 i)) ≤ 4*m := by
    calc
      _ ≤ ∑ _i : Index m, 2 := by
        apply sum_le_sum
        intro i _
        unfold branchPegs
        cases he : ((project p).2 i).1 with
        | false => simp
        | true => simp [(hs.roots i he).1]
      _ = _ := by simp [Index,Fintype.card_prod]; omega
  have := hub_d hs true
  have := hub_d hs false
  have := internal_bound hs
  have := remote_bound hs
  rw [Nat.even_iff] at hl
  rw [← project_pegs,pegs_parts,gadgetPegs]
  omega

#print axioms before_cap

end EdgeLoss.Gadget
