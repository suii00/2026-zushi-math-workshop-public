module

public import EdgeLoss.Forced

@[expose] public section

/-!
# 問題13　閉近傍の代わりに割当先だけを消すと最大性が壊れる

M の三点 0,1,2 に対し、3,4,5 は三角形で、i+3 は M 内では i のみを避ける。
外側 D の 6,7 は M の全点とだけ隣接する。
-/

namespace EdgeLoss.Forced.Example
open SimpleGraph Finset

abbrev V := Fin 8

def M : Finset V := {0,1,2}
def D : Finset V := {6,7}
def H : Finset V := {0,1,2,3,4,5}

def allowedPair (x y : V) : Prop :=
  (3 ≤ x ∧ x < 6 ∧ 3 ≤ y ∧ y < 6) ∨
  (x < 3 ∧ 3 ≤ y ∧ y.val ≠ x.val + 3)

def graph : SimpleGraph V where
  Adj x y := x ≠ y ∧ (allowedPair x y ∨ allowedPair y x)
  symm := ⟨fun _ _ e => ⟨Ne.symm e.1,e.2.symm⟩⟩
  loopless := ⟨fun _ e => e.1 rfl⟩

instance : DecidableRel graph.Adj := fun x y => by
  change Decidable (x ≠ y ∧ (allowedPair x y ∨ allowedPair y x))
  unfold allowedPair
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem classify : ∀ S : Finset V, 3 ≤ S.card →
    graph.IsIndepSet (S : Set V) → S = M ∨ (D ⊆ S ∧ S.card = 3) := by
  decide +kernel

theorem optimal : MaxIndepOn graph (H ∪ D) M := by
  refine ⟨by decide,by decide,?_⟩
  intro S _ hi
  have : M.card = 3 := by decide
  by_cases h : 3 ≤ S.card
  · rcases classify S h hi with rfl | ⟨_,e⟩ <;> omega
  omega

theorem unique (N : Finset V) (hn : MaxIndepOn graph H N) : N = M := by
  have m := hn.optimal M (by decide) optimal.indep
  rw [show M.card = 3 by decide] at m
  rcases classify N m hn.indep with e | ⟨d,_⟩
  · exact e
  exact absurd (d.trans hn.sub) (by decide)

theorem forced : ∀ x ∈ D, ∀ y ∈ H, graph.Adj x y →
    ∀ N, MaxIndepOn graph H N → y ∈ N := by
  have contacts : ∀ x ∈ D, ∀ y ∈ H, graph.Adj x y → y ∈ M := by decide
  intro x hx y hy e N hn
  rw [unique N hn]
  exact contacts x hx y hy e

/-- Every possible image of an injection of the two endpoints into
M has this failure, even though the hypotheses of match_forced hold. -/
theorem delete_image_fails :
    Disjoint H D ∧ M ⊆ H ∧ graph.IsIndepSet (D : Set V) ∧
      ∀ B : Finset V, B ⊆ M → B.card = D.card →
        ¬ MaxIndepOn graph (H \ B) (M \ B) := by
  have witness : ∀ B ∈ M.powersetCard D.card,
      ∃ x ∈ H \ B, x ∉ M ∧ graph.IsIndepSet (↑(insert x (M \ B)) : Set V) := by
    decide +kernel
  refine ⟨by decide,by decide,by decide,?_⟩
  intro B sub size h
  obtain ⟨x,hx,nx,ind⟩ := witness B (mem_powersetCard.mpr ⟨sub,size⟩)
  have := h.optimal _ (insert_subset hx h.sub) ind
  rw [card_insert_of_notMem (by simp [nx])] at this
  omega

end EdgeLoss.Forced.Example
