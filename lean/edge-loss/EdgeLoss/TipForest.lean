module

public import EdgeLoss.Forced
public import EdgeLoss.StarForest

@[expose] public section

/-!
# 問題13　親を決めた道の先端から森を得る

D は道の先端の集合、M は選択点を含む最大独立集合。各先端 x には、親を決めた時刻 t x と、
その時点の未処理集合 H x およびその中の最大独立集合 N x がある。
仮の親が必要なら、全体に孤立点を一つ加えたグラフを用いる。
-/

namespace EdgeLoss.StarForest
open SimpleGraph Finset EdgeLoss.Forced
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D M : Finset V}

/-- A collection of paths with distinct, pairwise independent tips
in D. The stages need only be comparable by time. The parent of x must
be forced at that stage, which must still contain all later tips. -/
theorem tip_forest (p : V → V) (t : V → ℕ) (H N : V → Finset V)
    (ind : G.IsIndepSet (D : Set V)) (dis : Disjoint M D)
    (opt : ∀ x ∈ D, MaxIndepOn G (H x) (N x))
    (sub : ∀ x ∈ D, N x ⊆ M)
    (later : ∀ x ∈ D, ∀ y ∈ D, t x ≤ t y → y ∈ H x)
    (forced : ∀ x ∈ D, ∀ L, MaxIndepOn G (H x) L → p x ∈ L) :
    ∃ b : V → V, (∀ x ∈ D, (b x ∈ M ∧ G.Adj x (b x)) ∧ b x ≠ p x) ∧
      Set.InjOn (fun x => s(p x,b x)) (D : Set V) ∧ (selected D p b).IsAcyclic := by
  let A := fun x => M.filter (G.Adj x)
  have surplus : Surplus D (fun x => insert (p x) (A x)) := by
    intro J sj ne
    obtain ⟨x,xj,minimal⟩ := J.exists_min_image t ne
    have xd := sj xj
    have contained : J ⊆ H x := fun y yj => later x xd y (sj yj) (minimal y yj)
    have hi : G.IsIndepSet (J : Set V) := fun _ a _ b => ind (sj a) (sj b)
    have bound := (opt x xd).forced_surplus contained hi (dis.mono (sub x xd) sj)
      (forced x xd)
    apply bound.trans
    apply card_le_card
    refine insert_subset (mem_biUnion.mpr ⟨x,xj,mem_insert_self _ _⟩) ?_
    intro z hz
    obtain ⟨zn,y,yj,yz⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨y,yj,mem_insert_of_mem (mem_filter.mpr ⟨sub x xd zn,yz⟩)⟩
  simpa only [A,mem_filter] using choose_forest surplus

end EdgeLoss.StarForest
