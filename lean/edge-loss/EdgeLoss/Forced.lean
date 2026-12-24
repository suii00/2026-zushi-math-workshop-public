module

public import Mathlib

@[expose] public section

/-!
# 問題13　独立な端点から最大独立集合への割当

H の外の独立な点集合 D を加えても独立数が増えなければ、
D を H の任意の最大独立集合の点に隣接辺で単射として割り当てられる。
像 B の閉近傍を削ると、最大独立集合から B を取り去ったものが残る。
-/

namespace EdgeLoss.Forced
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {H D M B N : Finset V}

/-- A maximum independent set in the induced graph on H, with the
original vertex type retained throughout. -/
structure MaxIndepOn (G : SimpleGraph V) (H M : Finset V) : Prop where
  sub : M ⊆ H
  indep : G.IsIndepSet (M : Set V)
  optimal : ∀ N : Finset V, N ⊆ H → G.IsIndepSet (N : Set V) → N.card ≤ M.card

variable [DecidableEq V]

/-- Remove B and all its neighbours from H. -/
noncomputable def away (G : SimpleGraph V) (H B : Finset V) : Finset V :=
  H.filter (fun x => x ∉ B ∧ ∀ b ∈ B, ¬ G.Adj x b)

@[simp] theorem mem_away {x : V} :
    x ∈ away G H B ↔ x ∈ H ∧ x ∉ B ∧ ∀ b ∈ B, ¬ G.Adj x b :=
  mem_filter

private theorem combine (hm : G.IsIndepSet (M : Set V)) (hn : G.IsIndepSet (N : Set V))
    (sep : ∀ x ∈ M, ∀ y ∈ N, ¬ G.Adj x y) : G.IsIndepSet (↑(M ∪ N) : Set V) := by
  intro x hx y hy ne xy
  rcases mem_union.mp hx with xm | xn <;> rcases mem_union.mp hy with ym | yn
  · exact hm xm ym ne xy
  · exact sep x xm y yn xy
  · exact sep y ym x xn xy.symm
  exact hn xn yn ne xy

theorem MaxIndepOn.restrict (h : MaxIndepOn G (H ∪ D) M) (sub : M ⊆ H) :
    MaxIndepOn G H M :=
  ⟨sub,h.indep,fun N hn => h.optimal N (hn.trans subset_union_left)⟩

/-- Deleting one vertex common to all optima preserves optimality
of the remaining set. This need not hold for several such vertices. -/
theorem MaxIndepOn.erase_forced {p : V} (h : MaxIndepOn G H M)
    (must : ∀ N, MaxIndepOn G H N → p ∈ N) :
    MaxIndepOn G (H.erase p) (M.erase p) := by
  refine ⟨erase_subset_erase _ h.sub,
    fun _ a _ b => h.indep (mem_erase.mp a).2 (mem_erase.mp b).2,?_⟩
  intro S hs hi
  have spare := card_erase_add_one (must M h)
  by_contra! large
  have opt : MaxIndepOn G H S := ⟨hs.trans (erase_subset _ _),hi,
    fun N hn ind => (h.optimal N hn ind).trans (by omega)⟩
  exact notMem_erase p H (hs (must S opt))

/-- Count the forced vertex only once, even if it neighbours D.
After removing it, all of D must still have at least |D| neighbours
in the chosen maximum independent set. -/
theorem MaxIndepOn.forced_surplus {p : V} (h : MaxIndepOn G H M)
    (sub : D ⊆ H) (hi : G.IsIndepSet (D : Set V)) (dis : Disjoint M D)
    (must : ∀ N, MaxIndepOn G H N → p ∈ N) :
    D.card + 1 ≤ (insert p (M.filter (fun y => ∃ x ∈ D, G.Adj x y))).card := by
  let Y := insert p (M.filter (fun y => ∃ x ∈ D, G.Adj x y))
  have pm := must M h
  have ym : Y ⊆ M := insert_subset pm (filter_subset _ _)
  have ps : p ∉ D := disjoint_left.mp dis pm
  have sep : ∀ x ∈ D, ∀ y ∈ M \ Y, ¬ G.Adj x y := by
    intro x hx y hy xy
    obtain ⟨ym,ny⟩ := mem_sdiff.mp hy
    exact ny (mem_insert_of_mem (mem_filter.mpr ⟨ym,x,hx,xy⟩))
  have ind : G.IsIndepSet (↑(D ∪ (M \ Y)) : Set V) :=
    combine hi (fun _ a _ b => h.indep (mem_sdiff.mp a).1 (mem_sdiff.mp b).1) sep
  have rest : D ∪ (M \ Y) ⊆ H.erase p := by
    refine subset_erase.mpr ⟨union_subset sub (sdiff_subset.trans h.sub),?_⟩
    simp [ps,Y]
  have bound := (h.erase_forced must).optimal _ rest ind
  rw [card_union_of_disjoint (dis.symm.mono_right sdiff_subset)] at bound
  have := card_sdiff_add_card_eq_card ym
  have := card_erase_add_one pm
  change D.card + 1 ≤ Y.card
  omega

/-- Hall's inequality follows by replacing the neighbours of any
subfamily of D in M by that subfamily itself. -/
theorem MaxIndepOn.matching (h : MaxIndepOn G (H ∪ D) M) (sub : M ⊆ H)
    (dis : Disjoint H D) (hi : G.IsIndepSet (D : Set V)) :
    ∃ f : D → V, Function.Injective f ∧ ∀ x, f x ∈ M ∧ G.Adj x.val (f x) := by
  let t := fun x : D => M.filter (G.Adj x.val)
  have hall (S : Finset D) : S.card ≤ (S.biUnion t).card := by
    let X := S.image Subtype.val
    let Y := S.biUnion t
    have xd : X ⊆ D := by
      intro x hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      exact v.property
    have ym : Y ⊆ M := by
      intro y hy
      obtain ⟨x,_,e⟩ := mem_biUnion.mp hy
      exact (mem_filter.mp e).1
    have sep : ∀ x ∈ X, ∀ y ∈ M \ Y, ¬ G.Adj x y := by
      intro x hx y hy xy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      obtain ⟨ym,ny⟩ := mem_sdiff.mp hy
      exact ny (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨ym,xy⟩⟩)
    have ind : G.IsIndepSet (↑(X ∪ (M \ Y)) : Set V) :=
      combine (fun _ a _ b => hi (xd a) (xd b))
        (fun _ a _ b => h.indep (mem_sdiff.mp a).1 (mem_sdiff.mp b).1) sep
    have rest : M \ Y ⊆ H := sdiff_subset.trans sub
    have bound := h.optimal _ (union_subset (xd.trans subset_union_right)
      (rest.trans subset_union_left)) ind
    rw [card_union_of_disjoint (dis.symm.mono xd rest)] at bound
    have sx : X.card = S.card := card_image_of_injective _ Subtype.val_injective
    have := card_sdiff_add_card_eq_card ym
    change S.card ≤ Y.card
    omega
  obtain ⟨f,hf,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f,hf,fun x => mem_filter.mp (hmem x)⟩

theorem MaxIndepOn.separated (h : MaxIndepOn G H M) (hb : B ⊆ M) :
    ∀ x ∈ M \ B, ∀ b ∈ B, ¬ G.Adj x b :=
  fun _ hx _ b e => h.indep (mem_sdiff.mp hx).1 (hb b) e.ne e

theorem MaxIndepOn.rest (h : MaxIndepOn G H M) (hb : B ⊆ M) :
    M \ B ⊆ away G H B := by
  intro x hx
  obtain ⟨xm,xb⟩ := mem_sdiff.mp hx
  exact mem_away.mpr ⟨h.sub xm,xb,h.separated hb x hx⟩

/-- Every independent set in H outside the closed neighbourhood can
be augmented by all of B. -/
theorem MaxIndepOn.residual (h : MaxIndepOn G H M) (hb : B ⊆ M) :
    MaxIndepOn G (away G H B) (M \ B) := by
  refine ⟨h.rest hb,fun _ a _ b => h.indep (mem_sdiff.mp a).1 (mem_sdiff.mp b).1,?_⟩
  intro S hs hi
  have sb : Disjoint S B := disjoint_left.mpr fun _ a => (mem_away.mp (hs a)).2.1
  have sep : ∀ x ∈ S, ∀ b ∈ B, ¬ G.Adj x b := fun _ a => (mem_away.mp (hs a)).2.2
  have sh : S ⊆ H := fun _ a => (mem_away.mp (hs a)).1
  have bound := h.optimal _ (union_subset sh (hb.trans h.sub))
    (combine hi (fun _ a _ b => h.indep (hb a) (hb b)) sep)
  rw [card_union_of_disjoint sb] at bound
  have := card_sdiff_add_card_eq_card hb
  omega

/-- If B can be included in a maximum independent set, then every
optimum outside its closed neighbourhood extends back to an optimum. -/
theorem MaxIndepOn.restore (h : MaxIndepOn G H M) (hb : B ⊆ M)
    (hn : MaxIndepOn G (away G H B) N) : MaxIndepOn G H (N ∪ B) := by
  have ns : N ⊆ H := fun _ a => (mem_away.mp (hn.sub a)).1
  have nb : Disjoint N B := disjoint_left.mpr fun _ a => (mem_away.mp (hn.sub a)).2.1
  have sep : ∀ x ∈ N, ∀ b ∈ B, ¬ G.Adj x b := fun _ a => (mem_away.mp (hn.sub a)).2.2
  refine ⟨union_subset ns (hb.trans h.sub),
    combine hn.indep (fun _ a _ b => h.indep (hb a) (hb b)) sep,?_⟩
  intro S hs hi
  have := h.optimal S hs hi
  have := hn.optimal _ (h.rest hb) (h.residual hb).indep
  rw [card_union_of_disjoint nb]
  have := card_sdiff_add_card_eq_card hb
  omega

/-- The forced-neighbour hypothesis lets the same image B be used
simultaneously for *all* maximum independent sets in H. -/
theorem match_forced (h : MaxIndepOn G (H ∪ D) M) (sub : M ⊆ H) (dis : Disjoint H D)
    (hi : G.IsIndepSet (D : Set V))
    (must : ∀ x ∈ D, ∀ y ∈ H, G.Adj x y → ∀ N, MaxIndepOn G H N → y ∈ N) :
    ∃ f : D → V, Function.Injective f ∧ (∀ x, f x ∈ M ∧ G.Adj x.val (f x)) ∧
      let B := univ.image f
      B ⊆ M ∧ B.card = D.card ∧ (M \ B).card + D.card = M.card ∧
      (∀ x ∈ M \ B, ∀ b ∈ B, ¬ G.Adj x b) ∧
      MaxIndepOn G (away G H B) (M \ B) ∧
      ∀ N, MaxIndepOn G H N ↔ B ⊆ N ∧ MaxIndepOn G (away G H B) (N \ B) := by
  obtain ⟨f,hf,adj⟩ := h.matching sub dis hi
  let B := univ.image f
  have all (N) (hn : MaxIndepOn G H N) : B ⊆ N := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact must x x.property _ (sub (adj x).1) (adj x).2 N hn
  have opt := h.restrict sub
  have bm := all M opt
  have size : B.card = D.card := by simp [B, card_image_of_injective _ hf]
  refine ⟨f,hf,adj,bm,size,by rw [← size]; exact card_sdiff_add_card_eq_card bm,
    opt.separated bm,opt.residual bm,?_⟩
  intro N
  constructor
  · exact fun hn => ⟨all N hn,hn.residual (all N hn)⟩
  rintro ⟨bn,rest⟩
  have restored := opt.restore bm rest
  rw [sdiff_union_of_subset bn] at restored
  exact restored

end EdgeLoss.Forced
