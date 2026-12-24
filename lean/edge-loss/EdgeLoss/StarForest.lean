module

public import Mathlib

@[expose] public section

/-!
# 問題13　指定された中心から各集合に一本ずつ、閉路を作らず辺を引く

一点分の余裕を持つ Hall 条件を保って、集合を二点ずつに縮める。
各段階で今回の中心を避ける完全な割当を取り、その色の辺だけを確定する。
後の段階では、確定した辺のどちらを代表点にしてもよい。
-/

namespace EdgeLoss.StarForest
open Finset SimpleGraph
open scoped Classical

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V] {A : ι → Finset V}
  {I J K : Finset ι} {a b : ι → V}

/-- Every nonempty subfamily meets at least one more vertex than its size. -/
def Surplus (I : Finset ι) (A : ι → Finset V) : Prop :=
  ∀ J ⊆ I, J.Nonempty → J.card + 1 ≤ (J.biUnion A).card

omit [DecidableEq ι] in
/-- Even after deleting an arbitrary vertex x from every set, Hall's
condition holds and all colours have distinct representatives. -/
theorem Surplus.avoiding (h : Surplus I A) (x : V) :
    ∃ f : ι → V, Set.InjOn f (I : Set ι) ∧ ∀ i ∈ I, f i ∈ A i ∧ f i ≠ x := by
  let t := fun i : I => (A i).erase x
  have hall (S : Finset I) : S.card ≤ (S.biUnion t).card := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    let J := S.image Subtype.val
    have sub : J ⊆ I := by
      intro j hj
      obtain ⟨v,_,rfl⟩ := mem_image.mp hj
      exact v.property
    have bound := h J sub ⟨i,mem_image_of_mem _ hi⟩
    have incl : J.biUnion A ⊆ insert x (S.biUnion t) := by
      intro y hy
      obtain ⟨j,hj,yj⟩ := mem_biUnion.mp hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
      by_cases yx : y = x
      · exact mem_insert.mpr (.inl yx)
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨v,hv,mem_erase.mpr ⟨yx,yj⟩⟩)
    have := bound.trans ((card_le_card incl).trans (card_insert_le _ _))
    have : J.card = S.card := card_image_of_injective _ Subtype.val_injective
    omega
  obtain ⟨g,hg,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let f : ι → V := fun i => if hi : i ∈ I then g ⟨i,hi⟩ else x
  have onI (i) (hi : i ∈ I) : f i = g ⟨i,hi⟩ := by simp [f,hi]
  refine ⟨f,?_,?_⟩
  · intro i hi j hj eq
    rw [onI i hi,onI j hj] at eq
    exact congrArg Subtype.val (hg eq)
  intro i hi
  rw [onI i hi]
  exact (mem_erase.mp (mem ⟨i,hi⟩)).symm

/-- A failed union bound can be read back in the original family,
even if that family did not satisfy the surplus condition. After
freezing i with a matching avoiding x, no violation can involve i. -/
theorem obstruction {f : ι → V} {i : ι} {x : V}
    (inj : Set.InjOn f (I : Set ι)) (mem : ∀ j ∈ I, f j ∈ A j ∧ f j ≠ x)
    (sj : J ⊆ I) (small : (J.biUnion (Function.update A i {x,f i})).card ≤ J.card) :
    i ∉ J ∧ J.biUnion (Function.update A i {x,f i}) = J.biUnion A := by
  by_cases ij : i ∈ J
  case neg =>
    refine ⟨ij,biUnion_congr rfl fun j hj => ?_⟩
    exact Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
  let B := Function.update A i {x,f i}
  have assigned {j} (hj : j ∈ I) : f j ∈ B j := by
    by_cases ji : j = i
    · simp [B,ji]
    simpa [B,ji] using (mem j hj).1
  have sub : insert x (J.image f) ⊆ J.biUnion B := by
    refine insert_subset (mem_biUnion.mpr ⟨i,ij,by simp [B]⟩) ?_
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_biUnion.mpr ⟨j,hj,assigned (sj hj)⟩
  have nx : x ∉ J.image f := by
    intro hx
    obtain ⟨j,hj,eq⟩ := mem_image.mp hx
    exact (mem j (sj hj)).2 eq
  have bound := card_le_card sub
  rw [card_insert_of_notMem nx,card_image_of_injOn (inj.mono (show (J : Set ι) ⊆ I from sj))] at bound
  exact (Nat.not_succ_le_self _ (bound.trans small)).elim

/-- Freeze one colour. The new family still has the surplus property. -/
theorem Surplus.shrink (h : Surplus I A) {i : ι} (hi : i ∈ I) (x : V) :
    ∃ y ∈ A i, y ≠ x ∧ Surplus I (Function.update A i {x,y}) := by
  obtain ⟨f,inj,mem⟩ := h.avoiding x
  refine ⟨f i,(mem i hi).1,(mem i hi).2,?_⟩
  intro J sj ne
  by_contra! small
  have eq := (obstruction inj mem sj (Nat.le_of_lt_succ small)).2
  rw [eq] at small
  exact small.not_ge (h J sj ne)

/-- Process any prescribed subset of the indices. An unprocessed
set is left unchanged, while a processed one is replaced by its edge. -/
private lemma shrink_some (h : Surplus I A) (a : ι → V) (K : Finset ι) (sub : K ⊆ I) :
    ∃ b : ι → V, (∀ i ∈ K, b i ∈ A i ∧ b i ≠ a i) ∧
      Surplus I (fun i => if i ∈ K then {a i,b i} else A i) := by
  induction K using Finset.induction_on with
  | empty => exact ⟨a,by simp,by simpa⟩
  | @insert i K ni ih =>
    obtain ⟨hi,sk⟩ := insert_subset_iff.mp sub
    obtain ⟨b,hb,prev⟩ := ih sk
    obtain ⟨y,yi,ne,next⟩ := prev.shrink hi (a i)
    simp [ni] at yi
    refine ⟨Function.update b i y,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | jk
      · simpa using And.intro yi ne
      have ji : j ≠ i := by rintro rfl; contradiction
      simpa [Function.update_of_ne ji] using hb j jk
    convert next using 1
    funext j
    by_cases e : j = i
    · simp [e]
    simp [e]

/-- For each i choose a point of A i, different from the prescribed
centre a i. The chosen pairs retain the surplus condition. This works
even if a centre does not belong to its original set. -/
theorem choose_pairs (h : Surplus I A) (a : ι → V) :
    ∃ b : ι → V, (∀ i ∈ I, b i ∈ A i ∧ b i ≠ a i) ∧
      Surplus I (fun i => {a i,b i}) := by
  obtain ⟨b,hb,prev⟩ := shrink_some h a I (Subset.refl _)
  refine ⟨b,hb,?_⟩
  intro J sj ne
  have step := prev J sj ne
  convert step using 2
  exact biUnion_congr rfl fun i hi => by simp [sj hi]

/-- The graph of the selected unordered pairs, with all other
vertices left isolated. -/
def selected (I : Finset ι) (a b : ι → V) : SimpleGraph V :=
  fromEdgeSet ((fun i => s(a i,b i)) '' (I : Set ι))

/-- In particular a pair cannot be selected twice, even in reverse order. -/
theorem distinct (h : Surplus I (fun i => {a i,b i})) :
    Set.InjOn (fun i => s(a i,b i)) (I : Set ι) := by
  intro i hi j hj eq
  by_contra ne
  have bound := h {i,j} (insert_subset hi (singleton_subset_iff.mpr hj)) (insert_nonempty _ _)
  have same : ({a i,b i} : Finset V) = {a j,b j} := by
    rcases Sym2.eq_iff.mp eq with ⟨e,f⟩ | ⟨e,f⟩
    · rw [e,f]
    ext x; simp [e,f,or_comm]
  rw [card_pair ne,biUnion_insert,singleton_biUnion,same,union_self] at bound
  have := card_insert_le (a j) ({b j} : Finset V)
  rw [card_singleton] at this
  omega

omit [DecidableEq ι] in
/-- The vertices of a cycle of length r would be covered by at least
r of the selected pairs, contradicting the surplus condition. -/
theorem acyclic (h : Surplus I (fun i => {a i,b i})) :
    (selected I a b).IsAcyclic := by
  intro v p hp
  let J := I.filter fun i => s(a i,b i) ∈ p.edges
  have sub : p.edges.toFinset ⊆ J.image (fun i => s(a i,b i)) := by
    intro e he
    have ep := List.mem_toFinset.mp he
    have es := p.edges_subset_edgeSet ep
    rw [selected,edgeSet_fromEdgeSet] at es
    obtain ⟨i,hi,rfl⟩ := es.1
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,ep⟩,rfl⟩
  have lower : p.length ≤ J.card := by
    have s := (card_le_card sub).trans card_image_le
    rwa [List.toFinset_card_of_nodup hp.isCircuit.isTrail.edges_nodup,p.length_edges] at s
  have tail {x} (hx : x ∈ p.support) : x ∈ p.support.tail := by
    rcases p.mem_support_iff.mp hx with rfl | last
    · exact Walk.end_mem_tail_support hp.not_nil
    exact last
  have verts : J.biUnion (fun i => {a i,b i}) ⊆ p.support.tail.toFinset := by
    intro x hx
    obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
    have ie := (mem_filter.mp hi).2
    apply List.mem_toFinset.mpr
    apply tail
    simp only [mem_insert,mem_singleton] at xi
    rcases xi with rfl | rfl
    · exact p.fst_mem_support_of_mem_edges ie
    exact p.snd_mem_support_of_mem_edges ie
  have upper := (card_le_card verts).trans (List.toFinset_card_le _)
  rw [List.length_tail,p.length_support] at upper
  have := hp.three_le_length
  have := h J (filter_subset _ _) (card_pos.mp (by omega))
  omega

/-- The centre may be any prescribed vertex. The union condition
is imposed on the sets after adjoining their respective centres. -/
theorem choose_forest (h : Surplus I (fun i => insert (a i) (A i))) :
    ∃ b : ι → V, (∀ i ∈ I, b i ∈ A i ∧ b i ≠ a i) ∧
      Set.InjOn (fun i => s(a i,b i)) (I : Set ι) ∧ (selected I a b).IsAcyclic := by
  obtain ⟨b,mem,ok⟩ := choose_pairs h a
  refine ⟨b,?_,distinct ok,acyclic ok⟩
  intro i hi
  obtain ⟨bi,ne⟩ := mem i hi
  exact ⟨(mem_insert.mp bi).resolve_left ne,ne⟩

/-- The condition is also necessary. For a subfamily J, all its
edges survive in the graph induced by the corresponding union. -/
theorem forest_iff : Surplus I (fun i => insert (a i) (A i)) ↔
    ∃ b : ι → V, (∀ i ∈ I, b i ∈ A i ∧ b i ≠ a i) ∧
      Set.InjOn (fun i => s(a i,b i)) (I : Set ι) ∧ (selected I a b).IsAcyclic := by
  refine ⟨choose_forest,?_⟩
  rintro ⟨b,hb,inj,forest⟩ J sj ne
  let S : Set V := ↑(J.biUnion fun i => insert (a i) (A i))
  let x : J → S := fun i =>
    ⟨a i,mem_biUnion.mpr ⟨i,i.property,mem_insert_self _ _⟩⟩
  let y : J → S := fun i =>
    ⟨b i,mem_biUnion.mpr ⟨i,i.property,mem_insert_of_mem (hb i (sj i.property)).1⟩⟩
  let G := (selected I a b).induce S
  have edge (i : J) : s(x i,y i) ∈ G.edgeSet := by
    apply G.mem_edgeSet.mpr
    apply induce_adj.mpr
    exact (fromEdgeSet_adj _).mpr ⟨⟨i,sj i.property,rfl⟩,(hb i (sj i.property)).2.symm⟩
  let g : J → G.edgeSet := fun i => ⟨s(x i,y i),edge i⟩
  have distinctEdges : Function.Injective g := by
    intro i j eq
    apply Subtype.ext
    apply inj (sj i.property) (sj j.property)
    exact congrArg (Sym2.map (fun v : S => v.val)) (congrArg Subtype.val eq)
  have inst : Nonempty S := by
    obtain ⟨i,hi⟩ := ne
    exact ⟨x ⟨i,hi⟩⟩
  have lo := Nat.card_le_card_of_injective g distinctEdges
  have up := (forest.induce S).ncard_edgeSet_add_one_le_card
  rw [Nat.card_coe_set_eq G.edgeSet,Nat.card_eq_fintype_card,Fintype.card_coe] at lo
  rw [Nat.card_coe_set_eq] at up
  unfold S at up
  rw [Set.ncard_coe_finset] at up
  exact (Nat.add_le_add_right lo 1).trans up

end EdgeLoss.StarForest
