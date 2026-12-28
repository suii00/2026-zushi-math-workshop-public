import LeanPractice

/-! 問題13。指定された葉から半分を残す。
    公開版 v1.0.0 の盤・得点・同時帰納の結論を使う。証明の対応は Leaf.md。 -/

namespace Leaf29
open FoolsSolitaire Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S A B : Finset V} {z x a b c r s : V}

private theorem path_from_contact (ha : a ∈ A) (hb : b ∈ A) (ab : G.Adj a b)
    (weak : f G A {a} + f G A {b} ≤ alpha G A) :
    ∃ i ∈ A, ∃ j ∈ A, G.Adj a i ∧ G.Adj i j ∧ a ≠ j := by
  by_contra none
  have terminal : Terminal G A {a} := by
    refine ⟨singleton_subset_iff.mpr ha, ?_⟩
    rintro j i d ⟨_,hj,hi,_,_,jd,_,ji,id,_,_,hd⟩
    obtain rfl := mem_singleton.mp hd
    exact none ⟨i,hi,j,hj,id.symm,ji.symm,jd.symm⟩
  obtain ⟨I,ind,eq⟩ := alpha_attained G A
  have smaller : I.card < A.card := by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ind.1,?_⟩)
    rintro rfl
    exact ind.2 a ha b hb ab
  have pos := f_positive (H:={b}) G (singleton_subset_iff.mpr hb)
    ⟨a, by simp [pegs,ha,ab.ne]⟩
  have count := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr ha)
  rw [card_singleton] at count
  rw [terminal.f_eq, pegs] at weak
  omega

/-- 同じ三手を終えた位置から別の二通りの穴集合へ進む。 -/
private theorem fork
    (leaf : LeafAt G S z x) (sa : A ⊆ S \ {z,x}) (sb : B ⊆ S \ {z,x})
    (dis : Disjoint A B) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hr : r ∈ B) (hs : s ∈ B)
    (xa : G.Adj x a) (ab : G.Adj a b) (bc : G.Adj b c) (ac : a ≠ c)
    (xr : G.Adj x r) (rs : G.Adj r s) :
    Reach G S {z} (insert x ({a,c} ∪ {s,r})) ∧
    Reach G S {z} (insert x ({a,c,b} ∪ {s})) := by
  obtain ⟨hz,hx,zx⟩ := leaf.1
  have da := sa ha
  have db := sa hb
  have dc := sa hc
  have dr := sb hr
  have ds := sb hs
  have cross := disjoint_left.mp dis
  have ne₁ := ab.ne
  have ne₂ := bc.ne
  have ne₃ := rs.ne
  have st : Step G S {z} {a,x} :=
    step_single_to_pair ⟨(mem_sdiff.mp da).1,hx,xa.symm⟩ hz (by grind) zx.symm
  have mid : Reach G S {z} {c,b,s,r} := by
    have two : Step G S {a,x} {s,r,a} := by
      apply opening_step rs.symm xr.symm <;> first | grind | rw [jump_eq]; grind
    refine (st.reach.tail two).tail ?_
    apply opening_step bc.symm ab.symm <;> first | grind | rw [jump_eq]; grind
  constructor
  · refine mid.tail ?_
    apply opening_step xa ab <;> first | grind | rw [jump_eq]; grind
  · refine mid.tail ?_
    apply opening_step xa.symm xr <;> first | grind | rw [jump_eq]; grind

private theorem combine {I J : Finset V} (conn : Connected G S) (leaf : LeafAt G S z x)
    (cut : S \ {z,x} = A ∪ B) (apart : Apart G A B)
    (ca : Connected G A) (cb : Connected G B)
    (hi : I ⊆ A) (hj : J ⊆ B) (ni : I.Nonempty) (nj : J.Nonempty)
    (moves : Reach G S {z} (insert x (I ∪ J))) :
    1 + f G A I + f G B J ≤ f G S {z} := by
  have side := (leaf_layout conn leaf).2.1
  rw [cut] at side
  have single : Earn G {z} ∅ 2 := by
    have ind : Independent G {z} (pegs {z} ∅) := by
      simp only [pegs, sdiff_empty]
      refine ⟨Subset.refl _,fun u hu v hv e => e.ne ?_⟩
      grind
    simpa [pegs] using earn_fixed (empty_subset _) ind
  have whole := earn_apart single
    (earn_apart (earn_opt ca hi (.inl ni)) (earn_opt cb hj (.inl nj)) apart) side
  have hz := leaf.1.1
  have zx := leaf.1.2.2.ne
  have sub := union_subset_union hi hj
  have result := earn_after moves (by grind) (by grind) (by grind) whole
  omega

theorem half (conn : Connected G S) (leaf : LeafAt G S z x) :
    alpha G S ≤ 2 * f G S {z} := by
  have size : 2 ≤ S.card := by
    obtain ⟨hz,hx,zx⟩ := leaf.1
    have sub : ({z,x} : Finset V) ⊆ S := by grind
    simpa [zx.ne] using card_le_card sub
  have all : ∀ D : Finset V, Connected G D → 2 ≤ D.card → Bundle G D :=
    fun _ => bundle_of_producers (all_producers G)
  have ih : Below G S := fun D _ cd nd _ => all D cd nd
  by_contra! low
  obtain ⟨two,big⟩ := (all S conn size).2.1.2 z x leaf low
  obtain ⟨A,B,ne,partsEq⟩ := card_eq_two.mp two
  have pa : A ∈ parts G (S \ {z,x}) := by simp [partsEq]
  have pb : B ∈ parts G (S \ {z,x}) := by simp [partsEq]
  obtain ⟨ca,sa,_⟩ := mem_parts_iff.mp pa
  obtain ⟨cb,sb,_⟩ := mem_parts_iff.mp pb
  have cut : S \ {z,x} = A ∪ B := by
    refine Subset.antisymm ?_ (union_subset sa sb)
    intro v hv
    obtain ⟨D,hd,hv⟩ := part_exists G hv
    grind
  have sep := parts_separated G _ A pa B pb ne
  obtain ⟨root,_,_,sum⟩ := leaf_layout conn leaf
  rw [cut,alpha_apart sep] at sum
  have na := big A pa
  have nb := big B pb
  obtain ⟨a,ha,xa⟩ := (rooted_iff.mp root).2 A pa
  obtain ⟨r,hr,xr⟩ := (rooted_iff.mp root).2 B pb
  obtain ⟨s,hs,rs⟩ := connected_neighbor cb nb hr
  have second := letters_edge cb (all B cb nb).1 ⟨hr,hs,rs⟩
  have path : ∃ b ∈ A, ∃ c ∈ A, G.Adj a b ∧ G.Adj b c ∧ a ≠ c := by
    obtain ⟨i,hi,ai⟩ := connected_neighbor ca na ha
    have both := leaf_pair_options conn ih leaf (mem_largeParts.mpr ⟨pa,na⟩)
      (mem_largeParts.mpr ⟨pb,nb⟩) ne cut xa ⟨ha,hi,ai⟩ xr ⟨hr,hs,rs⟩
    exact path_from_contact ha hi ai (by omega)
  obtain ⟨b,hb,c,hc,ab,bc,ac⟩ := path
  obtain ⟨left,right⟩ := fork leaf sa sb sep.1 ha hb hc hr hs xa ab bc ac xr rs
  have score₁ := combine conn leaf cut sep ca cb (I:={a,c}) (J:={s,r})
    (by grind) (by grind) (by simp) (by simp) left
  have score₂ := combine conn leaf cut sep ca cb (I:={a,c,b}) (J:={s})
    (by grind) (by grind) (by simp) (by simp) right
  have q := (all A ca na).2.2.1 a ha c hc b hb ac ab.ne bc.ne'
  have p := paired_scores B cb nb s hs r hr rs.ne'
  unfold Q at q
  omega

end Leaf29

#print axioms Leaf29.half
