module

public import EdgeLoss.AssignedScore
public import EdgeLoss.Terminal

@[expose] public section

/-!
# Returning to the original board

A terminal position on a connected spanning subgraph can be repaired
after adding edges covered by a few vertices. A different argument
starts with a pair of scores for targets that can overlap.
-/

namespace EdgeLoss.TargetRepair
open SimpleGraph Finset Relation AssignedScore Delivery
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
  {I Z P : Finset (Fin n)}

/-- Each occupied vertex has an empty neighbour. -/
def OpenAt (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) : Prop :=
  ∀ x ∈ P, ∃ y, G.Adj x y ∧ y ∉ P

/-- An occupied edge always touches the set Z. -/
def Hit (G : SimpleGraph (Fin n)) (P Z : Finset (Fin n)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, G.Adj x y → x ∈ Z ∨ y ∈ Z

private theorem step (op : OpenAt G P) (hit : Hit G P Z)
    {x u : Fin n} (xp : x ∈ P) (up : u ∈ P) (xu : G.Adj x u) :
    ∃ R, ReflTransGen (Jump G) P R ∧ OpenAt G R ∧ Hit G R (Z.erase x) ∧
      P.card ≤ R.card + 2 := by
  obtain ⟨t,ut,te⟩ := op u up
  let R := insert t ((P.erase x).erase u)
  have j : Jump G P R := jump_fin.mpr ⟨x,u,t,xu,ut,xp,up,te,rfl⟩
  have ne := xu.ne
  have tu := ut.ne
  have cx := card_erase_add_one xp
  have cu := card_erase_add_one (show u ∈ P.erase x from mem_erase.mpr ⟨ne.symm,up⟩)
  by_cases h : ∃ v ∈ (P.erase x).erase u, G.Adj v t
  · obtain ⟨v,hv,vt⟩ := h
    obtain ⟨vu,hv'⟩ := mem_erase.mp hv
    have vx := (mem_erase.mp hv').1
    have cv := card_erase_add_one hv'
    have j' : Jump G R ((P.erase x).erase v) := by
      refine jump_fin.mpr ⟨v,t,u,vt,ut.symm,mem_insert_of_mem hv,mem_insert_self _ _,?_,?_⟩
      · simp [R,tu]
      · ext a
        simp only [R,mem_insert,mem_erase]
        grind
    refine ⟨_,(ReflTransGen.single j).tail j',?_,?_,by omega⟩
    · intro a ha
      have sub := (erase_subset v (P.erase x)).trans (erase_subset x P)
      obtain ⟨b,ab,hb⟩ := op a (sub ha)
      exact ⟨b,ab,fun h => hb (sub h)⟩
    · intro a ha b hb ab
      simp only [mem_erase] at ha hb ⊢
      have := hit a ha.2.2 b hb.2.2 ab
      grind
  · have ct : R.card = ((P.erase x).erase u).card + 1 := by
      apply card_insert_of_notMem
      simp [te]
    refine ⟨_,ReflTransGen.single j,?_,?_,by omega⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha'
      · exact ⟨u,ut.symm,by simp [R,tu]⟩
      · obtain ⟨b,ab,hb⟩ := op a (mem_erase.mp (mem_erase.mp ha').2).2
        have bt : b ≠ t := by rintro rfl; exact h ⟨a,ha',ab⟩
        exact ⟨b,ab,by simp [R,bt,hb]⟩
    · intro a ha b hb ab
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact (ab.ne rfl).elim
      · exact (h ⟨b,hb',ab.symm⟩).elim
      · exact (h ⟨a,ha',ab⟩).elim
      · simp only [mem_erase] at ha' hb' ⊢
        have := hit a ha'.2.2 b hb'.2.2 ab
        grind

theorem repair (op : OpenAt G P) (hit : Hit G P Z) :
    ∃ Q, ReflTransGen (Jump G) P Q ∧ (¬ ∃ R, Jump G Q R) ∧ P.card ≤ Q.card + 2*Z.card := by
  induction e : Z.card using Nat.strong_induction_on generalizing P Z with
  | ind k ih =>
    by_cases h : ∃ x ∈ P, ∃ u ∈ P, G.Adj x u
    case neg =>
      exact ⟨P,.refl,no_jump (fun x hx u hu _ xu => h ⟨x,hx,u,hu,xu⟩),by omega⟩
    have hh : ∃ x ∈ Z, x ∈ P ∧ ∃ u ∈ P, G.Adj x u := by
      obtain ⟨a,ha,b,hb,ab⟩ := h
      exact (hit a ha b hb ab).elim (fun t => ⟨a,t,ha,b,hb,ab⟩) (fun t => ⟨b,t,hb,a,ha,ab.symm⟩)
    obtain ⟨x,hz,hx,u,hu,xu⟩ := hh
    obtain ⟨R,p,op',hit',c⟩ := step op hit hx hu xu
    have := card_erase_add_one hz
    obtain ⟨Q,q,stop,bound⟩ := ih _ (show (Z.erase x).card < k by omega) op' hit' rfl
    exact ⟨Q,p.trans q,stop,by omega⟩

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

/-- Delete only the damaged part of a target. A deleted peg costs
three points. A deleted hole costs at most two. -/
theorem shrink {s : ℤ} (score : LocalGain H univ I s) :
    LocalGain H univ (I \ Z) (s - 3 * (↑(I ∩ Z).card : ℤ)) := by
  obtain ⟨h,hh,B,L,p,l,⟨f,inj,pairs⟩,value⟩ := score
  let M := I \ Z
  let A := L.filter (fun a => f a ∉ Z)
  let D := (B ∩ I) \ M
  have al : A ⊆ L := filter_subset _ _
  have ma : M ⊆ I := sdiff_subset
  have bm : B ∩ M ⊆ B ∩ I := inter_subset_inter_left ma
  have ib : B \ I ⊆ B \ M := sdiff_subset_sdiff (Subset.refl _) ma
  refine ⟨h,hh,B,A,p,al.trans (l.trans ib),⟨f,inj.mono (by exact al),?_⟩,?_⟩
  · intro a ha
    obtain ⟨ai,free,edge⟩ := pairs a (al ha)
    refine ⟨mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp ai).1,(mem_filter.mp ha).2⟩,
      mem_univ _⟩,fun hm => free (bm hm),edge⟩
  · have card : D.card + (L \ A).card ≤ (I ∩ Z).card := by
      have hd : Disjoint D ((L \ A).image f) := by
        refine disjoint_left.mpr fun y hy hi => ?_
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
        exact (pairs a (mem_sdiff.mp ha).1).2.1 (mem_sdiff.mp hy).1
      have su : D ∪ (L \ A).image f ⊆ I ∩ Z := by
        intro y hy
        rcases mem_union.mp hy with hy | hy
        · simp only [D,M,mem_sdiff,mem_inter] at hy ⊢
          grind
        · obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
          have al' := (mem_sdiff.mp ha).1
          exact mem_inter.mpr ⟨(mem_inter.mp (pairs a al').1).1,by
            by_contra hn
            exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨al',hn⟩)⟩
      have c := card_le_card su
      rw [card_union_of_disjoint hd,card_image_of_injOn (inj.mono (by exact sdiff_subset))] at c
      exact c
    have eq : D = (B ∩ I) \ (B ∩ M) := by
      ext
      simp only [D,mem_sdiff,mem_inter]
      grind
    have c := card_sdiff_add_card_eq_card bm
    rw [← eq] at c
    have d := card_sdiff_add_card_eq_card al
    have e := card_sdiff_add_card_inter B I
    have g := card_sdiff_add_card_inter B M
    change s - _ ≤ ((B ∩ M).card : ℤ) - 2 * (B \ M).card + 2 * A.card
    omega

private theorem bound {s : ℤ} (sub : H ≤ G)
    (i : G.IsIndepSet (↑(I \ Z) : Set (Fin n))) (score : LocalGain H univ I s) :
    s ≤ (F G : ℤ) + 3 * (I ∩ Z).card := by
  have k := lift i sub (fun _ _ _ => mem_univ _) (shrink (Z := Z) score)
  simp at k
  omega

/-- Given the two tree plays, the cover of edges inside their targets
is charged only once if it misses the common part of the targets. -/
theorem pair {J : Finset (Fin n)} {s t : ℤ} {a : ℕ} (sub : H ≤ G)
    (i : G.IsIndepSet (↑(I \ Z) : Set (Fin n)))
    (j : G.IsIndepSet (↑(J \ Z) : Set (Fin n)))
    (dis : Disjoint (I ∩ Z) (J ∩ Z)) (first : LocalGain H univ I s)
    (second : LocalGain H univ J t) (total : (a : ℤ) ≤ s + t) :
    a ≤ 2*F G + 3*Z.card := by
  have b := bound sub i first
  have c := bound sub j second
  have m := card_le_card
    (show (I ∩ Z) ∪ (J ∩ Z) ⊆ Z from union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint dis] at m
  omega

end EdgeLoss.TargetRepair
