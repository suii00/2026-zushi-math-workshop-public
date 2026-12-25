module

public import EdgeLoss.MatchNumber
import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

/-! Every minimum vertex cover is saturated by some maximum matching. -/

namespace EdgeLoss.CoverMatch
open SimpleGraph Finset Delivery
open scoped Classical

variable {V : Type} [DecidableEq V] {H : SimpleGraph V} {S T : Finset V} {k l : ℕ}

/-- Remove one specified vertex and its partner. -/
private lemma peel (p : Paired H S k) {x : V} (hx : x ∈ S) :
    ∃ y ∈ S, H.Adj x y ∧ Paired H ((S.erase x).erase y) (k-1) ∧ 0 < k := by
  induction p with
  | empty => simp at hx
  | @step U j a b p e ha hb ih =>
    by_cases xa : x = a
    · subst x
      exact ⟨b,by simp,e,by simpa [ha,hb,e.ne] using p,by omega⟩
    by_cases xb : x = b
    · subst x
      exact ⟨a,by simp,e.symm,by rw [insert_comm]; simpa [ha,hb,e.ne'] using p,by omega⟩
    obtain ⟨y,hy,f,hp,hj⟩ := ih (by simpa [xa,xb] using hx)
    refine ⟨y,by simp [hy],f,?_,by omega⟩
    have hs : (U.erase x).erase y ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
    have eq : ((insert a (insert b U)).erase x).erase y =
        insert a (insert b ((U.erase x).erase y)) := by
      ext i
      simp only [mem_erase,mem_insert]
      grind
    rw [eq,show j+1-1 = j-1+1 by omega]
    exact hp.step e (fun h => ha (hs h)) (fun h => hb (hs h))

/-- Retain the first support and at least the second cardinality. -/
theorem extend (p : Paired H S k) (q : Paired H T l) :
    ∃ U ⊆ S ∪ T, S ⊆ U ∧ ∃ j, Paired H U j ∧ l ≤ j := by
  induction k using Nat.strong_induction_on generalizing S T l with
  | ind k ih =>
    by_cases h : S ⊆ T
    · exact ⟨T,subset_union_right,h,l,q,le_rfl⟩
    obtain ⟨x,hx,xt⟩ := not_subset.mp h
    obtain ⟨y,hy,e,r,hk⟩ := peel p hx
    let W := T.erase y
    obtain ⟨D,hD,hw⟩ := match_attained H W
    have bound : l ≤ matchNum H W + 1 :=
      (q.le_match (Subset.refl _)).trans (match_erase H T y)
    obtain ⟨U,hu,hs,j,hj,ge⟩ := ih (k-1) (by omega) r hw
    have xu : x ∉ U := by
      intro h'
      rcases mem_union.mp (hu h') with h | h
      · exact notMem_erase _ _ (mem_erase.mp h).2
      · exact xt (mem_erase.mp (hD h)).2
    have yu : y ∉ U := by
      intro h'
      rcases mem_union.mp (hu h') with h | h
      · exact notMem_erase _ _ h
      · exact notMem_erase _ _ (hD h)
    refine ⟨insert x (insert y U),?_,?_,j+1,hj.step e xu yu,by omega⟩
    · exact insert_subset (mem_union_left _ hx) (insert_subset (mem_union_left _ hy)
        (hu.trans (union_subset_union ((erase_subset _ _).trans (erase_subset _ _))
        (hD.trans (erase_subset _ _)))))
    · intro z hz
      by_cases zx : z = x
      · simp [zx]
      by_cases zy : z = y
      · simp [zy]
      exact mem_insert_of_mem (mem_insert_of_mem (hs (by simp [zx,zy,hz])))

private lemma attach {ι : Type} (p : Paired H S k) (x y : ι → V)
    (ix : Function.Injective x) (iy : Function.Injective y)
    (xs : ∀ a, x a ∉ S) (ys : ∀ a, y a ∉ S)
    (xy : ∀ a b, x a ≠ y b) (edges : ∀ a, H.Adj (x a) (y a)) (U : Finset ι) :
    Paired H (U.image x ∪ U.image y ∪ S) (k + U.card) := by
  induction U using Finset.induction_on with
  | empty => simpa
  | @insert a U hu ih =>
    have h₁ : x a ∉ U.image x ∪ U.image y ∪ S := by
      simp [mem_image,ix.eq_iff,hu,xs,fun b => (xy a b).symm]
    have h₂ : y a ∉ U.image x ∪ U.image y ∪ S := by
      simp [mem_image,iy.eq_iff,hu,ys,fun b => xy b a]
    convert ih.step (edges a) h₁ h₂ using 1
    · ext v
      simp only [image_insert,mem_insert,mem_union]
      tauto
    · rw [card_insert_of_notMem hu,Nat.add_assoc]

variable [Fintype V]

/-- An independent subset of the complement of a maximum independent
set can be injected along edges into that set. -/
theorem assign {I X : Finset V}
    (hi : H.IsIndepSet (I : Set V))
    (best : ∀ U : Finset V, H.IsIndepSet (U : Set V) → U.card ≤ I.card)
    (hx : H.IsIndepSet (X : Set V)) (out : X ⊆ Iᶜ) :
    ∃ f : X → V, Function.Injective f ∧ ∀ a, f a ∈ I ∧ H.Adj a (f a) := by
  let fam : X → Finset V := fun a => I.filter (H.Adj a)
  suffices h : ∀ U : Finset X, U.card ≤ (U.biUnion fam).card by
    obtain ⟨f,hf,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' fam).mp h
    exact ⟨f,hf,fun a => mem_filter.mp (he a)⟩
  intro U
  let A : Finset V := U.image Subtype.val
  let B := U.biUnion fam
  have ax : A ⊆ X := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    exact a.property
  have bi : B ⊆ I := by
    intro v hv
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp h).1
  have apart : Disjoint A (I \ B) := disjoint_left.mpr fun v hv h =>
    mem_compl.mp (out (ax hv)) (mem_sdiff.mp h).1
  have noCross : ∀ x ∈ A, ∀ y ∈ I \ B, ¬ H.Adj x y := by
    intro x h y hy e
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨yi,yb⟩ := mem_sdiff.mp hy
    exact yb (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨yi,e⟩⟩)
  have independent : H.IsIndepSet ((A ∪ (I \ B) : Finset V) : Set V) := by
    intro x px y py ne e
    rcases mem_union.mp px with ox | ix
    · rcases mem_union.mp py with oy | iy
      · exact hx (ax ox) (ax oy) ne e
      · exact noCross x ox y iy e
    rcases mem_union.mp py with oy | iy
    · exact noCross y oy x ix e.symm
    · exact hi (mem_sdiff.mp ix).1 (mem_sdiff.mp iy).1 ne e
  have h := best _ independent
  have eq : A.card = U.card := card_image_of_injective U Subtype.val_injective
  rw [card_union_of_disjoint apart,eq,card_sdiff_of_subset bi] at h
  change U.card ≤ B.card
  omega

/-- For each maximum independent set, a maximum matching can expose
only vertices of the specified set. No connectivity is needed. -/
theorem saturate {I : Finset V}
    (hi : H.IsIndepSet (I : Set V))
    (best : ∀ U : Finset V, H.IsIndepSet (U : Set V) → U.card ≤ I.card) :
    ∃ U, Iᶜ ⊆ U ∧ Paired H U (matchNum H univ) := by
  obtain ⟨S,hs,p⟩ := match_attained H Iᶜ
  let X := Iᶜ \ S
  have out : X ⊆ Iᶜ := sdiff_subset
  have hx : H.IsIndepSet (X : Set V) := by
    intro x h y j _ e
    have m := p.step e (mem_sdiff.mp h).2 (mem_sdiff.mp j).2
    have bad := m.le_match (insert_subset (out h) (insert_subset (out j) hs))
    omega
  obtain ⟨f,hf,good⟩ := assign hi best hx out
  have avoid (x : X) : f x ∉ S := fun h => mem_compl.mp (hs h) (good x).1
  have dis (x y : X) : (x : V) ≠ f y :=
    fun he => mem_compl.mp (out x.property) (he.symm ▸ (good y).1)
  have m := attach p (fun x : X => (x : V)) f Subtype.val_injective hf
    (fun x => (mem_sdiff.mp x.property).2) avoid dis (fun x => (good x).2) univ
  obtain ⟨T,_,q⟩ := match_attained H univ
  obtain ⟨U,_,hU,k,hk,le⟩ := extend m q
  refine ⟨U,?_,le.antisymm (hk.le_match (subset_univ _)) ▸ hk⟩
  intro x hx
  apply hU
  by_cases h : x ∈ S
  · exact mem_union_right _ h
  have h' : x ∈ X := mem_sdiff.mpr ⟨hx,h⟩
  exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨⟨x,h'⟩,mem_univ _,rfl⟩))


/-- Separate the internal edges from the edges with exactly one
endpoint outside the independent set. -/
private theorem split {I : Finset V} (hi : H.IsIndepSet (I : Set V))
    (p : Paired H S k) :
    ∃ D ⊆ S ∩ Iᶜ, ∃ b, Paired H D b ∧ b+k = (S ∩ Iᶜ).card ∧
      ∃ f : V → V, Set.InjOn f ↑((S ∩ Iᶜ) \ D) ∧
        ∀ x ∈ (S ∩ Iᶜ) \ D, f x ∈ S ∩ I ∧ H.Adj x (f x) := by
  induction p with
  | empty => exact ⟨∅,empty_subset _,0,.empty,by simp,id,by simp,by simp⟩
  | @step U j x y p e hx hy ih =>
    obtain ⟨D,sub,b,pd,c,f,hf,adj⟩ := ih
    have cross : ∀ u v : V, u ∉ U → v ∉ U → H.Adj u v → u ∉ I → v ∈ I →
        ∃ D ⊆ insert u (insert v U) ∩ Iᶜ, ∃ b, Paired H D b ∧
        b+(j+1) = (insert u (insert v U) ∩ Iᶜ).card ∧
        ∃ f : V → V, Set.InjOn f ↑((insert u (insert v U) ∩ Iᶜ) \ D) ∧
          ∀ z ∈ (insert u (insert v U) ∩ Iᶜ) \ D,
            f z ∈ insert u (insert v U) ∩ I ∧ H.Adj z (f z) := by
      intro u v hu hv edge ou iv
      have eq : insert u (insert v U) ∩ Iᶜ = insert u (U ∩ Iᶜ) := by
        ext a
        simp only [mem_insert,mem_inter,mem_compl]
        grind
      rw [eq]
      refine ⟨D,sub.trans (subset_insert _ _),b,pd,?_,fun z => if z = u then v else f z,?_,?_⟩
      · rw [card_insert_of_notMem (by simp [hu])]
        omega
      · intro z hz w hw he
        have hz' : z = u ∨ z ∈ (U ∩ Iᶜ) \ D := by
          simp only [mem_coe,mem_sdiff,mem_insert] at hz ⊢
          tauto
        have hw' : w = u ∨ w ∈ (U ∩ Iᶜ) \ D := by
          simp only [mem_coe,mem_sdiff,mem_insert] at hw ⊢
          tauto
        have nv (a : V) (ha : a ∈ (U ∩ Iᶜ) \ D) : f a ≠ v := by
          have h := (mem_inter.mp (adj a ha).1).1
          exact fun eq => hv (eq ▸ h)
        by_cases zu : z = u <;> by_cases wu : w = u
        · exact zu.trans wu.symm
        · simp only [zu,ite_true,wu,ite_false] at he
          exact (nv w (hw'.resolve_left wu) he.symm).elim
        · simp only [zu,ite_false,wu,ite_true] at he
          exact (nv z (hz'.resolve_left zu) he).elim
        · simp only [zu,ite_false,wu] at he
          exact hf (hz'.resolve_left zu) (hw'.resolve_left wu) he
      · intro z hz
        by_cases zu : z = u
        · simpa [zu,iv] using edge
        obtain ⟨a,d⟩ := mem_sdiff.mp hz
        obtain ⟨m,r⟩ := adj z (mem_sdiff.mpr ⟨(mem_insert.mp a).resolve_left zu,d⟩)
        have ⟨h₁,h₂⟩ := mem_inter.mp m
        simp [zu,h₁,h₂,r]
    by_cases xi : x ∈ I
    · have yo : y ∉ I := fun yi => hi xi yi e.ne e
      rw [insert_comm x y]
      exact cross y x hy hx e.symm yo xi
    by_cases yi : y ∈ I
    · exact cross x y hx hy e xi yi
    have eq : insert x (insert y U) ∩ Iᶜ = insert x (insert y (U ∩ Iᶜ)) := by
      ext z
      simp only [mem_insert,mem_inter,mem_compl]
      grind
    rw [eq]
    have h : D ⊆ U := sub.trans inter_subset_left
    refine ⟨insert x (insert y D),insert_subset_insert x (insert_subset_insert y sub),
      b+1,pd.step e (fun t => hx (h t)) (fun t => hy (h t)),?_,f,?_,?_⟩
    · rw [card_insert_of_notMem (by simp [e.ne,hx]),card_insert_of_notMem (by simp [hy])]
      omega
    · apply hf.mono
      intro z hz
      simp only [mem_coe,mem_sdiff,mem_insert] at hz ⊢
      tauto
    · intro z hz
      have hz' : z ∈ (U ∩ Iᶜ) \ D := by
        simp only [mem_sdiff,mem_insert] at hz ⊢
        tauto
      obtain ⟨a,r⟩ := adj z hz'
      exact ⟨mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp a).1),
        (mem_inter.mp a).2⟩,r⟩

/-- Exactly t internal pairs suffice, where t is the gap between
the minimum vertex cover number and the maximum matching number.
All remaining cover vertices have distinct neighbours in I. -/
theorem decompose {I : Finset V}
    (hi : H.IsIndepSet (I : Set V))
    (best : ∀ U : Finset V, H.IsIndepSet (U : Set V) → U.card ≤ I.card) :
    ∃ D ⊆ Iᶜ, ∃ t, Paired H D t ∧ t + matchNum H univ = Iᶜ.card ∧
      ∃ f : V → V, Set.InjOn f ↑(Iᶜ \ D) ∧
        ∀ x ∈ Iᶜ \ D, f x ∈ I ∧ H.Adj x (f x) := by
  obtain ⟨S,hs,p⟩ := saturate hi best
  have r := split hi p
  rw [inter_eq_right.mpr hs] at r
  obtain ⟨D,hD,t,q,eq,f,hf,h⟩ := r
  exact ⟨D,hD,t,q,eq,f,hf,fun x hx => ⟨(mem_inter.mp (h x hx).1).2,(h x hx).2⟩⟩

omit [Fintype V] in
private theorem join (p : Paired H S k) (q : Paired H T l) (dis : Disjoint S T) :
    Paired H (S ∪ T) (k+l) := by
  induction q with
  | empty => simpa
  | @step U j x y q e hx hy ih =>
    have xs : x ∉ S := fun h => disjoint_left.mp dis h (by simp)
    have ys : y ∉ S := fun h => disjoint_left.mp dis h (by simp)
    have d : Disjoint S U := dis.mono_right
      ((subset_insert y U).trans (subset_insert x _))
    rw [union_insert,union_insert,← Nat.add_assoc]
    exact (ih d).step e (by simp [xs,hx]) (by simp [ys,hy])

/-- Conversely, deleting the endpoints of l disjoint edges to
obtain a König–Egerváry graph requires at least the gap. -/
theorem necessary {I D J : Finset V}
    (best : ∀ U : Finset V, H.IsIndepSet (U : Set V) → U.card ≤ I.card)
    (pd : Paired H D l) (hj : H.IsIndepSet (J : Set V))
    (eq : J.card + matchNum H Dᶜ = Dᶜ.card) : Iᶜ.card ≤ l + matchNum H univ := by
  obtain ⟨T,sub,q⟩ := match_attained H Dᶜ
  have dis : Disjoint D T := disjoint_left.mpr fun _ hd ht => mem_compl.mp (sub ht) hd
  have := (join pd q dis).le_match (subset_univ _)
  have bj := best _ hj
  rw [card_compl] at eq ⊢
  rw [pd.size] at eq
  omega


end EdgeLoss.CoverMatch
