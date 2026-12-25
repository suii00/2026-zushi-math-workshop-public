module

public import EdgeLoss.Complement

@[expose] public section

/-!
# Reserved holes on an arbitrary graph

The target M is independent. Among the occupied vertices outside M, L
has an assignment of distinct empty neighbours in M. No independence
assumption is made on L. Extra losses can only be charged to a matching
of edges outside M incident with the original unassigned pegs.
-/

namespace EdgeLoss.AssignedScore
open SimpleGraph Finset Relation Delivery EdgeLoss.Complement
open scoped Classical

variable {n : ℕ} {H : SimpleGraph (Fin n)}
  {M P X L : Finset (Fin n)}

private theorem clear (hm : H.IsIndepSet (M : Set (Fin n)))
    (ps : P ⊆ M) (out : X ⊆ Mᶜ) (sub : L ⊆ X) (ass : Assigned H M P L) :
    ∃ A B, ReflTransGen (Jump H) (P ∪ X) (A ∪ B) ∧
      H.IsIndepSet (A : Set (Fin n)) ∧ Disjoint A B ∧
      P.card ≤ (A ∩ M).card ∧ B ⊆ X \ L := by
  induction he : L.card using Nat.strong_induction_on generalizing P X L with
  | ind k ih =>
    by_cases h : ∃ c ∈ L, ∃ a ∈ P ∪ X, H.Adj a c
    · obtain ⟨c,hc,a,ha,ac⟩ := h
      obtain ⟨f,inj,holes⟩ := ass
      obtain ⟨im,free,adj⟩ := holes c hc
      have empty : f c ∉ X := fun hx => mem_compl.mp (out hx) im
      have cm : c ∉ M := mem_compl.mp (out (sub hc))
      have cp : c ∉ P := fun h => cm (ps h)
      let P' := insert (f c) (P.erase a)
      let X' := (X.erase c).erase a
      let L' := (L.erase c).erase a
      have ps' : P' ⊆ M := insert_subset im ((erase_subset _ _).trans ps)
      have xs : X' ⊆ X := (erase_subset _ _).trans (erase_subset _ _)
      have ls : L' ⊆ L.erase c := erase_subset _ _
      have sub' : L' ⊆ X' := by
        intro x hx
        simp only [X',L',mem_erase] at *
        grind
      have ass' : Assigned H M P' L' := by
        refine ⟨f,inj.mono (ls.trans (erase_subset _ _)),?_⟩
        intro x hx
        obtain ⟨ne,hl⟩ := mem_erase.mp (ls hx)
        obtain ⟨ok,unocc,e⟩ := holes x hl
        refine ⟨ok,?_,e⟩
        intro hp
        rcases mem_insert.mp hp with eq | hx'
        · exact ne (inj hl hc eq)
        · exact unocc (mem_erase.mp hx').2
      have step : Jump H (P ∪ X) (P' ∪ X') := by
        refine ⟨a,c,f c,ac,adj,ha,mem_union_right _ (sub hc),by simp [free,empty],?_⟩
        ext x
        simp only [P',X',mem_insert,mem_erase,mem_union]
        grind
      have gain : P.card ≤ P'.card := by
        unfold P'
        rw [card_insert_of_notMem (by simp [free])]
        by_cases pa : a ∈ P
        · exact (card_erase_add_one pa).ge
        rw [erase_eq_of_notMem pa]
        omega
      have dec := (card_le_card ls).trans_lt (card_erase_lt_of_mem hc)
      obtain ⟨A,B,path,hi,dis,score,rem⟩ :=
        ih _ (show L'.card < k by omega) ps' (xs.trans out) sub' ass' rfl
      refine ⟨A,B,path.head step,hi,dis,gain.trans score,rem.trans ?_⟩
      intro x hx
      simp only [mem_sdiff,mem_erase,X',L'] at *
      grind
    refine ⟨P ∪ L,X \ L,?_,?_,?_,?_,Subset.refl _⟩
    · have eq : P ∪ L ∪ (X \ L) = P ∪ X := by
        ext x
        simp only [mem_union,mem_sdiff]
        grind
      rw [eq]
    · intro x hx y hy ne e
      rcases mem_union.mp hx with px | lx
      · rcases mem_union.mp hy with py | ly
        · exact hm (ps px) (ps py) ne e
        · exact h ⟨_,ly,_,mem_union_left _ px,e⟩
      · have ys : P ∪ L ⊆ P ∪ X := union_subset_union (Subset.refl _) sub
        exact h ⟨_,lx,_,ys hy,e.symm⟩
    · refine disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨xm,xl⟩ := mem_sdiff.mp hy
      exact (mem_union.mp hx).elim (fun xp => mem_compl.mp (out xm) (ps xp)) xl
    · exact card_le_card (fun _ hx => mem_inter.mpr ⟨mem_union_left _ hx, ps hx⟩)

/-- A score guaranteed by any assignment, even with arbitrarily many
edges among the pegs outside the target independent set. -/
theorem finish (hm : H.IsIndepSet (M : Set (Fin n)))
    (ps : P ⊆ M) (out : X ⊆ Mᶜ) (sub : L ⊆ X) (ass : Assigned H M P L) :
    ∃ p, ReflTransGen (Jump H) (P ∪ X) p ∧ (¬ ∃ q, Jump H p q) ∧
      P.card ≤ p.card + (X \ L).card + matchNum (incidentGraph H (X \ L)) Mᶜ := by
  obtain ⟨A,B,path,hi,dis,score,rem⟩ := clear hm ps out sub ass
  have extB : B ⊆ Mᶜ := rem.trans (sdiff_subset.trans out)
  have contact : Contacts H M B Mᶜ :=
    fun _ im _ bj _ ic _ => ⟨extB bj,mem_compl.mpr (fun h => hm im h ic.ne ic)⟩
  obtain ⟨p,play,stop,count⟩ := contact_play_on (G := incidentGraph H (X \ L))
    hi dis contact (fun _ hx _ e => ⟨e,Or.inl (rem hx)⟩)
  have := card_le_card rem
  exact ⟨p,path.trans play,stop,by omega⟩

theorem double (hm : H.IsIndepSet (M : Set (Fin n)))
    (ps : P ⊆ M) (out : X ⊆ Mᶜ) (sub : L ⊆ X) (ass : Assigned H M P L) :
    ∃ p, ReflTransGen (Jump H) (P ∪ X) p ∧ (¬ ∃ q, Jump H p q) ∧
      P.card + 2*L.card ≤ p.card + 2*X.card := by
  obtain ⟨p,play,stop,bound⟩ := finish hm ps out sub ass
  have charge := incident_charge (H := H) (J := X \ L) (M := M)
    (P := X \ L) (D := ∅) (U := Mᶜ) (by simp) (by simp)
    (fun _ hx _ _ _ => Or.inl (mem_inter.mp hx).1)
  have zero := match_double H ∅
  simp only [card_empty] at zero
  have := card_sdiff_add_card_eq_card sub
  exact ⟨p,play,stop,by omega⟩


/-- A table entry witnessed by real moves on S. The vertex type of T
is that of the host graph, with unused vertices isolated. -/
def LocalGain (T : SimpleGraph (Fin n)) (S M : Finset (Fin n)) (s : ℤ) : Prop :=
  ∃ h ∈ S, ∃ B L : Finset (Fin n), ReflTransGen (Jump T) (S.erase h) B ∧
    L ⊆ B \ M ∧ Assigned T (M ∩ S) (B ∩ M) L ∧
    s ≤ ((B ∩ M).card : ℤ) - 2 * (B \ M).card + 2 * L.card

variable {T : SimpleGraph (Fin n)} {S B : Finset (Fin n)}

private lemma fillOutside (sub : T ≤ H) (inside : ∀ x y, T.Adj x y → x ∈ S)
    {h : Fin n} (hs : h ∈ S) (play : ReflTransGen (Jump T) (S.erase h) B) :
    B ⊆ S ∧ ReflTransGen (Jump H) (univ.erase h) (B ∪ Sᶜ) := by
  induction play with
  | refl =>
    refine ⟨erase_subset _ _, ?_⟩
    have eq : S.erase h ∪ Sᶜ = univ.erase h := by
      ext x
      simp only [mem_union,mem_erase,mem_compl,mem_univ]
      grind
    rw [eq]
  | @tail b q _ step ih =>
    obtain ⟨a,c,d,ac,cd,ha,hc,hd,rfl⟩ := jump_fin.mp step
    have ds := inside _ _ cd.symm
    have aa := ih.1 ha
    have cc := ih.1 hc
    refine ⟨insert_subset ds (((erase_subset _ _).trans (erase_subset _ _)).trans ih.1),
      ih.2.tail (jump_fin.mpr ⟨a,c,d,sub ac,sub cd,mem_union_left _ ha,mem_union_left _ hc,
        by simp [hd,ds],?_⟩)⟩
    ext x
    simp only [mem_union,mem_insert,mem_erase,mem_compl]
    grind

theorem lift (hm : H.IsIndepSet (M : Set (Fin n))) (sub : T ≤ H)
    (inside : ∀ x y, T.Adj x y → x ∈ S) {s : ℤ} (score : LocalGain T S M s) :
    s + (M \ S).card ≤ (F H : ℤ) + 2 * (Sᶜ \ M).card := by
  obtain ⟨h,hs,B,L,play,subset,⟨f,inj,pairs⟩,value⟩ := score
  obtain ⟨bs,extended⟩ := fillOutside sub inside hs play
  let Y := (B ∩ M) ∪ (M \ S)
  let U := (B \ M) ∪ (Sᶜ \ M)
  have ym : Y ⊆ M := union_subset inter_subset_right sdiff_subset
  have out : U ⊆ Mᶜ := by
    intro x hx
    simp only [U,mem_union,mem_sdiff,mem_compl] at *
    grind
  have ass : Assigned H M Y L := by
    refine ⟨f,inj,?_⟩
    intro x hx
    obtain ⟨hmem,free,e⟩ := pairs x hx
    obtain ⟨im,is⟩ := mem_inter.mp hmem
    exact ⟨im, fun i => (mem_union.mp i).elim free
      (fun j => (mem_sdiff.mp j).2 is), sub e⟩
  obtain ⟨p,path,stop,bound⟩ :=
    double hm ym out (subset.trans (show B \ M ⊆ U from subset_union_left)) ass
  have eq : Y ∪ U = B ∪ Sᶜ := by
    ext x
    simp only [Y,U,mem_union,mem_sdiff,mem_inter,mem_compl]
    grind
  rw [eq] at path
  have fin : Finish H p := by
    refine ⟨⟨h,?_⟩,stop⟩
    convert extended.trans path using 1
    ext
    simp
  have yd : Disjoint (B ∩ M) (M \ S) := disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp hy).2 (bs (mem_inter.mp hx).1)
  have ud : Disjoint (B \ M) (Sᶜ \ M) := disjoint_left.mpr fun x hx hy =>
    mem_compl.mp (mem_sdiff.mp hy).1 (bs (mem_sdiff.mp hx).1)
  have := le_F fin
  unfold Y U at bound
  rw [card_union_of_disjoint yd, card_union_of_disjoint ud] at bound
  omega

/-- Given the two local witnesses in BeyondCover (3), the result refers
to F of the actual graph. Tree generation and the table are external. -/
theorem two (hm : H.IsIndepSet (M : Set (Fin n))) (sub : T ≤ H)
    (inside : ∀ x y, T.Adj x y → x ∈ S) {s t : ℤ} {ν b : ℕ}
    (cover : (M ∩ S).card + b = ν)
    (first : LocalGain T S M s) (second : LocalGain T S M t)
    (sum : 8 * (ν : ℤ) ≤ 9 * (s + t) + 48 * b + 6) :
    9 * M.card ≤ 9 * F H + 5 * ν + 18 * (Sᶜ \ M).card + 15 * b + 3 := by
  have h₁ := lift hm sub inside first
  have h₂ := lift hm sub inside second
  have cnt := card_sdiff_add_card_inter M S
  omega

end EdgeLoss.AssignedScore
