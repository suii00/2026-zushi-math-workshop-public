module

public import EdgeLoss.Incident

@[expose] public section

/-!
# Fixed-hole loss after preparing the complement

The input to `after_preparation` is the assignment of distinct holes
at the end of Section 4 of Complement.md. Component processing up to
this point is a separate argument. The rest of the play is constructed
with the originally specified initial hole.
-/

noncomputable section
namespace EdgeLoss.Complement
open SimpleGraph Finset Relation Delivery
open scoped Classical

variable {n : ℕ} {H : SimpleGraph (Fin n)}
  {M P J L I X C : Finset (Fin n)}

def withHole (H : SimpleGraph (Fin n)) (h : Fin n) : ℕ :=
  (univ.filter fun p => ReflTransGen (Jump H) (univ.erase h) p ∧
    ¬ ∃ q, Jump H p q).sup Finset.card

def penalty (H : SimpleGraph (Fin n)) (C : Finset (Fin n)) : ℕ :=
  (C.powerset.filter fun X : Finset (Fin n) => H.IsIndepSet (X : Set (Fin n))).sup
    fun X => X.card + matchNum (incidentGraph H X) C

def independence (H : SimpleGraph (Fin n)) (C : Finset (Fin n)) : ℕ :=
  (C.powerset.filter fun X : Finset (Fin n) => H.IsIndepSet (X : Set (Fin n))).sup Finset.card

private theorem charge (xi : H.IsIndepSet (X : Set (Fin n))) :
    matchNum (incidentGraph H X) C ≤ X.card ∧
      matchNum (incidentGraph H X) C ≤ (C \ X).card := by
  have aux (S : Finset (Fin n))
      (cover : ∀ x ∈ X ∩ C, ∀ y ∈ C, H.Adj x y → x ∈ S ∨ y ∈ S) :
      matchNum (incidentGraph H X) C ≤ S.card := by
    have key := incident_charge (M := Cᶜ) (D := ∅) (U := C)
      (by simp) (by simp) cover
    rw [compl_compl] at key
    have zero := match_double H ∅
    simp only [card_empty] at zero
    omega
  exact ⟨aux X (fun _ hx _ _ _ => Or.inl (mem_inter.mp hx).1),
    aux (C \ X) (fun _ hx _ hy edge => Or.inr (mem_sdiff.mpr
      ⟨hy, fun yx => xi (mem_inter.mp hx).1 yx edge.ne edge⟩))⟩

theorem penalty_bounds (H : SimpleGraph (Fin n)) (C : Finset (Fin n)) :
    penalty H C ≤ min C.card (2*independence H C) := by
  apply Finset.sup_le
  intro X hX
  obtain ⟨xc, xi⟩ := mem_filter.mp hX
  have sub := mem_powerset.mp xc
  obtain ⟨h₁, h₂⟩ := charge (C := C) xi
  have eq := card_sdiff_add_card_eq_card sub
  have bound : X.card ≤ independence H C := le_sup (f := Finset.card) hX
  exact le_min (by omega) (by omega)

/-- Each of the remaining pegs in L has a distinct reserved landing point. -/
def Assigned (H : SimpleGraph (Fin n)) (M P L : Finset (Fin n)) : Prop :=
  ∃ f : Fin n → Fin n, Set.InjOn f (L : Set (Fin n)) ∧
    ∀ c ∈ L, f c ∈ M ∧ f c ∉ P ∧ H.Adj c (f c)

theorem reuse (hm : H.IsIndepSet (M : Set (Fin n)))
    (ps : P ⊆ M) (outside : L ∪ J ⊆ Mᶜ) (lj : Disjoint L J)
    (li : H.IsIndepSet (L : Set (Fin n))) (ass : Assigned H M P L) :
    ∃ I, ReflTransGen (Jump H) (P ∪ L ∪ J) (I ∪ J) ∧
      H.IsIndepSet (I : Set (Fin n)) ∧ Disjoint I J ∧ (I ∩ M).card = P.card := by
  have lm (x) (hl : x ∈ L) : x ∉ M := mem_compl.mp (outside (mem_union_left _ hl))
  have jm (x) (hj : x ∈ J) : x ∉ M := mem_compl.mp (outside (mem_union_right _ hj))
  induction he : L.card using Nat.strong_induction_on generalizing L P with
  | ind k ih =>
    by_cases ha : ∃ c ∈ L, ∃ a ∈ P, H.Adj a c
    · obtain ⟨c,hc,a,ha,ac⟩ := ha
      obtain ⟨f,inj,holes⟩ := ass
      obtain ⟨inM,free,edge⟩ := holes c hc
      let P' := insert (f c) (P.erase a)
      have ps' : P' ⊆ M := insert_subset inM ((erase_subset _ _).trans ps)
      have same : P'.card = P.card := by
        unfold P'
        rw [card_insert_of_notMem (by simp [free])]
        exact card_erase_add_one ha
      have ass' : Assigned H M P' (L.erase c) := by
        refine ⟨f, inj.mono (erase_subset _ _), ?_⟩
        intro x hx
        obtain ⟨ne,hl⟩ := mem_erase.mp hx
        obtain ⟨inside,empty,adj⟩ := holes x hl
        refine ⟨inside, ?_, adj⟩
        intro h
        rcases mem_insert.mp h with eq | h
        · exact ne (inj hl hc eq)
        · exact empty (mem_erase.mp h).2
      have step : Jump H (P ∪ L ∪ J) (P' ∪ L.erase c ∪ J) := by
        have hcP : c ∉ P := fun h => lm c hc (ps h)
        have hcJ := disjoint_left.mp lj hc
        have haL : a ∉ L := fun h => lm a h (ps ha)
        have haJ : a ∉ J := fun h => jm a h (ps ha)
        have fcL : f c ∉ L := fun h => lm _ h inM
        have fcJ : f c ∉ J := fun h => jm _ h inM
        refine ⟨a,c,f c,ac,edge,by simp [ha],by simp [hc], by simp [free,fcL,fcJ],?_⟩
        ext x
        simp only [P',mem_insert,mem_union,mem_erase]
        grind
      have sub : L.erase c ⊆ L := erase_subset _ _
      have li' : H.IsIndepSet (L.erase c : Set (Fin n)) :=
        fun _ hx _ hy ne => li (sub hx) (sub hy) ne
      have lmk := card_erase_lt_of_mem hc
      obtain ⟨I,hp,hi,hd,eq⟩ := ih _ (show (L.erase c).card < k by omega)
        ps' ((union_subset_union sub (Subset.refl _)).trans outside)
        (lj.mono_left sub) li' ass' (fun _ hx => lm _ (sub hx)) rfl
      exact ⟨I,hp.head step,hi,hd,eq.trans same⟩
    refine ⟨P ∪ L,.refl,?_,?_,?_⟩
    · intro a h b k ab edge
      rcases mem_union.mp h with pa | la <;> rcases mem_union.mp k with pb | lb
      · exact hm (ps pa) (ps pb) ab edge
      · exact ha ⟨_,lb,_,pa,edge⟩
      · exact ha ⟨_,la,_,pb,edge.symm⟩
      · exact li la lb ab edge
    · exact disjoint_left.mpr fun x hx hj => (mem_union.mp hx).elim
        (fun p => jm x hj (ps p)) (fun l => disjoint_left.mp lj l hj)
    · suffices (P ∪ L) ∩ M = P by rw [this]
      ext x
      simp only [mem_inter,mem_union]
      grind

/-- The preparation statement specifies the original hole. The only
matching counted is among edges meeting the independent set X. -/
theorem after_preparation {h : Fin n} (hm : H.IsIndepSet (M : Set (Fin n)))
    (xi : H.IsIndepSet (X : Set (Fin n))) (xc : X ⊆ Mᶜ) (ps : P ⊆ M)
    (sub : L ∪ J ⊆ X) (lj : Disjoint L J) (ass : Assigned H M P L)
    (budget : M.card + J.card ≤ P.card + X.card)
    (start : ReflTransGen (Jump H) (univ.erase h) (P ∪ L ∪ J)) :
    M.card ≤ withHole H h + penalty H Mᶜ := by
  have ls := (show L ⊆ L ∪ J from subset_union_left).trans sub
  have js := (show J ⊆ L ∪ J from subset_union_right).trans sub
  have li : H.IsIndepSet (L : Set (Fin n)) :=
    fun _ hx _ hy ne => xi (ls hx) (ls hy) ne
  obtain ⟨I,path,ind,dis,cnt⟩ := reuse hm ps (sub.trans xc) lj li ass
  have contact : Contacts H M J Mᶜ :=
    fun _ im _ bj _ ic _ => ⟨xc (js bj),mem_compl.mpr (fun x => hm im x ic.ne ic)⟩
  obtain ⟨p,play,stop,count⟩ := contact_play_on (G := incidentGraph H X) ind dis contact
    (fun _ hx _ adj => ⟨adj, Or.inl (js hx)⟩)
  have out : p.card ≤ withHole H h :=
    le_sup (f := Finset.card) (mem_filter.mpr
      ⟨mem_univ _, (start.trans path).trans play, stop⟩)
  have price : X.card + matchNum (incidentGraph H X) Mᶜ ≤ penalty H Mᶜ :=
    le_sup (f := fun Y : Finset (Fin n) => Y.card + matchNum (incidentGraph H Y) Mᶜ)
      (mem_filter.mpr ⟨mem_powerset.mpr xc,xi⟩)
  omega

end EdgeLoss.Complement
