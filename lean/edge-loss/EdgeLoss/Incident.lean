module

public import EdgeLoss.Side

@[expose] public section

/-!
# 問題13　残った駒に接する辺だけを数える

被覆のうち駒のない二点を結ぶ辺は、後に余分な損失を生まない。
一成分ではマッチング数を使い、残りでは頂点被覆を作って抑える。
-/

namespace EdgeLoss
open SimpleGraph Finset Relation Delivery
open scoped Classical

variable {n : ℕ} {H : SimpleGraph (Fin n)}
  {M I J A B D U S W T K : Finset (Fin n)}

/-- Edges of H incident to at least one member of J. -/
def incidentGraph (H : SimpleGraph (Fin n)) (J : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := H.Adj x y ∧ (x ∈ J ∨ y ∈ J)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- Only edges incident to the original J can witness an extra loss. -/
theorem incident_bound (hi : H.IsIndepSet (I : Set (Fin n))) (hd : Disjoint I J)
    (hm : H.IsIndepSet (M : Set (Fin n))) (js : J ⊆ Mᶜ)
    (hp : ∃ x, ReflTransGen (Jump H) (univ.erase x) (I ∪ J)) :
    (I ∩ M).card ≤ F H + J.card + matchNum (incidentGraph H J) Mᶜ := by
  have h : Contacts H M J Mᶜ :=
    fun _ im _ bj _ ic _ => ⟨js bj,mem_compl.mpr (fun h => hm im h ic.ne ic)⟩
  obtain ⟨x,hx⟩ := hp
  obtain ⟨p,play,stop,count⟩ := contact_play_on (G := incidentGraph H J) hi hd h
    (fun _ hx _ e => ⟨e,Or.inl hx⟩)
  have hf : Finish H p := by
    refine ⟨⟨x,?_⟩,stop⟩
    convert hx.trans play using 1
    ext; simp
  have := le_F hf
  omega

private lemma count_charged {G : SimpleGraph (Fin n)} {P : Finset (Fin n)}
    {k : ℕ} (h : Paired G S k)
    (edges : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
      (H.Adj x y ∧ x ∈ D ∧ y ∈ D) ∨ x ∈ P ∨ y ∈ P) :
    k ≤ matchNum H (S ∩ D) + (S ∩ P).card := by
  induction h with
  | empty => omega
  | @step V j x y p xy nx ny ih =>
    let Z := insert x (insert y V)
    have sub : V ⊆ Z := (subset_insert y _).trans (subset_insert x _)
    have prior := ih (fun a ha b hb => edges a (sub ha) b (sub hb))
    have sd := inter_subset_inter sub (Subset.refl D)
    have sp := inter_subset_inter sub (Subset.refl P)
    have add (a) (ha : a ∈ Z) (na : a ∉ V) (ap : a ∈ P) :
        j+1 ≤ matchNum H (Z ∩ D) + (Z ∩ P).card := by
      have less : (V ∩ P).card < (Z ∩ P).card := card_lt_card
        ⟨sp,fun back => na (mem_inter.mp (back (mem_inter.mpr ⟨ha,ap⟩))).1⟩
      have := match_mono H sd
      omega
    rcases edges x (by simp) y (by simp) xy with ⟨e,xd,yd⟩ | xp | yp
    · have step : matchNum H (V ∩ D) + 1 ≤ matchNum H (Z ∩ D) := by
        refine (match_add e (S := V ∩ D) (by simp [nx]) (by simp [ny])).trans ?_
        exact match_mono H (insert_subset (mem_inter.mpr ⟨by simp [Z],xd⟩)
          (insert_subset (mem_inter.mpr ⟨by simp [Z],yd⟩) sd))
      have := card_le_card sp
      change j+1 ≤ matchNum H (Z ∩ D) + (Z ∩ P).card
      omega
    · exact add x (by simp [Z]) nx xp
    · exact add y (by simp [Z]) ny yp

/-- Combine a matching estimate on D with a vertex cover on U. -/
theorem incident_charge {P : Finset (Fin n)}
    (part : D ∪ U = Mᶜ) (sep : ∀ x ∈ D, ∀ y ∈ U, ¬ H.Adj x y)
    (cover : ∀ x ∈ J ∩ U, ∀ y ∈ U, H.Adj x y → x ∈ P ∨ y ∈ P) :
    matchNum (incidentGraph H J) Mᶜ ≤ matchNum H D + P.card := by
  obtain ⟨V,sub,p⟩ := match_attained (incidentGraph H J) Mᶜ
  refine (count_charged (D := D) (H := H) (P := P) p ?_).trans
    (Nat.add_le_add (match_mono H inter_subset_right) (card_le_card inter_subset_right))
  intro x hx y hy e
  obtain ⟨xy,j⟩ := e
  rw [← part] at sub
  rcases mem_union.mp (sub hx) with xd | xu <;> rcases mem_union.mp (sub hy) with yd | yu
  · exact Or.inl ⟨xy,xd,yd⟩
  · exact (sep x xd y yu xy).elim
  · exact (sep y yd x xu xy.symm).elim
  right
  rcases j with xj | yj
  · exact cover x (mem_inter.mpr ⟨xj,xu⟩) y yu xy
  exact (cover y (mem_inter.mpr ⟨yj,yu⟩) x xu xy.symm).symm

/-- The prepared position suffices. W accounts for missing pegs of M,
and the extra marked holes T pay for the occupied vertices K. -/
theorem prepared_bound (hi : H.IsIndepSet (I : Set (Fin n))) (hd : Disjoint I J)
    (hm : H.IsIndepSet (M : Set (Fin n))) (js : J ⊆ Mᶜ)
    (part : D ∪ U = Mᶜ) (du : Disjoint D U) (sep : ∀ x ∈ D, ∀ y ∈ U, ¬ H.Adj x y)
    (inside : matchNum H D + 1 ≤ (D \ J).card)
    (hj : H.IsIndepSet (↑(J ∩ U) : Set (Fin n)))
    (size : M.card ≤ (I ∩ M).card + W.card) (sub : W ∪ T ⊆ U \ J)
    (dt : Disjoint W T) (balance : K.card ≤ T.card)
    (mark : ∀ x ∈ J ∩ U, ∀ y ∈ W ∪ T, H.Adj x y → x ∈ K)
    (hp : ∃ x, ReflTransGen (Jump H) (univ.erase x) (I ∪ J)) :
    2*M.card + 1 ≤ F H + n := by
  let P := ((U \ J) \ (W ∪ T)) ∪ K
  have cover : ∀ x ∈ J ∩ U, ∀ y ∈ U, H.Adj x y → x ∈ P ∨ y ∈ P := by
    intro x hx y hy xy
    by_cases m : y ∈ W ∪ T
    · exact .inl (mem_union_right _ (mark x hx y m xy))
    have yn : y ∉ J := fun h => hj hx (mem_inter.mpr ⟨h,hy⟩) xy.ne xy
    exact .inr (mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy,yn⟩,m⟩))
  have charge := incident_charge part sep cover
  have cost : P.card + W.card ≤ (U \ J).card := by
    have le : P.card ≤ ((U \ J) \ (W ∪ T)).card + K.card := card_union_le _ _
    have := card_sdiff_add_card_eq_card sub
    rw [card_union_of_disjoint dt] at this
    omega
  have split : (D \ J).card + (U \ J).card + J.card = Mᶜ.card := by
    have d : Disjoint (D \ J) (U \ J) := du.mono sdiff_subset sdiff_subset
    rw [← card_union_of_disjoint d,← union_sdiff_distrib,part]
    exact card_sdiff_add_card_eq_card js
  have := incident_bound hi hd hm js hp
  have := show M.card + Mᶜ.card = n by simp
  omega

end EdgeLoss
