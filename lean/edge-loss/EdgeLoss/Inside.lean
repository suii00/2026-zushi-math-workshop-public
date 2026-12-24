module

public import EdgeLoss.Side

@[expose] public section

/-!
# 問題13　被覆の連結な部分でマッチング数だけ先に跳ぶ

空きに隣り合う駒 b を飛び越えるとき、b が最大マッチングに
使われていればその相手から跳ぶ。使われていなければ任意の隣駒で
よい。これで一手ごとに失うマッチングの辺は高々一本となる。
-/

namespace EdgeLoss
open SimpleGraph Finset Relation Delivery
open scoped Classical

variable {n k : ℕ} {H : SimpleGraph (Fin n)} {M C P D S : Finset (Fin n)} {b : Fin n}

private lemma partner (p : Paired H S k) (hb : b ∈ S) :
    ∃ a ∈ S, H.Adj a b ∧ k ≤ matchNum H ((S.erase a).erase b) + 1 := by
  induction p with
  | empty => simp at hb
  | @step T j x y p e hx hy ih =>
    by_cases xb : x = b
    · subst x
      refine ⟨y,by simp,e.symm,Nat.add_le_add_right (p.le_match ?_) _⟩
      exact subset_erase.mpr ⟨subset_erase.mpr
        ⟨(subset_insert y T).trans (subset_insert b _),hy⟩,hx⟩
    by_cases yb : y = b
    · subst y
      refine ⟨x,by simp,e,Nat.add_le_add_right (p.le_match ?_) _⟩
      exact subset_erase.mpr ⟨subset_erase.mpr
        ⟨(subset_insert b T).trans (subset_insert x _),hx⟩,hy⟩
    obtain ⟨a,ha,ab,h⟩ := ih (by simpa [Ne.symm xb,Ne.symm yb] using hb)
    have xa : x ≠ a := by rintro rfl; contradiction
    have ya : y ≠ a := by rintro rfl; contradiction
    have add := match_add e (S := (T.erase a).erase b) (by simp [hx]) (by simp [hy])
    refine ⟨a,by simp [ha],ab,?_⟩
    rw [erase_insert_of_ne xa,erase_insert_of_ne ya,
      erase_insert_of_ne xb,erase_insert_of_ne yb]
    omega

/-- Fix the middle vertex before choosing the jumping peg. -/
private lemma choose_neighbour (he : ∃ a ∈ S, H.Adj a b) :
    ∃ a ∈ S, H.Adj a b ∧ matchNum H S ≤ matchNum H ((S.erase a).erase b) + 1 := by
  obtain ⟨U,hu,p⟩ := match_attained H S
  by_cases h : b ∈ U
  · obtain ⟨a,ha,ab,f⟩ := partner p h
    exact ⟨a,hu ha,ab,f.trans (Nat.add_le_add_right (match_mono H
      (erase_subset_erase _ (erase_subset_erase _ hu))) _)⟩
  obtain ⟨a,ha,ab⟩ := he
  refine ⟨a,ha,ab,?_⟩
  rw [erase_right_comm]
  exact (p.le_match (subset_erase.mpr ⟨hu,h⟩)).trans (match_erase H _ a)

private lemma boundary (conn : (H.induce (D : Set (Fin n))).Connected)
    (sub : S ⊆ D) (hole : S.card < D.card) (positive : 0 < matchNum H S) :
    ∃ b ∈ S, (∃ a ∈ S, H.Adj a b) ∧ ∃ c ∈ D, c ∉ S ∧ H.Adj b c := by
  obtain ⟨a,ha,b,hb,ab,_⟩ := match_edge positive
  obtain ⟨c,hc,nc⟩ := exists_mem_notMem_of_card_lt_card hole
  by_contra! none
  let x : (D : Set (Fin n)) := ⟨b,sub hb⟩
  let y : (D : Set (Fin n)) := ⟨c,hc⟩
  have walk := (reachable_iff_reflTransGen x y).mp (conn.preconnected x y)
  have go (v : (D : Set (Fin n))) (hv : ReflTransGen (H.induce (D : Set (Fin n))).Adj x v) :
      v.val ∈ S ∧ ∃ a ∈ S, H.Adj a v.val := by
    induction hv with
    | refl => exact ⟨hb,a,ha,ab⟩
    | @tail w z _ wz ih =>
      obtain ⟨hw,e⟩ := ih
      exact ⟨by by_contra hz; exact none _ hw e _ z.property hz wz,_,hw,wz⟩
  exact nc (go y walk).1

/-- If a connected region has a hole, one can play entirely inside
it for at least as many jumps as there are edges in a largest
matching of its occupied sites. -/
theorem inside_play (conn : (H.induce (D : Set (Fin n))).Connected)
    (hole : (P ∩ D).card < D.card) :
    ∃ Q, ReflTransGen (Jump H) P Q ∧ Q \ D = P \ D ∧
      Q.card + matchNum H (P ∩ D) ≤ P.card := by
  induction he : P.card using Nat.strong_induction_on generalizing P with
  | ind m ih =>
    by_cases positive : 0 < matchNum H (P ∩ D)
    case neg => exact ⟨P,.refl,rfl,by omega⟩
    obtain ⟨b,hb,e,c,hc,nc,bc⟩ := boundary conn inter_subset_right hole positive
    obtain ⟨a,ha,ab,h⟩ := choose_neighbour e
    obtain ⟨hap,had⟩ := mem_inter.mp ha
    obtain ⟨hbp,hbd⟩ := mem_inter.mp hb
    let R := insert c ((P.erase a).erase b)
    have cp : c ∉ P := fun hp => nc (mem_inter.mpr ⟨hp,hc⟩)
    have step : Jump H P R := jump_fin.mpr ⟨a,b,c,ab,bc,hap,hbp,cp,rfl⟩
    have same : R \ D = P \ D := by
      ext x
      simp [R]
      grind
    have size : R.card + 1 = P.card := by
      have := card_erase_add_one hap
      have := card_erase_add_one (mem_erase.mpr ⟨ab.ne.symm,hbp⟩ : b ∈ P.erase a)
      rw [show R = insert c ((P.erase a).erase b) from rfl,card_insert_of_notMem (by simp [cp])]
      omega
    have hr : (R ∩ D).card < D.card := by
      have := card_sdiff_add_card_inter P D
      have hr₀ := card_sdiff_add_card_inter R D
      rw [same] at hr₀
      omega
    obtain ⟨Q,play,out,count⟩ := ih _ (show R.card < m by omega) hr rfl
    have sub : ((P ∩ D).erase a).erase b ⊆ R ∩ D := by
      intro x hx
      simp [R] at hx ⊢
      tauto
    have := match_mono H sub
    exact ⟨Q,play.head step,out.trans same,by omega⟩

private lemma outside_score (hi : H.IsIndepSet (M : Set (Fin n)))
    (sub : M ⊆ P) (play : ∃ x, ReflTransGen (Jump H) (univ.erase x) P) :
    2*M.card ≤ F H + P.card + matchNum H Mᶜ := by
  let J := P \ M
  have js : J ⊆ Mᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have hd : Disjoint M J := disjoint_left.mpr fun _ a b => mem_compl.mp (js b) a
  have cover : Contacts H M J Mᶜ :=
    fun _ im _ bj _ ic _ => ⟨js bj,mem_compl.mpr (fun h => hi im h ic.ne ic)⟩
  have size := contact_bound hi hd cover (by rwa [show M ∪ J = P by
    ext x; simp [J]; grind])
  rw [inter_self] at size
  have := card_sdiff_add_card_eq_card sub
  unfold J at size
  omega

/-- Any connected part D of the complement of a maximum independent
set pays for its own matching number. -/
theorem inside_lower (hn : 2 ≤ n) (hc : H.Connected)
    (hi : H.IsIndepSet (M : Set (Fin n))) (hm : M.card = H.indepNum)
    (hd : D ⊆ Mᶜ) (conn : (H.induce (D : Set (Fin n))).Connected) :
    2*H.indepNum + 1 + matchNum H D ≤ F H + n + matchNum H Mᶜ := by
  by_cases pos : 0 < matchNum H D
  case neg =>
    have := matching_lower hn hc hi hm
    omega
  obtain ⟨a,ha,b,hb,ab,rest⟩ := match_edge pos
  have maxM : Maximal (fun S : Finset (Fin n) => H.IsIndepSet (S : Set (Fin n))) M := by
    refine ⟨hi,fun S hS hsub => ?_⟩
    exact (eq_of_subset_of_card_le hsub (hS.card_le_indepNum.trans_eq hm.symm)).ge
  have na := mem_compl.mp (hd ha)
  have nb := mem_compl.mp (hd hb)
  obtain ⟨c,hc',bc⟩ := neighbor_in_maximal maxM nb
  have ac : a ≠ c := by rintro rfl; contradiction
  let P := (univ.erase a).erase b
  have step : Jump H (univ.erase c) P := by
    refine jump_fin.mpr ⟨a,b,c,ab,bc,by simp [ac],by simp [bc.ne],by simp,?_⟩
    ext x
    simp [P]
    grind
  have size : P.card + 2 = n := by
    have ha' := card_erase_add_one (mem_univ a)
    rw [card_univ,Fintype.card_fin] at ha'
    have hb' : P.card + 1 = (univ.erase a).card :=
      card_erase_add_one (mem_erase.mpr ⟨ab.ne.symm,mem_univ _⟩)
    omega
  have eq : P ∩ D = (D.erase a).erase b := by
    ext x; simp [P]
  have hole : (P ∩ D).card < D.card := by
    rw [eq]
    exact (card_le_card (erase_subset _ _)).trans_lt (card_erase_lt_of_mem ha)
  obtain ⟨Q,play,out,count⟩ := inside_play conn hole
  have sub : M ⊆ Q := by
    intro x hx
    have xd : x ∉ D := fun h => mem_compl.mp (hd h) hx
    have xp : x ∈ P := by simp [P]; grind
    have inQ : x ∈ Q \ D := out.symm ▸ mem_sdiff.mpr ⟨xp,xd⟩
    exact (mem_sdiff.mp inQ).1
  have := outside_score hi sub ⟨c,play.head step⟩
  rw [eq] at count
  omega

/-- A connected minimum vertex cover suffices for the full side bound,
regardless of the number of disjoint edges inside this cover. -/
theorem connected_cover (hn : 2 ≤ n) (hc : H.Connected)
    (hi : H.IsIndepSet (M : Set (Fin n))) (hm : M.card = H.indepNum)
    (conn : (H.induce (↑Mᶜ : Set (Fin n))).Connected) :
    2*H.indepNum + 1 ≤ F H + n := by
  have := inside_lower hn hc hi hm (Subset.refl _) conn
  omega

#print axioms inside_play
#print axioms inside_lower
#print axioms connected_cover
end EdgeLoss
