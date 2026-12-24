module

public import EdgeLoss.Reserve
public import EdgeLoss.MatchNumber

@[expose] public section

/-!
# 問題13　守る側を固定すると、余分な損失にはマッチングが要る

I,J は手ごとに更新する。M は最後まで固定し、I のうち M に
属する駒だけを数える。M が独立で J がその外にあれば、一つの
応答でこれを二個失うたびに M の外の辺を一本使う。使う辺は
互いに頂点を共有しない。二部の片側を M に取ればこの損失はない。
-/

namespace EdgeLoss
open SimpleGraph Finset Relation Delivery
open scoped Classical

variable {n : ℕ} {H : SimpleGraph (Fin n)} {M I J U A B : Finset (Fin n)}

/-- For any contact i,c,b (i in M, b in J), both endpoints of the
edge b,c are in U. The hypothesis can be vacuous. -/
def Contacts (H : SimpleGraph (Fin n)) (M J U : Finset (Fin n)) : Prop :=
  ∀ i ∈ M, ∀ b ∈ J, ∀ c, H.Adj i c → H.Adj b c → b ∈ U ∧ c ∈ U

private lemma erase_one {z : Fin n} (h : I.erase z ⊆ A) :
    (I ∩ M).card ≤ (A ∩ M).card + 1 := by
  have sub : (I ∩ M).erase z ⊆ A ∩ M := by
    intro x hx
    obtain ⟨ne,he⟩ := mem_erase.mp hx
    obtain ⟨hI,hM⟩ := mem_inter.mp he
    exact mem_inter.mpr ⟨h (mem_erase.mpr ⟨ne,hI⟩),hM⟩
  have := card_le_card sub
  by_cases hz : z ∈ I ∩ M
  · have := card_erase_add_one hz
    omega
  rw [erase_eq_of_notMem hz] at sub
  exact (card_le_card sub).trans (by omega)

private lemma contact_count {G : SimpleGraph (Fin n)} (h : Contacts H M J U)
    (edges : ∀ x ∈ J, ∀ y, H.Adj x y → G.Adj x y) (sub : B ⊆ J)
    (step : Defence H I J A B) :
    ∃ W, Contacts H M B W ∧
      (I ∩ M).card + matchNum G W ≤ (A ∩ M).card + matchNum G U + 1 := by
  have small : Contacts H M B U := fun i im b bm => h i im b (sub bm)
  cases step with
  | @single z s =>
    have := erase_one (M := M) s
    exact ⟨U,small,by omega⟩
  | @pair z i b c s bj bc ic bn cn be ce =>
    have h₁ := erase_one (M := M) s
    by_cases im : i ∈ M
    case neg =>
      have eq : I.erase i ∩ M = I ∩ M := by
        ext x
        simp
        grind
      rw [eq] at h₁
      exact ⟨U,small,by omega⟩
    obtain ⟨bu,cu⟩ := h i im b bj c ic bc
    let W := (U.erase b).erase c
    have less : matchNum G W + 1 ≤ matchNum G U := by
      refine (match_add (edges b bj c bc) (S := W) (by simp [W]) (by simp [W])).trans ?_
      exact match_mono G (insert_subset bu (insert_subset cu
        ((erase_subset _ _).trans (erase_subset _ _))))
    have future : Contacts H M B W := by
      intro x xm y ym t xt yt
      obtain ⟨yu,tu⟩ := small x xm y ym t xt yt
      exact ⟨mem_erase.mpr ⟨by rintro rfl; contradiction,
        mem_erase.mpr ⟨by rintro rfl; contradiction,yu⟩⟩,
        mem_erase.mpr ⟨by rintro rfl; exact ce ⟨y,ym,yt⟩,
        mem_erase.mpr ⟨by rintro rfl; exact be ⟨y,ym,yt⟩,tu⟩⟩⟩
    have := erase_one (M := M) (Subset.refl (I.erase i))
    exact ⟨W,future,by omega⟩

/-- The extra losses on the protected side are charged to a matching. -/
theorem contact_play_on {G : SimpleGraph (Fin n)} (hi : H.IsIndepSet (I : Set (Fin n))) (hd : Disjoint I J)
    (h : Contacts H M J U) (edges : ∀ x ∈ J, ∀ y, H.Adj x y → G.Adj x y) :
    ∃ p, ReflTransGen (Jump H) (I ∪ J) p ∧ (¬ ∃ q, Jump H p q) ∧
      (I ∩ M).card ≤ p.card + J.card + matchNum G U := by
  induction he : J.card using Nat.strong_induction_on generalizing I J U with
  | ind m ih =>
    by_cases hj : ∃ q, Jump H (I ∪ J) q
    · obtain ⟨q,step⟩ := hj
      obtain ⟨A,B,path,ind,dis,sm,sub,tr⟩ := defence_step hi hd step
      obtain ⟨W,hw,price⟩ := contact_count h edges sub tr
      obtain ⟨p,play,stop,size⟩ := ih _ (show B.card < m by omega) ind dis hw
        (fun x hx => edges x (sub hx)) rfl
      exact ⟨p,path.trans play,stop,by omega⟩
    have hle : I ∩ M ⊆ I ∪ J := (inter_subset_left).trans subset_union_left
    have := card_le_card hle
    exact ⟨_,.refl,hj,by omega⟩

theorem contact_play (hi : H.IsIndepSet (I : Set (Fin n))) (hd : Disjoint I J)
    (h : Contacts H M J U) :
    ∃ p, ReflTransGen (Jump H) (I ∪ J) p ∧ (¬ ∃ q, Jump H p q) ∧
      (I ∩ M).card ≤ p.card + J.card + matchNum H U :=
  contact_play_on hi hd h (fun _ _ _ e => e)

theorem contact_bound (hi : H.IsIndepSet (I : Set (Fin n))) (hd : Disjoint I J)
    (h : Contacts H M J U)
    (hp : ∃ x, ReflTransGen (Jump H) (univ.erase x) (I ∪ J)) :
    (I ∩ M).card ≤ F H + J.card + matchNum H U := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨p,play,stop,count⟩ := contact_play hi hd h
  have hf : Finish H p := by
    refine ⟨⟨x,?_⟩,stop⟩
    convert hx.trans play using 1
    ext; simp
  have := le_F hf
  omega

/-- For a fixed bipartition no extra term is required when J is
on one side. I may contain pegs from both sides. -/
theorem side_play {C : Finset (Fin n)} (hc : H.IsIndepSet (C : Set (Fin n)))
    (hm : H.IsIndepSet (↑Cᶜ : Set (Fin n))) (hi : H.IsIndepSet (I : Set (Fin n)))
    (hd : Disjoint I J) (hj : J ⊆ C) :
    ∃ p, ReflTransGen (Jump H) (I ∪ J) p ∧ (¬ ∃ q, Jump H p q) ∧
      (I \ C).card ≤ p.card + J.card := by
  have h : Contacts H Cᶜ J ∅ := by
    intro i im b bj c ic bc
    by_cases h : c ∈ C
    · exact (hc (hj bj) h bc.ne bc).elim
    exact (hm im (mem_compl.mpr h) ic.ne ic).elim
  obtain ⟨p,play,stop,price⟩ := contact_play hi hd h
  have := match_double H ∅
  rw [card_empty] at this
  have eq : I \ C = I ∩ Cᶜ := by ext; simp
  exact ⟨p,play,stop,by rw [eq]; omega⟩

private theorem single_side (hi : H.IsIndepSet (M : Set (Fin n)))
    (hc : H.IsIndepSet (↑Mᶜ : Set (Fin n))) (he : Mᶜ.Nonempty) :
    M.card + 1 ≤ F H + Mᶜ.card := by
  obtain ⟨x,hx⟩ := he
  have hd : Disjoint M (Mᶜ.erase x) :=
    disjoint_left.mpr fun _ a b => mem_compl.mp (mem_erase.mp b).2 a
  have hm : H.IsIndepSet (↑(Mᶜ)ᶜ : Set (Fin n)) := by simpa
  obtain ⟨p,play,stop,size⟩ := side_play hc hm hi hd (erase_subset _ _)
  have eq : univ.erase x = M ∪ Mᶜ.erase x := by
    have nx := mem_compl.mp hx
    ext y
    simp
    grind
  have hf : Finish H p := by
    refine ⟨⟨x,?_⟩,stop⟩
    rw [← eq] at play
    convert play using 1
    ext; simp
  have := le_F hf
  have := card_erase_add_one hx
  have diff : M \ Mᶜ = M := by ext; simp
  rw [diff] at size
  omega

/-- M need not be maximum. For a maximum side this gives
F ≥ α − τ + 1 and hence the half bound for 3α+2 ≥ 2n. -/
theorem side_lower (hi : H.IsIndepSet (M : Set (Fin n)))
    (hc : H.IsIndepSet (↑Mᶜ : Set (Fin n))) (he : Mᶜ.Nonempty) :
    2*M.card + 1 ≤ F H + n := by
  have := single_side hi hc he
  have t : M.card + Mᶜ.card = n := by simp
  omega

/-- If the complementary cover contains an edge, both endpoints can
be removed with the first jump, leaving all of M occupied. -/
theorem mixed_lower (hi : H.IsIndepSet (M : Set (Fin n))) (hm : M.card = H.indepNum)
    {a b : Fin n} (ha : a ∈ Mᶜ) (hb : b ∈ Mᶜ) (ab : H.Adj a b) :
    2*H.indepNum + 2 ≤ F H + n + matchNum H Mᶜ := by
  have nb := mem_compl.mp hb
  have mx : Maximal (fun S : Finset (Fin n) => H.IsIndepSet (S : Set (Fin n))) M := by
    refine ⟨hi,fun S hS hsub => ?_⟩
    exact (eq_of_subset_of_card_le hsub (hS.card_le_indepNum.trans_eq hm.symm)).ge
  obtain ⟨c,hc,bc⟩ := neighbor_in_maximal mx nb
  let J := (Mᶜ.erase a).erase b
  have na := mem_compl.mp ha
  have ac : a ≠ c := by rintro rfl; contradiction
  have step : Jump H (univ.erase c) (M ∪ J) := by
    refine jump_fin.mpr ⟨a,b,c,ab,bc,by simp [ac],by simp [bc.ne],by simp,?_⟩
    ext y
    simp [J]
    grind
  have js : J ⊆ Mᶜ := (erase_subset _ _).trans (erase_subset _ _)
  have hd : Disjoint M J := disjoint_left.mpr fun _ a b => mem_compl.mp (js b) a
  have h : Contacts H M J Mᶜ :=
    fun _ im _ bj _ ic _ => ⟨js bj,mem_compl.mpr (fun h => hi im h ic.ne ic)⟩
  have size := contact_bound hi hd h ⟨c,.single step⟩
  rw [inter_self] at size
  have sz₁ := card_erase_add_one ha
  have sz₂ : J.card + 1 = (Mᶜ.erase a).card := card_erase_add_one
    (mem_erase.mpr ⟨ab.ne.symm,hb⟩)
  have t : M.card + Mᶜ.card = n := by simp
  omega

private lemma dist_next (hc : H.Connected) {x z : Fin n} (ne : x ≠ z) :
    ∃ y, H.Adj x y ∧ H.dist y z < H.dist x z := by
  obtain ⟨w,hw⟩ := hc.exists_walk_length_eq_dist x z
  cases w with
  | nil => contradiction
  | @cons _ y _ e p =>
    refine ⟨y,e,?_⟩
    rw [← hw,Walk.length_cons]
    exact Nat.lt_succ_of_le (dist_le p)

/-- Join two disjoint edges of the cover at minimum distance.
A path a,b,x,y with a,b,y in the cover suffices. -/
private lemma opening_path (hc : H.Connected) (hi : H.IsIndepSet (M : Set (Fin n)))
    (h : 2 ≤ matchNum H Mᶜ) :
    ∃ a ∈ Mᶜ, ∃ b ∈ Mᶜ, ∃ x, ∃ y ∈ Mᶜ, H.Adj a b ∧ H.Adj b x ∧ H.Adj x y ∧
      a ≠ x ∧ a ≠ y ∧ b ≠ y := by
  let D := {r : ℕ | ∃ a ∈ Mᶜ, ∃ b ∈ Mᶜ, ∃ c ∈ Mᶜ, ∃ d ∈ Mᶜ, H.Adj a b ∧ H.Adj c d ∧
    c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ H.dist b c = r}
  have ne : D.Nonempty := by
    obtain ⟨a,ha,b,hb,ab,more⟩ := match_edge (H := H) (S := Mᶜ) (by omega)
    obtain ⟨c,hc,d,hd,cd,_⟩ := match_edge (H := H) (S := (Mᶜ.erase a).erase b) (by omega)
    obtain ⟨cb,hc⟩ := mem_erase.mp hc
    obtain ⟨db,hd⟩ := mem_erase.mp hd
    obtain ⟨ca,hc⟩ := mem_erase.mp hc
    obtain ⟨da,hd⟩ := mem_erase.mp hd
    exact ⟨_,a,ha,b,hb,c,hc,d,hd,ab,cd,ca,cb,da,db,rfl⟩
  obtain ⟨a,ha,b,hb,c,ch,d,dh,ab,cd,ca,cb,da,db,eq⟩ := Nat.sInf_mem ne
  refine ⟨a,ha,b,hb,?_⟩
  have lb : sInf D ≤ H.dist a c :=
    Nat.sInf_le ⟨b,hb,a,ha,c,ch,d,dh,ab.symm,cd,cb,ca,db,da,rfl⟩
  obtain ⟨x,bx,lx⟩ := dist_next hc cb.symm
  have ax : a ≠ x := by rintro rfl; omega
  by_cases xc : x = c
  · exact ⟨c,d,dh,ab,xc ▸ bx,cd,ca.symm,da.symm,db.symm⟩
  by_cases xd : x = d
  · exact ⟨d,c,ch,ab,xd ▸ bx,cd.symm,da.symm,ca.symm,cb.symm⟩
  have xm : x ∈ M := by
    by_contra nx
    have : sInf D ≤ H.dist x c :=
      Nat.sInf_le ⟨b,hb,x,mem_compl.mpr nx,c,ch,d,dh,bx,cd,cb,Ne.symm xc,db,Ne.symm xd,rfl⟩
    omega
  obtain ⟨y,xy,ly⟩ := dist_next hc xc
  exact ⟨x,y,mem_compl.mpr (fun ym => hi xm ym xy.ne xy),ab,bx,xy,ax,
    by rintro rfl; omega,by rintro rfl; omega⟩

/-- Starting with b empty, jump y,x,b and a,b,x. Only a,b,y
are then empty. This applies also when x is in the independent set. -/
theorem two_edge_lower (hc : H.Connected) (hi : H.IsIndepSet (M : Set (Fin n)))
    (h : 2 ≤ matchNum H Mᶜ) :
    2*M.card + 3 ≤ F H + n + matchNum H Mᶜ := by
  obtain ⟨a,ha,b,hb,x,y,hy,ab,bx,xy,ax,ay,by'⟩ := opening_path hc hi h
  have na := mem_compl.mp ha
  have nb := mem_compl.mp hb
  have ny := mem_compl.mp hy
  let J := ((Mᶜ.erase a).erase b).erase y
  have first : Jump H (univ.erase b) ((univ.erase x).erase y) := by
    refine jump_fin.mpr ⟨y,x,b,xy.symm,bx.symm,by simp [by'.symm],by simp [bx.ne.symm],by simp,?_⟩
    have := bx.ne
    ext z
    simp
    grind
  have second : Jump H ((univ.erase x).erase y) (M ∪ J) := by
    refine jump_fin.mpr ⟨a,b,x,ab,bx,by simp [ax,ay],by simp [bx.ne,by'],by simp,?_⟩
    have := xy.ne
    have := bx.ne
    ext z
    simp [J]
    grind
  have js : J ⊆ Mᶜ :=
    (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have hd : Disjoint M J := disjoint_left.mpr fun _ a b => mem_compl.mp (js b) a
  have cover : Contacts H M J Mᶜ :=
    fun _ im _ bj _ ic _ => ⟨js bj,mem_compl.mpr (fun h => hi im h ic.ne ic)⟩
  have size := contact_bound hi hd cover ⟨b,(ReflTransGen.single first).tail second⟩
  rw [inter_self] at size
  have sz₁ := card_erase_add_one ha
  have sz₂ := card_erase_add_one (mem_erase.mpr ⟨ab.ne.symm,hb⟩ : b ∈ Mᶜ.erase a)
  have sz₃ : J.card + 1 = ((Mᶜ.erase a).erase b).card :=
    card_erase_add_one (mem_erase.mpr ⟨by'.symm,mem_erase.mpr ⟨ay.symm,hy⟩⟩)
  have t : M.card + Mᶜ.card = n := by simp
  omega

/-- For any maximum independent set, including a mixed one, the same
side bound holds if its complement has no three disjoint edges. -/
theorem matching_lower (hn : 2 ≤ n) (hc : H.Connected)
    (hi : H.IsIndepSet (M : Set (Fin n))) (hm : M.card = H.indepNum) :
    2*H.indepNum + 1 ≤ F H + n + (matchNum H Mᶜ - 2) := by
  by_cases h₂ : 2 ≤ matchNum H Mᶜ
  · have := two_edge_lower hc hi h₂
    omega
  by_cases h : H.IsIndepSet (↑Mᶜ : Set (Fin n))
  · let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨v⟩ := hc.nonempty
    obtain ⟨w,e⟩ := hc.preconnected.exists_adj_of_nontrivial v
    have he : Mᶜ.Nonempty := by
      by_cases hv : v ∈ M
      · exact ⟨w,mem_compl.mpr (fun hw => hi hv hw e.ne e)⟩
      exact ⟨v,mem_compl.mpr hv⟩
    have := side_lower hi h he
    omega
  have edges : ∃ a ∈ Mᶜ, ∃ b ∈ Mᶜ, H.Adj a b := by
    by_contra! none
    exact h (fun _ a _ b _ => none _ a _ b)
  obtain ⟨a,ha,b,hb,ab⟩ := edges
  have := mixed_lower hi hm ha hb ab
  omega

/-- The bound depends on the matching number *inside* the chosen
minimum vertex cover. The two sides of a bipartition can be mixed. -/
theorem matching_half (hn : 2 ≤ n) (hc : H.Connected)
    (hi : H.IsIndepSet (M : Set (Fin n))) (hm : M.card = H.indepNum)
    (h : 2*n + 2*(matchNum H Mᶜ - 2) ≤ 3*H.indepNum + 2) :
    H.indepNum ≤ 2*F H := by
  have := matching_lower hn hc hi hm
  omega

/-- A consequence independent of the matching number when the
minimum vertex cover has at least four vertices. -/
theorem four_cover_lower (hc : H.Connected) (h : H.indepNum + 4 ≤ n) :
    5*H.indepNum + 6 ≤ 2*F H + 3*n := by
  obtain ⟨M,hi,hm⟩ := exists_isNIndepSet_indepNum (G := H)
  have := matching_lower (by omega) hc hi hm
  have := match_double H Mᶜ
  have size : M.card + Mᶜ.card = n := by simp
  omega

#print axioms contact_play
#print axioms side_play
#print axioms side_lower
#print axioms mixed_lower
#print axioms two_edge_lower
#print axioms matching_lower
#print axioms matching_half
#print axioms four_cover_lower
end EdgeLoss
