module

public import EdgeLoss.Prepare

@[expose] public section

/-!
# 問題13　跳び返しが三手になる局面を数える

I は守る独立な駒、J は残る駒。R には J に加えて、長さ二の道
i,c,b (i∈I, b∈J) ごとに i,c の少なくとも片方を入れる。
三手で I を二個失うときには R を二個減らせる。
-/

namespace EdgeLoss
open SimpleGraph Finset Relation
open scoped Classical

variable {n : ℕ} {H : SimpleGraph (Fin n)} {p I J R : Finset (Fin n)}

/-- A cover for paths of length two between the two kinds of pegs. -/
structure Reserve (H : SimpleGraph (Fin n)) (I J R : Finset (Fin n)) : Prop where
  ind : H.IsIndepSet (I : Set (Fin n))
  dis : Disjoint I J
  sub : J ⊆ R
  cover : ∀ i ∈ I, ∀ b ∈ J, ∀ c, H.Adj i c → H.Adj b c → i ∈ R ∨ c ∈ R

private lemma Reserve.shrink (h : Reserve H I J R) {A B : Finset (Fin n)}
    (ha : A ⊆ I) (hb : B ⊆ J) : Reserve H A B R :=
  ⟨fun _ hx _ hy => h.ind (ha hx) (ha hy), h.dis.mono ha hb, hb.trans h.sub,
    fun i hi b hb' => h.cover i (ha hi) b (hb hb')⟩

private lemma Reserve.promote (h : Reserve H I J R) {x : Fin n} {S : Finset (Fin n)}
    (hs : R ⊆ S) (hx : x ∈ S) (nj : x ∉ J) (good : ¬ ∃ i ∈ I, H.Adj i x) :
    Reserve H (insert x I) J S := by
  refine ⟨?_,disjoint_insert_left.mpr ⟨nj,h.dis⟩,h.sub.trans hs,?_⟩
  · intro a ha b hb ne e
    rcases mem_insert.mp ha with rfl | ha'
    · rcases mem_insert.mp hb with rfl | hb'
      · exact ne rfl
      · exact good ⟨_,hb',e.symm⟩
    rcases mem_insert.mp hb with rfl | hb'
    · exact good ⟨_,ha',e⟩
    exact h.ind ha' hb' ne e
  intro i hi b hb c ic bc
  rcases mem_insert.mp hi with rfl | hi'
  · exact Or.inl hx
  exact (h.cover i hi' b hb c ic bc).imp (fun h => hs h) (fun h => hs h)

/-- A site outside both sets and with no neighbour in J may be
removed from the cover. -/
private lemma Reserve.release (h : Reserve H I J R) {x : Fin n}
    (hi : x ∉ I) (hj : x ∉ J) (hn : ¬ ∃ y ∈ J, H.Adj y x) :
    Reserve H I J (R.erase x) := by
  refine ⟨h.ind,h.dis,fun y hy => mem_erase.mpr ⟨?_,h.sub hy⟩,?_⟩
  · rintro rfl; contradiction
  intro i im b bm c ic bc
  rcases h.cover i im b bm c ic bc with a | a
  · exact Or.inl (mem_erase.mpr ⟨by rintro rfl; contradiction,a⟩)
  exact Or.inr (mem_erase.mpr ⟨by rintro rfl; exact hn ⟨b,bm,bc⟩,a⟩)

private lemma two_jumps {a b c i : Fin n} (e : H.Adj a b) (f : H.Adj b c)
    (g : H.Adj i c) (ha : a ∈ p) (hb : b ∈ p) (hc : c ∉ p) (hi : i ∈ p)
    (ia : i ≠ a) (ib : i ≠ b) :
    ReflTransGen (Jump H) p ((p.erase a).erase i) := by
  have step : Jump H p (insert c ((p.erase a).erase b)) :=
    jump_fin.mpr ⟨a,b,c,e,f,ha,hb,hc,rfl⟩
  refine (ReflTransGen.single step).tail (jump_fin.mpr ⟨i,c,b,g,f.symm,
    by simp [ia,ib,hi],mem_insert_self _ _,by simp [f.ne],?_⟩)
  have := e.ne
  ext
  simp only [mem_erase,mem_insert]
  grind

/-- A two-peg loss has a witness edge b,c. After this step neither
endpoint belongs to B or has a neighbour there. -/
inductive Defence (H : SimpleGraph (Fin n)) (I J A B : Finset (Fin n)) : Prop
  | single {z : Fin n} (sub : I.erase z ⊆ A)
  | pair {z i b c : Fin n} (sub : (I.erase i).erase z ⊆ A) (bj : b ∈ J)
      (bc : H.Adj b c) (ic : H.Adj i c) (bn : b ∉ B) (cn : c ∉ B)
      (be : ¬ ∃ y ∈ B, H.Adj y b) (ce : ¬ ∃ y ∈ B, H.Adj y c)

private def Advance (H : SimpleGraph (Fin n)) (I J R : Finset (Fin n)) : Prop :=
  ∃ A B S : Finset (Fin n), ReflTransGen (Jump H) (I ∪ J) (A ∪ B) ∧
    Reserve H A B S ∧ B.card < J.card ∧
    2*I.card + 2*B.card + S.card ≤ 2*A.card + 2*J.card + R.card ∧
    B ⊆ J ∧ Defence H I J A B

private lemma basic_exchange (h : Reserve H I J R) {a i : Fin n}
    (ha : a ∈ J)
    (play : ReflTransGen (Jump H) (I ∪ J) (((I ∪ J).erase a).erase i)) :
    Advance H I J R := by
  have na : a ∉ I := disjoint_right.mp h.dis ha
  rw [erase_union_distrib,erase_eq_of_notMem na,erase_union_distrib] at play
  have ca := card_erase_add_one ha
  have c₁ := card_le_card (erase_subset i (J.erase a))
  have c₂ : I.card ≤ (I.erase i).card+1 := by
    by_cases he : i ∈ I
    · exact (card_erase_add_one he).ge
    rw [erase_eq_of_notMem he]
    omega
  exact ⟨_,_,R,play,h.shrink (erase_subset _ _) ((erase_subset _ _).trans
    (erase_subset _ _)),by omega,by omega,(erase_subset _ _).trans (erase_subset _ _),
    .single (z := i) (Subset.refl _)⟩

private lemma promote_landing (h : Reserve H I J R) {a b c : Fin n}
    (ha : a ∈ I ∪ J) (hb : b ∈ I ∪ J) (hc : c ∉ I ∪ J)
    (e : H.Adj a b) (f : H.Adj b c)
    (safe : ¬ ∃ i ∈ (I.erase a).erase b, H.Adj i c) : Advance H I J R := by
  let A := (I.erase a).erase b
  let B := (J.erase a).erase b
  have subA : A ⊆ I := (erase_subset _ _).trans (erase_subset _ _)
  have subB : B ⊆ J := (erase_subset _ _).trans (erase_subset _ _)
  have nc : c ∉ A := fun h => hc (mem_union_left _ (subA h))
  have nc' : c ∉ B := fun h => hc (mem_union_right _ (subB h))
  have size : I.card ≤ (insert c A).card ∧ B.card < J.card := by
    rw [card_insert_of_notMem nc]
    dsimp [A,B]
    by_cases ax : a ∈ I
    · have bx : b ∉ I := fun h' => h.ind ax h' e.ne e
      have by' := (mem_union.mp hb).resolve_left bx
      have ay : a ∉ J := disjoint_left.mp h.dis ax
      rw [erase_eq_of_notMem (by simp [bx] : b ∉ I.erase a),erase_eq_of_notMem ay]
      exact ⟨(card_erase_add_one ax).ge,card_erase_lt_of_mem by'⟩
    rw [erase_eq_of_notMem ax]
    have ly := (card_le_card (erase_subset b (J.erase a))).trans_lt
      (card_erase_lt_of_mem ((mem_union.mp ha).resolve_left ax))
    refine ⟨?_,ly⟩
    by_cases bx : b ∈ I
    · exact (card_erase_add_one bx).ge
    rw [erase_eq_of_notMem bx]; omega
  have step : Jump H (I ∪ J) (insert c A ∪ B) := by
    refine jump_fin.mpr ⟨a,b,c,e,f,ha,hb,hc,?_⟩
    ext
    simp [A,B]
    tauto
  obtain ⟨c₁,c₂⟩ := size
  have witness : Defence H I J (insert c A) B := by
    by_cases ax : a ∈ I
    · have bx : b ∉ I := fun h' => h.ind ax h' e.ne e
      refine .single (z := a) ?_
      simp only [A,erase_eq_of_notMem (by simp [bx] : b ∉ I.erase a)]
      exact subset_insert _ _
    refine .single (z := b) ?_
    simp only [A,erase_eq_of_notMem ax]
    exact subset_insert _ _
  have c₃ := card_insert_le c R
  exact ⟨_,_,insert c R,.single step,(h.shrink subA subB).promote (subset_insert _ _)
    (mem_insert_self _ _) nc' safe,c₂,by omega,subB,witness⟩

private lemma hard_exchange (h : Reserve H I J R) {a b c i : Fin n}
    (ha : a ∈ I) (hb : b ∈ J) (hc : c ∉ I ∪ J) (hi : i ∈ I) (ia : i ≠ a)
    (e : H.Adj a b) (f : H.Adj b c) (g : H.Adj i c)
    (bn : ¬ ∃ y ∈ J, H.Adj y b) (cn : ¬ ∃ y ∈ J.erase b, H.Adj y c)
    (ine : ¬ ∃ y ∈ J.erase b, H.Adj y i) : Advance H I J R := by
  have nb : b ∉ I := disjoint_right.mp h.dis hb
  have na : a ∉ J := disjoint_left.mp h.dis ha
  have ni : i ∉ J := disjoint_left.mp h.dis hi
  have ib : i ≠ b := by rintro rfl; contradiction
  have path := two_jumps e f g (mem_union_left J ha) (mem_union_right I hb)
    hc (mem_union_left J hi) ia ib
  rw [erase_union_distrib,erase_eq_of_notMem na,erase_union_distrib,erase_eq_of_notMem ni] at path
  let A := (I.erase a).erase i
  have sub : A ⊆ I := (erase_subset _ _).trans (erase_subset _ _)
  have ca := card_erase_add_one ha
  have ci : A.card + 1 = (I.erase a).card := card_erase_add_one (mem_erase.mpr ⟨ia,hi⟩)
  have cb := card_erase_add_one hb
  have br := h.sub hb
  have cn' : c ∉ J.erase b := fun h => hc (mem_union_right _ (mem_erase.mp h).2)
  have bn' : ¬ ∃ y ∈ J.erase b, H.Adj y b := by
    rintro ⟨y,hy,hyb⟩
    exact bn ⟨y,(mem_erase.mp hy).2,hyb⟩
  by_cases threat : ∃ x ∈ A, H.Adj x b
  case neg =>
    have eq : A ∪ J = insert b A ∪ J.erase b := by ext; simp; grind
    have safe := (h.shrink sub (erase_subset b J)).promote (Subset.refl R) br
      (notMem_erase _ _) threat
    have cnew := card_insert_of_notMem (show b ∉ A from fun h => nb (sub h))
    change ReflTransGen (Jump H) (I ∪ J) (A ∪ J) at path
    rw [eq] at path
    exact ⟨_,_,_,path,safe,by omega,by omega,erase_subset _ _,
      .pair (z := a) (i := i) (by rw [erase_right_comm]; exact subset_insert _ _)
        hb f g (notMem_erase _ _) cn' bn' cn⟩
  obtain ⟨x,hx,xb⟩ := threat
  have nx : x ∉ J := disjoint_left.mp h.dis (sub hx)
  have bx : b ∉ A := fun h => nb (sub h)
  have ax : a ∉ A := by simp [A]
  let B := (I.erase i).erase x
  let K := J.erase b
  have ck : K.card + 1 = J.card := cb
  have third : Jump H (A ∪ J) (B ∪ K) := by
    refine jump_fin.mpr ⟨x,b,a,xb,e.symm,mem_union_left J hx,mem_union_right A hb,
      by simp [na,ax],?_⟩
    have xa := (mem_erase.mp (mem_erase.mp hx).2).1
    ext y
    simp only [B,K,A,mem_insert,mem_union,mem_erase]
    grind
  have sub' : B ⊆ I := (erase_subset _ _).trans (erase_subset _ _)
  have n₁ : b ∉ B := fun h => nb (sub' h)
  have n₂ : b ∉ K := notMem_erase _ _
  have witness : Defence H I J B K := .pair (z := x) (i := i)
    (Subset.refl _) hb f g n₂ cn' bn' cn
  have short := (h.shrink sub' (erase_subset b J)).release n₁ n₂ bn'
  have ci' := card_erase_add_one hi
  have cx : B.card + 1 = (I.erase i).card :=
    card_erase_add_one (mem_erase.mpr ⟨(mem_erase.mp hx).1,sub hx⟩)
  have cr := card_erase_add_one br
  rcases h.cover i hi b hb c g f with hir | hcr
  · have rel := short.release (show i ∉ B by simp [B]) (show i ∉ K by simp [K,ni]) ine
    have := card_erase_add_one (mem_erase.mpr ⟨ib,hir⟩ : i ∈ R.erase b)
    exact ⟨_,_,_,path.tail third,rel,by omega,by omega,erase_subset _ _,witness⟩
  have rel := short.release (show c ∉ B from fun h => hc (mem_union_left _ (sub' h)))
    (show c ∉ K from fun h => hc (mem_union_right _ (mem_erase.mp h).2)) cn
  have := card_erase_add_one (mem_erase.mpr ⟨f.ne.symm,hcr⟩ : c ∈ R.erase b)
  exact ⟨_,_,_,path.tail third,rel,by omega,by omega,erase_subset _ _,witness⟩

private lemma reserve_step (h : Reserve H I J R) (step : Jump H (I ∪ J) p) :
    Advance H I J R := by
  obtain ⟨a,b,c,e,f,ha,hb,hc,rfl⟩ := jump_fin.mp step
  by_cases danger : ∃ i ∈ (I.erase a).erase b, H.Adj i c
  case neg => exact promote_landing h ha hb hc e f danger
  obtain ⟨i,im,g⟩ := danger
  obtain ⟨ib,im⟩ := mem_erase.mp im
  obtain ⟨ia,hi⟩ := mem_erase.mp im
  have hi' := mem_union_left J hi
  by_cases aj : a ∈ J
  · exact basic_exchange h aj (two_jumps e f g ha hb hc hi' ia ib)
  have ai := (mem_union.mp ha).resolve_right aj
  have bj := (mem_union.mp hb).resolve_left (fun h' => h.ind ai h' e.ne e)
  have ni := disjoint_left.mp h.dis hi
  by_cases bn : ∃ y ∈ J, H.Adj y b
  · obtain ⟨y,hy,ey⟩ := bn
    have iy : i ≠ y := by rintro rfl; contradiction
    exact basic_exchange h hy (two_jumps ey f g (mem_union_right _ hy) hb hc hi' iy ib)
  by_cases cn : ∃ y ∈ J.erase b, H.Adj y c
  · obtain ⟨y,hy,ey⟩ := cn
    obtain ⟨yb,hy⟩ := mem_erase.mp hy
    have ya : y ≠ a := by rintro rfl; contradiction
    have path := two_jumps e f ey ha hb hc (mem_union_right _ hy) ya yb
    rw [erase_right_comm] at path
    exact basic_exchange h hy path
  by_cases ine : ∃ y ∈ J.erase b, H.Adj y i
  · obtain ⟨y,hy,ey⟩ := ine
    obtain ⟨yb,hy⟩ := mem_erase.mp hy
    exact basic_exchange h hy (two_jumps ey g f (mem_union_right _ hy) hi' hc hb yb.symm ib.symm)
  exact hard_exchange h ai bj hc hi ia e f g bn cn ine

/-- The same strategy also records which vertices can account for
the occasional second peg lost in a single step. -/
theorem defence_step (hi : H.IsIndepSet (I : Set (Fin n))) (hd : Disjoint I J)
    (step : Jump H (I ∪ J) p) :
    ∃ A B : Finset (Fin n), ReflTransGen (Jump H) (I ∪ J) (A ∪ B) ∧
      H.IsIndepSet (A : Set (Fin n)) ∧ Disjoint A B ∧ B.card < J.card ∧
      B ⊆ J ∧ Defence H I J A B := by
  have all : Reserve H I J univ :=
    ⟨hi,hd,subset_univ _,fun i _ _ _ _ _ _ => .inl (mem_univ i)⟩
  obtain ⟨A,B,_,play,h,sm,_,sub,shape⟩ := reserve_step all step
  exact ⟨A,B,play,h.ind,h.dis,sm,sub,shape⟩

/-- A bound in terms of a cover for the paths of length two. -/
theorem reserve_play (h : Reserve H I J R) :
    ∃ p, ReflTransGen (Jump H) (I ∪ J) p ∧ (¬ ∃ q, Jump H p q) ∧
      2*I.card ≤ 2*p.card + 2*J.card + R.card := by
  induction he : J.card using Nat.strong_induction_on generalizing I J R with
  | ind m ih =>
    by_cases hj : ∃ q, Jump H (I ∪ J) q
    · obtain ⟨q,step⟩ := hj
      obtain ⟨A,B,S,path,hr,sm,le,_⟩ := reserve_step h step
      obtain ⟨p,play,stop,size⟩ := ih _ (show B.card < m by omega) hr rfl
      exact ⟨p,path.trans play,stop,by omega⟩
    have := card_le_card (subset_union_left (s₁ := I) (s₂ := J))
    exact ⟨_,.refl,hj,by omega⟩

theorem reserve_bound (h : Reserve H I J R)
    (hp : ∃ x, ReflTransGen (Jump H) ({x} : Finset (Fin n))ᶜ (I ∪ J)) :
    2*I.card ≤ 2*F H + 2*J.card + R.card := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨p,play,stop,size⟩ := reserve_play h
  have hf : Finish H p := by
    refine ⟨⟨x,?_⟩,stop⟩
    convert hx.trans play using 1
    ext; simp
  have := le_F hf
  omega

/-- Select a suitable opening before estimating the number of reserve
vertices. If α is unattainable, the additive constant 4 is sharp on K₂,t. -/
theorem reserve_lower (hn : 2 ≤ n) (hc : H.Connected) :
    F H = H.indepNum ∨ 5*H.indepNum + 4 ≤ 2*F H + 3*n := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨I,hi,hm⟩ := exists_isNIndepSet_indepNum (G := H)
  have maxI {S : Finset (Fin n)} (hs : H.IsIndepSet (S : Set (Fin n)))
      (he : S.card = H.indepNum) :
      Maximal (fun J : Finset (Fin n) => H.IsIndepSet (J : Set (Fin n))) S := by
    refine ⟨hs,fun J hJ hsub => ?_⟩
    exact (eq_of_subset_of_card_le hsub (hJ.card_le_indepNum.trans_eq he.symm)).ge
  have size : I.card + Iᶜ.card = n := by simp
  by_cases edge : ∃ a ∉ I, ∃ b ∉ I, H.Adj a b
  · right
    obtain ⟨a,na,b,nb,e⟩ := edge
    obtain ⟨c,hc',f⟩ := neighbor_in_maximal (maxI hi hm) nb
    let K := (Iᶜ.erase a).erase b
    have r : Reserve H I K Iᶜ := by
      have sub : K ⊆ Iᶜ := (erase_subset _ _).trans (erase_subset _ _)
      refine ⟨hi,disjoint_left.mpr (fun _ h h' => mem_compl.mp (sub h') h),sub,?_⟩
      intro i h b _ c g _
      exact Or.inr (mem_compl.mpr (fun h' => hi h h' g.ne g))
    have ac : a ≠ c := by rintro rfl; contradiction
    have play : Jump H ({c} : Finset (Fin n))ᶜ (I ∪ K) := by
      refine jump_fin.mpr ⟨a,b,c,e,f,by simp [ac],by simp [f.ne],by simp,?_⟩
      ext x
      simp [K]
      grind
    have := reserve_bound r ⟨c,.single play⟩
    have s := card_erase_add_one (mem_compl.mpr na)
    have t : K.card + 1 = (Iᶜ.erase a).card :=
      card_erase_add_one (mem_erase.mpr ⟨e.ne.symm,mem_compl.mpr nb⟩)
    omega
  push Not at edge
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨w,e⟩ := hc.preconnected.exists_adj_of_nontrivial v
  obtain ⟨c,nc⟩ : ∃ c, c ∉ I := by
    by_cases h : v ∈ I
    · exact ⟨w,fun h' => hi h h' e.ne e⟩
    exact ⟨v,h⟩
  by_cases hj : ∃ q, Jump H (univ.erase c) q
  case neg =>
    have hf : Finish H (univ.erase c) := by
      refine ⟨⟨c,?_⟩,hj⟩
      have e : ReflTransGen (Jump H) (univ.erase c) (univ.erase c) := .refl
      convert e using 1
      ext; simp
    have sub : I ⊆ univ.erase c := fun y hy =>
      mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩
    exact .inl (le_antisymm (F_le_indepNum hc) (hm ▸ (card_le_card sub).trans (le_F hf)))
  right
  obtain ⟨_,a,b,z,ab,bz,ha,_,hz,_⟩ := hj
  have az : a ≠ c := (mem_erase.mp ha).1
  have eq : z = c := by simpa using hz
  subst z
  have hb : b ∈ I := by by_contra h; exact edge b h c nc bz
  have na : a ∉ I := fun h => hi h hb ab.ne ab
  have fork {a c y : Fin n} (na : a ∉ I) (nc : c ∉ I) (hy : y ∈ I) (ne : a ≠ c)
      (yb : y ≠ b) (ab : H.Adj a b) (bc : H.Adj b c) (yc : H.Adj y c) :
      5*H.indepNum + 4 ≤ 2*F H + 3*n := by
    let K := (Iᶜ.erase a).erase c
    let A := I.erase y
    have ya : y ≠ a := by rintro rfl; contradiction
    have r : Reserve H A K K := by
      have sub : K ⊆ Iᶜ := (erase_subset _ _).trans (erase_subset _ _)
      have ss : A ⊆ I := erase_subset _ _
      refine ⟨fun _ h _ h' => hi (ss h) (ss h'),disjoint_left.mpr
        (fun _ h h' => mem_compl.mp (sub h') (ss h)),Subset.refl _,?_⟩
      intro i h j hj x g f
      exact (edge j (mem_compl.mp (sub hj)) x (fun hx => hi (ss h) hx g.ne g) f).elim
    have play := two_jumps ab bc yc (p := ({c} : Finset (Fin n))ᶜ)
      (by simp [ne]) (by simp [bc.ne]) (by simp) (by simp [yc.ne]) ya yb
    rw [show ((({c} : Finset (Fin n))ᶜ).erase a).erase y = A ∪ K by
      ext x; simp [A,K]; grind] at play
    have := reserve_bound r ⟨c,play⟩
    have s := card_erase_add_one (mem_compl.mpr na)
    have t : K.card + 1 = (Iᶜ.erase a).card :=
      card_erase_add_one (mem_erase.mpr ⟨ne.symm,mem_compl.mpr nc⟩)
    have u : A.card + 1 = I.card := card_erase_add_one hy
    omega
  by_cases ay : ∃ y ∈ I, y ≠ b ∧ H.Adj y a
  · obtain ⟨y,hy,ne,h⟩ := ay
    exact fork nc na hy az.symm ne bz.symm ab.symm h
  have h' : H.IsIndepSet (↑(insert a (I.erase b)) : Set (Fin n)) := by
    intro u hu v hv ne h
    rcases mem_insert.mp hu with rfl | hu₁ <;> rcases mem_insert.mp hv with rfl | hv₁
    · exact ne rfl
    · exact ay ⟨_,(mem_erase.mp hv₁).2,(mem_erase.mp hv₁).1,h.symm⟩
    · exact ay ⟨_,(mem_erase.mp hu₁).2,(mem_erase.mp hu₁).1,h⟩
    exact hi (mem_erase.mp hu₁).2 (mem_erase.mp hv₁).2 ne h
  have sz : (insert a (I.erase b)).card = H.indepNum := by
    rw [card_insert_of_notMem (by simp [na]),card_erase_add_one hb,hm]
  obtain ⟨y,hy,hyc⟩ := neighbor_in_maximal (maxI h' sz) (v := c) (by simp [az.symm,nc])
  rcases mem_insert.mp hy with rfl | hy
  · exact (edge c nc _ na hyc).elim
  exact fork na nc (mem_erase.mp hy).2 az (mem_erase.mp hy).1 ab bz hyc.symm

theorem reserve_half (hn : 2 ≤ n) (hc : H.Connected)
    (h : 3*n ≤ 4*H.indepNum + 4) : H.indepNum ≤ 2*F H := by
  rcases reserve_lower hn hc with h' | h' <;> omega

#print axioms reserve_play
#print axioms reserve_bound
#print axioms reserve_lower
#print axioms reserve_half
end EdgeLoss
