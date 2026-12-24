module

public import EdgeLoss.Terminal

@[expose] public section

/-!
# 問題13　守る駒と残る駒の間に辺がある局面

独立な駒を I とする。それ以外の駒が一つ減るごとに、I の駒は
高々二つ失うように指せる。跳び返した後の駒が孤立すれば、
その駒を新しい独立集合に加えてよい。
-/

namespace EdgeLoss
open SimpleGraph Finset Relation
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {p q I : Finset V}

private lemma jump_size (step : Jump G p q) : q.card + 1 = p.card := by
  obtain ⟨a,b,c,e,_,ha,hb,hc,rfl⟩ := step
  have h := card_erase_add_one (mem_erase.mpr ⟨e.ne.symm,hb⟩ : b ∈ p.erase a)
  have := card_erase_add_one ha
  rw [card_insert_of_notMem (by simp [hc])]
  omega

private lemma extend_indep {c : V} (hi : G.IsIndepSet (I : Set V))
    (h : ¬ ∃ x ∈ I, G.Adj x c) : G.IsIndepSet (↑(insert c I) : Set V) := by
  intro x hx y hy ne e
  rcases mem_insert.mp hx with rfl | hx'
  · rcases mem_insert.mp hy with rfl | hy
    · exact ne rfl
    · exact h ⟨_,hy,e.symm⟩
  rcases mem_insert.mp hy with rfl | hy
  · exact h ⟨_,hx',e⟩
  exact hi hx' hy ne e

/-- In one, two or three jumps we can keep 3|I| − 2|p| from decreasing.
The independent set can change. -/
private lemma close_step (hi : G.IsIndepSet (I : Set V)) (hs : I ⊆ p)
    (step : Jump G p q) :
    ∃ r K : Finset V, ReflTransGen (Jump G) p r ∧ r.card < p.card ∧ K ⊆ r ∧
      G.IsIndepSet (K : Set V) ∧ 3*I.card + 2*r.card ≤ 3*K.card + 2*p.card := by
  have size₁ := jump_size step
  obtain ⟨a,b,c,e,f,ha,hb,hc,rfl⟩ := step
  have path : ReflTransGen (Jump G) p (insert c ((p.erase a).erase b)) :=
    .single ⟨a,b,c,e,f,ha,hb,hc,rfl⟩
  let A := (I.erase a).erase b
  have sub : A ⊆ (p.erase a).erase b := erase_subset_erase _ (erase_subset_erase _ hs)
  have subI : A ⊆ I := (erase_subset _ _).trans (erase_subset _ _)
  have aind : G.IsIndepSet (A : Set V) := fun _ hx _ hy => hi (subI hx) (subI hy)
  have count : I.card ≤ A.card + 1 := by
    dsimp [A]
    by_cases ax : a ∈ I
    · have bx : b ∉ I := fun h => hi ax h e.ne e
      rw [erase_eq_of_notMem (by simp [bx])]
      exact (card_erase_add_one ax).ge
    rw [erase_eq_of_notMem ax]
    by_cases bx : b ∈ I
    · exact (card_erase_add_one bx).ge
    rw [erase_eq_of_notMem bx]
    omega
  by_cases threat : ∃ i ∈ A, G.Adj i c
  case neg =>
    have nc : c ∉ A := fun h => hc (hs (subI h))
    refine ⟨_,insert c A,path,by omega,insert_subset_insert _ sub,extend_indep aind threat,?_⟩
    rw [card_insert_of_notMem nc]
    omega
  obtain ⟨i,hiA,ic⟩ := threat
  have imem := sub hiA
  have reply : Jump G (insert c ((p.erase a).erase b)) ((p.erase a).erase i) := by
    refine ⟨i,c,b,ic,f.symm,mem_insert_of_mem imem,mem_insert_self _ _,by simp [f.ne],?_⟩
    have ne := e.ne.symm
    have ine := (mem_erase.mp imem).1
    ext x
    simp only [mem_insert,mem_erase]
    grind
  have size₂ := jump_size reply
  let B := A.erase i
  have subB : B ⊆ (p.erase a).erase i :=
    erase_subset_erase _ (sub.trans (erase_subset _ _))
  have subA : B ⊆ A := erase_subset _ _
  have bind : G.IsIndepSet (B : Set V) := fun _ hx _ hy => aind (subA hx) (subA hy)
  have cb : B.card + 1 = A.card := card_erase_add_one hiA
  have nb : b ∉ B := by simp [B,A]
  have bm : b ∈ (p.erase a).erase i :=
    mem_erase.mpr ⟨(mem_erase.mp imem).1.symm,mem_erase.mpr ⟨e.ne.symm,hb⟩⟩
  by_cases threat' : ∃ x ∈ B, G.Adj x b
  case neg =>
    refine ⟨_,insert b B,path.tail reply,by omega,insert_subset bm subB,
      extend_indep bind threat',?_⟩
    rw [card_insert_of_notMem nb]
    omega
  obtain ⟨x,hx,xb⟩ := threat'
  by_cases haI : a ∈ I
  case neg =>
    have nbI : b ∉ I := fun hh => hi (subI (subA hx)) hh xb.ne xb
    have eqA : A = I := by simp [A,haI,nbI]
    exact ⟨_,A,path,by omega,sub.trans (subset_insert _ _),aind,by rw [eqA]; omega⟩
  have na : a ∉ (p.erase a).erase i := by simp
  have third : Jump G ((p.erase a).erase i)
      (insert a ((((p.erase a).erase i).erase x).erase b)) :=
    ⟨x,b,a,xb,e.symm,subB hx,bm,na,rfl⟩
  have size₃ := jump_size third
  have ca : (B.erase x).card + 1 = B.card := card_erase_add_one hx
  have na' : a ∉ B.erase x := fun h => na (subB (mem_erase.mp h).2)
  have sub' : B.erase x ⊆ (((p.erase a).erase i).erase x).erase b := by
    intro y hy
    have hy' := mem_erase.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp (subA hy'.2)).1,mem_erase.mpr ⟨hy'.1,subB hy'.2⟩⟩
  have sub'' : insert a (B.erase x) ⊆ I :=
    insert_subset haI ((erase_subset _ _).trans (subA.trans subI))
  have ind' : G.IsIndepSet (↑(insert a (B.erase x)) : Set V) :=
    fun _ hy _ hz => hi (sub'' hy) (sub'' hz)
  refine ⟨_,_,(path.tail reply).tail third,by omega,insert_subset_insert _ sub',ind',?_⟩
  rw [card_insert_of_notMem na']
  omega

/-- From any position containing an independent set I one can finish
with at least |I| − 2|p ∖ I| pegs, even if I has occupied neighbours. -/
theorem close_play (hi : G.IsIndepSet (I : Set V)) (hs : I ⊆ p) :
    ∃ q, ReflTransGen (Jump G) p q ∧ (¬ ∃ r, Jump G q r) ∧
      3*I.card ≤ q.card + 2*p.card := by
  induction h : p.card using Nat.strong_induction_on generalizing p I with
  | ind m ih =>
    by_cases hj : ∃ r, Jump G p r
    · obtain ⟨_,step⟩ := hj
      obtain ⟨r,K,path,lt,sub,ind,bound⟩ := close_step hi hs step
      obtain ⟨q,play,stop,count⟩ := ih _ (show r.card < m by omega) ind sub rfl
      exact ⟨q,path.trans play,stop,by omega⟩
    have := card_le_card hs
    exact ⟨p,.refl,hj,by omega⟩

variable [Fintype V]

/-- No gap between I and J is needed. -/
theorem close_bound {J : Finset V} (hi : G.IsIndepSet (I : Set V))
    (hp : ∃ x, ReflTransGen (Jump G) (univ.erase x) (I ∪ J)) :
    I.card ≤ F G + 2*J.card := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨q,play,stop,count⟩ := close_play hi (subset_union_left (s₂ := J))
  have hf : Finish G q := ⟨⟨x,hx.trans play⟩,stop⟩
  have := le_F hf
  have := card_union_le I J
  omega

private lemma cover_jump {a b c : V} (e : G.Adj a b) (f : G.Adj b c) (n : a ≠ c) :
    Jump G (univ.erase c) ((univ.erase a).erase b) := by
  refine ⟨a,b,c,e,f,by simp [n],by simp [f.ne],by simp,?_⟩
  ext x
  simp only [mem_erase,mem_insert,mem_univ]
  grind

/-- An occupied edge of the cover can be cleared at no cost to I by
starting at a neighbouring hole. -/
private lemma cover_edge (hi : G.IsIndepSet (I : Set V)) {a b c : V}
    (e : G.Adj a b) (f : G.Adj b c) (n : a ≠ c) (ha : a ∉ I) (hb : b ∉ I) :
    3*I.card + 4 ≤ F G + 2*Fintype.card V := by
  let P := (univ.erase a).erase b
  have first : Jump G (univ.erase c) P := cover_jump e f n
  have sub : I ⊆ P := by
    intro y hy
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,
      mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩⟩
  obtain ⟨q,play,stop,count⟩ := close_play hi sub
  have hf : Finish G q := ⟨⟨c,play.head first⟩,stop⟩
  have := le_F hf
  have h := jump_size first
  have size := card_erase_add_one (mem_univ c)
  rw [card_univ] at size
  omega

/-- From a length-two path in the bipartite case, the other
neighbour of the starting hole can restore the shared vertex. -/
private lemma cover_fork (hi : G.IsIndepSet (I : Set V)) {a b c y : V}
    (e : G.Adj a b) (f : G.Adj b c) (n : a ≠ c) (ha : a ∉ I) (hc : c ∉ I)
    (h : G.Adj y c) (ny : y ≠ b) (na : y ≠ a) :
    3*I.card + 3 ≤ F G + 2*Fintype.card V := by
  let P := (univ.erase a).erase b
  let R := ((univ.erase a).erase c).erase y
  have first : Jump G (univ.erase c) P := cover_jump e f n
  have second : Jump G P R := by
    refine ⟨y,c,b,h,f.symm,by simp [P,ny,na],by simp [P,n.symm,f.ne.symm],by simp [P],?_⟩
    ext x
    simp only [P,R,mem_erase,mem_insert,mem_univ]
    grind
  have sub : I.erase y ⊆ R := by
    intro z hz
    obtain ⟨ne,hz⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨ne,mem_erase.mpr ⟨by rintro rfl; contradiction,
      mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩⟩⟩
  have hi' : G.IsIndepSet (↑(I.erase y) : Set V) :=
    fun _ hz _ hw => hi (mem_erase.mp hz).2 (mem_erase.mp hw).2
  obtain ⟨q,play,stop,count⟩ := close_play hi' sub
  have hf : Finish G q := ⟨⟨c,(play.head second).head first⟩,stop⟩
  have := le_F hf
  have h₁ := jump_size first
  have h₂ := jump_size second
  have size := card_erase_add_one (mem_univ c)
  rw [card_univ] at size
  by_cases hy : y ∈ I
  · have := card_erase_add_one hy
    omega
  rw [erase_eq_of_notMem hy] at count
  omega

/-- Unless α is attainable, the minimum cover costs at most 2τ−3 pegs.
The hole can be chosen after seeing the cover. -/
theorem cover_gain [Nontrivial V] (hc : G.Connected) :
    F G = G.indepNum ∨ 3*G.indepNum + 3 ≤ F G + 2*Fintype.card V := by
  obtain ⟨I,hi,hm⟩ := exists_isNIndepSet_indepNum (G := G)
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨w,e⟩ := hc.preconnected.exists_adj_of_nontrivial v
  obtain ⟨c,hcI⟩ : ∃ c, c ∉ I := by
    by_cases h : v ∈ I
    · exact ⟨w,fun h' => hi h h' e.ne e⟩
    exact ⟨v,h⟩
  by_cases hj : ∃ q, Jump G (univ.erase c) q
  case neg =>
    have hf : Finish G (univ.erase c) := ⟨⟨c,.refl⟩,hj⟩
    have sub : I ⊆ univ.erase c := fun y hy =>
      mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩
    exact .inl (le_antisymm (F_le_indepNum hc) (hm ▸ (card_le_card sub).trans (le_F hf)))
  right
  obtain ⟨_,a,b,z,ab,bz,ha,hb,hz,_⟩ := hj
  have az : a ≠ c := (mem_erase.mp ha).1
  have eq : z = c := by simpa using hz
  subst z
  by_cases h : b ∉ I
  · have := cover_edge hi bz.symm ab.symm az.symm hcI h
    omega
  have na : a ∉ I := fun h' => hi h' (not_not.mp h) ab.ne ab
  by_cases ac : G.Adj a c
  · have := cover_edge hi ac bz.symm ab.ne na hcI
    omega
  by_cases cy : ∃ y ∈ I, y ≠ b ∧ G.Adj y c
  · obtain ⟨y,hy,ne,hyc⟩ := cy
    have := cover_fork hi ab bz az na hcI hyc ne (by rintro rfl; contradiction)
    omega
  by_cases ay : ∃ y ∈ I, y ≠ b ∧ G.Adj y a
  · obtain ⟨y,hy,ne,hya⟩ := ay
    have := cover_fork hi bz.symm ab.symm az.symm hcI na hya ne (by rintro rfl; contradiction)
    omega
  have hi' : G.IsIndepSet (↑(I.erase b) : Set V) :=
    fun _ hx _ hy => hi (mem_erase.mp hx).2 (mem_erase.mp hy).2
  have ha' : G.IsIndepSet (↑(insert a (I.erase b)) : Set V) := by
    refine extend_indep hi' ?_
    rintro ⟨y,hy,e⟩
    exact ay ⟨y,(mem_erase.mp hy).2,(mem_erase.mp hy).1,e⟩
  have h' : G.IsIndepSet (↑(insert c (insert a (I.erase b))) : Set V) := by
    refine extend_indep ha' ?_
    rintro ⟨y,hy,e⟩
    rcases mem_insert.mp hy with rfl | hy
    · contradiction
    exact cy ⟨y,(mem_erase.mp hy).2,(mem_erase.mp hy).1,e⟩
  have bad := h'.card_le_indepNum
  rw [card_insert_of_notMem (by simp [az.symm,hcI]),card_insert_of_notMem (by simp [na])] at bad
  have := card_erase_add_one (not_not.mp h)
  omega

theorem cover_half [Nontrivial V] (hc : G.Connected)
    (h : 4*Fintype.card V ≤ 5*G.indepNum + 6) : G.indepNum ≤ 2*F G := by
  rcases cover_gain hc with h' | h' <;> omega

#print axioms close_play
#print axioms close_bound
#print axioms cover_gain
#print axioms cover_half

end EdgeLoss
