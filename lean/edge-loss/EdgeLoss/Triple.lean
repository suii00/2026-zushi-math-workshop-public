module

public import EdgeLoss.Odd

@[expose] public section

/-!
# 問題13　辺を削除した後に三本ずつ枝を処理する

同じ側の三つの根 u,v,w に対し、幹の隣接点 h が空いていれば、
u の葉から h に跳び、v から u に跳ぶ。続いて w の葉から h に跳び、
h から最初の葉に跳び戻る。これで三つの根と w の葉が空き、h は
再び空く。一方の側が終わると、中心を飛び越えて反対側へ移れる。
-/

noncomputable section
namespace EdgeLoss.Gadget
open EdgeLoss.Path Finset Relation
open scoped Classical

variable {l m : ℕ} {Q : Type} {G : SimpleGraph Q} {c : Q}

/-- Four jumps remove three roots and exactly one leaf. -/
private lemma block (b : Bool) {P : Finset (Node l m Q)}
    {u v w : Fin m} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hh : sp (hub b) ∉ P)
    (hu : root (b,u) ∈ P) (hv : root (b,v) ∈ P) (hw : root (b,w) ∈ P)
    (hx : leaf (b,u) false ∈ P) (hy : leaf (b,w) false ∈ P) :
    ReflTransGen (Jump (board l m G c false)) P
      (P \ {root (b,u),root (b,v),root (b,w),leaf (b,w) false}) := by
  let h : Node l m Q := sp (hub b)
  let A := insert h ((P.erase (leaf (b,u) false)).erase (root (b,u)))
  let B := insert (root (b,u)) ((A.erase (root (b,v))).erase h)
  let C := insert h ((B.erase (leaf (b,w) false)).erase (root (b,w)))
  have first : Jump (board l m G c false) P A :=
    ⟨_,_,_,Edge.fromLeaf _ _,Edge.toHub _ rfl,hx,hu,hh,by ext; simp [A,h]⟩
  have second : Jump (board l m G c false) A B := by
    refine ⟨root (b,v),h,root (b,u),Edge.toHub _ rfl,Edge.fromHub _ rfl,?_,?_,?_,by ext; simp [B]⟩
    · simp [h,A,root,leaf,sp,huv.symm,show (Sum.inr ((b,v),none) : Node l m Q) ∈ P from hv]
    · exact mem_insert_self _ _
    · simp [A,h,root,sp]
  have third : Jump (board l m G c false) B C := by
    refine ⟨leaf (b,w) false,root (b,w),h,Edge.fromLeaf _ _,Edge.toHub _ rfl,?_,?_,?_,by ext; simp [C]⟩
    · simp [B,A,h,root,leaf,sp,huw.symm,show (Sum.inr ((b,w),some false) : Node l m Q) ∈ P from hy]
    · simp [B,A,h,root,leaf,sp,huw.symm,hvw.symm,show (Sum.inr ((b,w),none) : Node l m Q) ∈ P from hw]
    · simp [B,h,root,sp]
  refine (((ReflTransGen.single first).tail second).tail third).tail ?_
  refine ⟨h,root (b,u),leaf (b,u) false,Edge.fromHub _ rfl,Edge.toLeaf _ _,?_,?_,?_,?_⟩
  · exact mem_insert_self _ _
  · simp [C,B,root,leaf,huw]
  · simp [C,B,A,root,leaf,h,sp]
  · ext x
    simp only [C,B,A,mem_insert,mem_erase,mem_sdiff,mem_singleton]
    grind

private def trim (b : Bool) (k : ℕ) (P : Finset (Node l m Q)) :=
  P.filter fun
    | .inr ((a,i),none) => a ≠ b ∨ 3*k ≤ i.val
    | .inr ((a,i),some f) => a ≠ b ∨ 3*k ≤ i.val ∨ f = true ∨ i.val % 3 ≠ 2
    | _ => True

private lemma side (b : Bool) (P : Finset (Node l m Q)) (hh : sp (hub b) ∉ P)
    (k : ℕ) (hk : 3*k ≤ m)
    (hr : ∀ i : Fin m, i.val < 3*k → root (b,i) ∈ P)
    (hf : ∀ i : Fin m, i.val < 3*k → leaf (b,i) false ∈ P) :
    ReflTransGen (Jump (board l m G c false)) P (trim b k P) := by
  induction k with
  | zero =>
    have he : trim b 0 P = P := by
      ext x
      rcases x with x | ⟨⟨a,i⟩,_ | f⟩ <;> simp [trim]
    rw [he]
  | succ k ih =>
    let u : Fin m := ⟨3*k, by omega⟩
    let v : Fin m := ⟨3*k+1, by omega⟩
    let w : Fin m := ⟨3*k+2, by omega⟩
    have hroot (i : Fin m) (hi : 3*k ≤ i.val) (hu : i.val < 3*(k+1)) : root (b,i) ∈ trim b k P :=
      mem_filter.mpr ⟨hr i hu,.inr hi⟩
    have hleaf (i : Fin m) (hi : 3*k ≤ i.val) (hu : i.val < 3*(k+1)) : leaf (b,i) false ∈ trim b k P :=
      mem_filter.mpr ⟨hf i hu,.inr (.inl hi)⟩
    have ht : sp (hub b) ∉ trim b k P := fun h => hh (mem_filter.mp h).1
    have he : trim b (k+1) P = trim b k P \ {root (b,u),root (b,v),root (b,w),leaf (b,w) false} := by
      ext x
      rcases x with x | ⟨⟨a,i⟩,_ | f⟩
      · simp [trim,root,leaf]
      · by_cases h : a = b <;> simp [trim,root,leaf,u,v,w,Fin.ext_iff,h]
        grind
      · by_cases h : a = b <;> simp [trim,root,leaf,u,v,w,Fin.ext_iff,h]
        cases f <;> simp; grind
    rw [he]
    exact (ih (by omega) (fun i h => hr i (by omega)) (fun i h => hf i (by omega))).trans
      (block b (by simp [u,v]) (by simp [u,w]) (by simp [v,w])
        ht (hroot u le_rfl (by simp [u])) (hroot v (by simp [v]) (by simp [v]; omega))
        (hroot w (by simp [w]) (by simp [w]; omega))
        (hleaf u le_rfl (by simp [u])) (hleaf w (by simp [w]) (by simp [w]; omega)))

private theorem leafSet (l p : ℕ) (Q : Type) :
    ∃ S : Finset (Node l (3*p) Q), S.card = 2*p ∧
      (∀ v ∈ S, ∃ i f, v = leaf i f) ∧
      ∀ (a : Bool) (i : Fin (3*p)) (f : Bool),
        leaf (a,i) f ∈ S ↔ f = false ∧ i.val % 3 = 2 := by
  let missing (x : Bool × Fin p) : Node l (3*p) Q :=
    leaf (x.1,⟨3*x.2.val+2,by omega⟩) false
  let S := univ.image missing
  have inj : Function.Injective missing := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    simp [missing,leaf,Fin.ext_iff] at h ⊢
    exact ⟨h.1,by omega⟩
  refine ⟨S,?_,?_,?_⟩
  · rw [show S = univ.image missing by rfl, card_image_of_injective _ inj]
    simp
  · intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact ⟨_,_,rfl⟩
  intro a i f
  constructor
  · intro h
    obtain ⟨⟨b,j⟩,_,e⟩ := mem_image.mp h
    simp [missing,leaf,Fin.ext_iff] at e
    exact ⟨by tauto,by omega⟩
  · rintro ⟨rfl,h⟩
    refine mem_image.mpr ⟨(a,⟨i.val/3,by omega⟩),mem_univ _,?_⟩
    simp [missing,leaf,Fin.ext_iff]
    omega

/-- Starting with a hole at the second hub, empty all 6p roots and
sacrifice only 2p leaves. The untouched path and core are ready for
the same continuation as in the game before deletion. -/
theorem triple_play (p l : ℕ) (G : SimpleGraph Q) (c : Q) [Fintype Q] :
    ∃ S : Finset (Node l (3*p) Q), S.card = 2*p ∧
      (∀ v ∈ S, ∃ i f, v = leaf i f) ∧
      ReflTransGen (Jump (board l (3*p) G c false)) (univ.erase (sp (hub true)))
        (track l (3*p) c 0 true False \ S) := by
  obtain ⟨S,hcard,hleaf,hm⟩ := leafSet l p Q
  refine ⟨S,hcard,hleaf,?_⟩
  let P : Finset (Node l (3*p) Q) := univ.erase (sp (hub true))
  let A := trim true p P
  let B := insert (sp (hub true)) ((A.erase (sp (hub false))).erase (sp d))
  have first : ReflTransGen (Jump (board l (3*p) G c false)) P A :=
    side true P (by simp [P]) p le_rfl (by simp [P,root,sp]) (by simp [P,leaf,sp])
  have swap : Jump (board l (3*p) G c false) A B := by
    refine ⟨sp (hub false),sp d,sp (hub true),Edge.spine (.inl (.trunk false)),
      Edge.spine (.inr (.trunk true)),?_,?_,?_,?_⟩
    · simp [A,trim,P,sp,hub]
    · simp [A,trim,P,sp,hub,d]
    · simp [A,trim,P,sp]
    · ext; simp [B]
  have second : ReflTransGen (Jump (board l (3*p) G c false)) B (trim false p B) :=
    side false B (by simp [B,sp,hub]) p le_rfl (by simp [B,A,trim,P,root,sp])
      (by simp [B,A,trim,P,leaf,sp])
  have nh (x : V l Q) : sp x ∉ S := by
    intro h
    obtain ⟨_,_,e⟩ := hleaf _ h
    cases e
  have nr (i : Index (3*p)) : root i ∉ S := by
    intro h
    obtain ⟨_,_,e⟩ := hleaf _ h
    cases e
  have finish : track l (3*p) c 0 true False \ S = trim false p B := by
    ext v
    rcases v with ((_ | b) | (i | x)) | ⟨⟨b,i⟩, _ | f⟩
    · simp [B,A,trim,P,track,position,sp,hub,d,show Sum.inl (Sum.inl none) ∉ S from nh d]
    · cases b <;> simp [B,A,trim,P,track,position,sp,hub,d,
        show Sum.inl (Sum.inl (some true)) ∉ S from nh (hub true)]
    · simp [B,A,trim,P,track,position,active,sp,
        show Sum.inl (Sum.inr (Sum.inl i)) ∉ S from nh (path i)]
    · simp [B,A,trim,P,track,position,sp,
        show Sum.inl (Sum.inr (Sum.inr x)) ∉ S from nh (core x)]
    · have h : Sum.inr ((b,i),none) ∉ S := nr (b,i)
      cases b <;> simp [B,A,trim,P,track,position,sp,i.isLt.not_ge,h]
    · rw [mem_sdiff,hm]
      cases b <;> cases f <;> simp [B,A,trim,P,track,position,sp,i.isLt.not_ge]
  rw [finish]
  exact (first.tail swap).trans second

/-- A hole at d lets the other hub pay for the return to the leaf. -/
private theorem rescue {u v w : Fin m} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    [Fintype Q] :
    ReflTransGen (Jump (board l m G c false)) (univ.erase (sp d))
      (univ \ {sp d, sp (hub true), sp (hub false),
        root (true,u), root (true,v), root (true,w)}) := by
  let a : Node l m Q := sp (hub true)
  let b : Node l m Q := sp (hub false)
  let x : Node l m Q := leaf (true,v) false
  let P : Finset (Node l m Q) := univ.erase (sp d)
  let A := insert (sp d) ((P.erase (root (true,u))).erase a)
  let B := insert a ((A.erase x).erase (root (true,v)))
  let C := insert (root (true,v)) ((B.erase (root (true,w))).erase a)
  let D := insert a ((C.erase b).erase (sp d))
  have one : Jump (board l m G c false) P A := by
    refine ⟨root (true,u),a,sp d,Edge.toHub _ rfl,Edge.spine (.inl (.trunk true)),?_,?_,?_,by ext; simp [A]⟩ <;>
      simp [P,a,sp,root,hub,d]
  have two : Jump (board l m G c false) A B := by
    refine ⟨x,root (true,v),a,Edge.fromLeaf _ _,Edge.toHub _ rfl,?_,?_,?_,by ext; simp [B]⟩ <;>
      simp [A,P,a,x,leaf,sp,root,huv.symm]
  have three : Jump (board l m G c false) B C := by
    refine ⟨root (true,w),a,root (true,v),Edge.toHub _ rfl,Edge.fromHub _ rfl,?_,?_,?_,by ext; simp [C]⟩ <;>
      simp [B,A,P,a,x,leaf,sp,root,huw.symm,hvw.symm]
  have four : Jump (board l m G c false) C D := by
    refine ⟨b,sp d,a,Edge.spine (.inl (.trunk false)),Edge.spine (.inr (.trunk true)),
      ?_,?_,?_,by ext; simp [D]⟩ <;> simp [C,B,A,P,a,b,x,sp,d,hub,root,leaf]
  refine ((((ReflTransGen.single one).tail two).tail three).tail four).tail ?_
  refine ⟨a,root (true,v),x,Edge.fromHub _ rfl,Edge.toLeaf _ _,?_,?_,?_,?_⟩
  · exact mem_insert_self _ _
  · simp [D,C,a,b,root,sp]
  · simp [D,C,B,a,b,x,leaf,root,sp]
  · ext y
    simp only [D,C,B,A,P,a,b,mem_insert,mem_univ,mem_erase,mem_sdiff,mem_singleton]
    by_cases e : y = x
    · simp [e,x,root,leaf,sp]
    grind


/-- After the five initial jumps both hubs are vacant. Leave d for
the path and spend one leaf per remaining triple of roots. -/
theorem rescue_play (p l : ℕ) (G : SimpleGraph Q) (c : Q) [Fintype Q] (hp : 0 < p) :
    ∃ S : Finset (Node l (3*p) Q), S.card = 2*p-1 ∧
      (∀ v ∈ S, ∃ i f, v = leaf i f) ∧
      ReflTransGen (Jump (board l (3*p) G c false)) (univ.erase (sp d))
        (track l (3*p) c 0 false False \ insert (sp (hub false)) S) := by
  let u : Fin (3*p) := ⟨3*(p-1), by omega⟩
  let v : Fin (3*p) := ⟨3*(p-1)+1, by omega⟩
  let w : Fin (3*p) := ⟨3*(p-1)+2, by omega⟩
  let P : Finset (Node l (3*p) Q) := univ \ {sp d, sp (hub true), sp (hub false),
    root (true,u), root (true,v), root (true,w)}
  have first : ReflTransGen (Jump (board l (3*p) G c false)) (univ.erase (sp d)) P :=
    rescue (by simp [u,v]) (by simp [u,w]) (by simp [v,w])
  let A := trim true (p-1) P
  have second : ReflTransGen (Jump (board l (3*p) G c false)) P A := by
    apply side true P (by simp [P,sp,hub,d]) (p-1) (by omega)
    · intro i hi
      simp [P,u,v,w,sp,root,Fin.ext_iff]
      omega
    · intros; simp [P,sp,root,leaf]
  have third : ReflTransGen (Jump (board l (3*p) G c false)) A (trim false p A) :=
    side false A (by simp [A,trim,P,sp,hub,d]) p le_rfl
      (by intros; simp [A,trim,P,sp,root]) (by intros; simp [A,trim,P,sp,root,leaf])
  obtain ⟨S,hcard,hleaf,hm⟩ := leafSet l p Q
  have hw : leaf (true,w) false ∈ S := by rw [hm]; simp [w]
  refine ⟨S.erase (leaf (true,w) false),?_,fun y hy => hleaf y (mem_erase.mp hy).2,?_⟩
  · rw [card_erase_of_mem hw,hcard]
  have nh (x : V l Q) : sp x ∉ S := by
    intro h
    obtain ⟨_,_,e⟩ := hleaf _ h
    cases e
  have nr (i : Index (3*p)) : root i ∉ S := by
    intro h
    obtain ⟨_,_,e⟩ := hleaf _ h
    cases e
  have eq : track l (3*p) c 0 false False \ insert (sp (hub false))
      (S.erase (leaf (true,w) false)) = trim false p A := by
    ext y
    rcases y with ((_ | b) | (i | x)) | ⟨⟨b,i⟩, _ | f⟩
    · simp [A,P,trim,leaf,root,track,position,sp,hub,d,show Sum.inl (Sum.inl none) ∉ S from nh d]
    · cases b <;> simp [A,P,trim,leaf,root,track,position,sp,hub,d,
        show Sum.inl (Sum.inl (some true)) ∉ S from nh (hub true)]
    · simp [A,P,trim,leaf,root,track,position,active,sp,
        show Sum.inl (Sum.inr (Sum.inl i)) ∉ S from nh (path i)]
    · simp [A,P,trim,leaf,root,track,position,sp,
        show Sum.inl (Sum.inr (Sum.inr x)) ∉ S from nh (core x)]
    · have h : Sum.inr ((b,i),none) ∉ S := nr (b,i)
      cases b <;> simp [A,P,trim,leaf,root,track,position,sp,u,v,w,Fin.ext_iff,h]; omega
    · rw [mem_sdiff,mem_insert,mem_erase,hm]
      cases b <;> simp [A,P,trim,leaf,root,track,position,sp,w,Fin.ext_iff] <;> grind
  rw [eq]
  exact (first.trans second).trans third

#print axioms triple_play
#print axioms rescue_play
end EdgeLoss.Gadget
end
