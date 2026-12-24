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
    (hr : ∀ i, root (b,i) ∈ P) (hf : ∀ i, leaf (b,i) false ∈ P)
    (k : ℕ) (hk : 3*k ≤ m) :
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
    have hroot (i : Fin m) (hi : 3*k ≤ i.val) : root (b,i) ∈ trim b k P :=
      mem_filter.mpr ⟨hr i,.inr hi⟩
    have hleaf (i : Fin m) (hi : 3*k ≤ i.val) : leaf (b,i) false ∈ trim b k P :=
      mem_filter.mpr ⟨hf i,.inr (.inl hi)⟩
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
    exact (ih (by omega)).trans (block b (by simp [u,v]) (by simp [u,w]) (by simp [v,w])
      ht (hroot u le_rfl) (hroot v (by simp [v])) (hroot w (by simp [w]))
      (hleaf u le_rfl) (hleaf w (by simp [w])))

/-- Starting with a hole at the second hub, empty all 6p roots and
sacrifice only 2p leaves. The untouched path and core are ready for
the same continuation as in the game before deletion. -/
theorem triple_play (p l : ℕ) (G : SimpleGraph Q) (c : Q) [Fintype Q] :
    ∃ S : Finset (Node l (3*p) Q), S.card = 2*p ∧
      (∀ v ∈ S, ∃ i f, v = leaf i f) ∧
      ReflTransGen (Jump (board l (3*p) G c false)) (univ.erase (sp (hub true)))
        (track l (3*p) c 0 true False \ S) := by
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
  let P : Finset (Node l (3*p) Q) := univ.erase (sp (hub true))
  let A := trim true p P
  let B := insert (sp (hub true)) ((A.erase (sp (hub false))).erase (sp d))
  have first : ReflTransGen (Jump (board l (3*p) G c false)) P A :=
    side true P (by simp [P]) (by simp [P,root,sp]) (by simp [P,leaf,sp]) p le_rfl
  have swap : Jump (board l (3*p) G c false) A B := by
    refine ⟨sp (hub false),sp d,sp (hub true),Edge.spine (.inl (.trunk false)),
      Edge.spine (.inr (.trunk true)),?_,?_,?_,?_⟩
    · simp [A,trim,P,sp,hub]
    · simp [A,trim,P,sp,hub,d]
    · simp [A,trim,P,sp]
    · ext; simp [B]
  have second : ReflTransGen (Jump (board l (3*p) G c false)) B (trim false p B) :=
    side false B (by simp [B,sp,hub]) (by simp [B,A,trim,P,root,sp])
      (by simp [B,A,trim,P,leaf,sp]) p le_rfl
  have hm (a : Bool) (i : Fin (3*p)) (f : Bool) :
      leaf (a,i) f ∈ S ↔ f = false ∧ i.val % 3 = 2 := by
    constructor
    · intro h
      obtain ⟨⟨b,j⟩,_,e⟩ := mem_image.mp h
      simp [missing,leaf,Fin.ext_iff] at e
      exact ⟨by tauto,by omega⟩
    · rintro ⟨rfl,h⟩
      refine mem_image.mpr ⟨(a,⟨i.val/3,by omega⟩),mem_univ _,?_⟩
      simp [missing,leaf,Fin.ext_iff]
      omega
  have finish : track l (3*p) c 0 true False \ S = trim false p B := by
    ext v
    rcases v with ((_ | b) | (i | x)) | ⟨⟨b,i⟩, _ | f⟩
    · simp [B,A,trim,P,S,missing,leaf,track,position,sp,hub,d]
    · cases b <;> simp [B,A,trim,P,S,missing,leaf,track,position,sp,hub,d]
    · simp [B,A,trim,P,S,missing,leaf,track,position,active,sp,hub,d]
    · simp [B,A,trim,P,S,missing,leaf,track,position,sp,hub,d]
    · cases b <;> simp [B,A,trim,P,S,missing,leaf,track,position,sp,i.isLt.not_ge]
    · rw [mem_sdiff,hm]
      cases b <;> cases f <;> simp [B,A,trim,P,track,position,sp,i.isLt.not_ge]
  rw [finish]
  exact (first.tail swap).trans second

#print axioms triple_play
end EdgeLoss.Gadget
end
