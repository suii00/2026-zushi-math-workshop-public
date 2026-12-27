import SolitaireGain.RemovalSwap

/-!
Sufficient local laws for reordering batches in an arbitrary labelled transition
system. The two laws differ in the direction in which a batch can be postponed.
-/
namespace EdgeLoss.Batch.Local

variable {S A J : Type*} (r : A → S → S → Prop) (f : J → S → S → Prop)

def backwards : Prop := ∀ {j b s t u}, f j s t → r b t u →
  (∃ v, r b s v ∧ f j v u) ∨
  (∃ c, r c s u ∧ ∀ {x y}, r c x y →
     (∃ z, f j x z ∧ r b z y) ∨ (∃ z, r b x z ∧ f j z y))

def rev {L : Type*} (m : L → S → S → Prop) (a : L) (x y : S) := m a y x

def swaps : Prop := ∀ {a b x y z}, r a x y → r b y z → ∃ w, r b x w ∧ r a w z

inductive Chain : S → Multiset J → S → Prop
  | nil (s) : Chain s 0 s
  | snoc {s t u m j} (h : Chain s m t) (k : f j t u) : Chain s (j ::ₘ m) u

variable {f r} {s t u v : S} {a b : A} {j : J} {m n : Multiset J}

lemma Chain.trans (h : Chain f s m t) (k : Chain f t n u) : Chain f s (m+n) u := by
  induction k with
  | nil => simpa
  | snoc _ e ih => rw [Multiset.add_cons]; exact ih.snoc e

lemma Chain.cons (e : f j s t) (h : Chain f t m u) : Chain f s (j ::ₘ m) u := by
  simpa only [Multiset.cons_add, zero_add] using ((Chain.nil _).snoc e).trans h

lemma Chain.turn (h : Chain f s m t) : Chain (rev f) t m s := by
  induction h with
  | nil => exact .nil _
  | snoc _ e ih => exact Chain.cons e ih

def CanSwap (r : A → S → S → Prop) (f : J → S → S → Prop) :=
  ∀ {a b s t u v m}, r a s t → Chain f t m u → r b u v →
    ∃ l i k x y z w, m = l+i+k ∧ Chain f s l x ∧ r b x y ∧ Chain f y i z ∧
      r a z w ∧ Chain f w k v

theorem from_right (d : swaps r) (e : backwards r f) : CanSwap r f := by
  intro a b s t u v m ha h hb
  induction h generalizing b v with
  | nil =>
    obtain ⟨x,y,z⟩ := d ha hb
    exact ⟨0,0,0,s,x,x,v,by simp,.nil _,y,.nil _,z,.nil _⟩
  | @snoc _ _ n j _ move ih =>
    rcases e move hb with ⟨p,hp,hf⟩ | ⟨c,hc,expand⟩
    · obtain ⟨l,i,k,x,y,z,w,eq,hx,hy,hz,hw,ht⟩ := ih hp
      exact ⟨l,i,j ::ₘ k,x,y,z,w,by simp [eq],hx,hy,hz,hw,ht.snoc hf⟩
    · obtain ⟨l,i,k,x,y,z,w,eq,hx,hy,hz,hw,ht⟩ := ih hc
      rcases expand hy with ⟨p,step,rem⟩ | ⟨p,rem,step⟩
      · exact ⟨j ::ₘ l,i,k,p,y,z,w,by simp [eq],hx.snoc step,rem,hz,hw,ht⟩
      · exact ⟨l,j ::ₘ i,k,x,p,z,w,by simp [eq],hx,rem,Chain.cons step hz,hw,ht⟩

theorem from_left (d : swaps r) (e : backwards (rev r) (rev f)) : CanSwap r f := by
  have dr : swaps (rev r) := by
    intro a b x y z h k
    obtain ⟨w,j,l⟩ := d k h
    exact ⟨w,l,j⟩
  intro a b s t u v m ha h hb
  obtain ⟨l,i,k,x,y,z,w,eq,hx,hy,hz,hw,ht⟩ := from_right (r := rev r) (f := rev f) dr e (s := v) (t := u) (u := t) (v := s) hb h.turn ha
  exact ⟨k,i,l,w,z,y,x,by rw [eq]; ac_rfl,ht.turn,hw,hz.turn,hy,hx.turn⟩

def Play (r : A → S → S → Prop) (f : J → S → S → Prop) :
    List A → S → Multiset J → S → Prop
  | [], x, l, y => Chain f x l y
  | a :: as, x, l, y => ∃ i k p q, l = i+k ∧ Chain f x i p ∧ r a p q ∧ Play r f as q k y

variable {as bs : List A}

lemma Play.before (c : Chain f s m t) (h : Play r f as t n u) : Play r f as s (m+n) u := by
  cases as with
  | nil => exact c.trans h
  | cons _ _ =>
    obtain ⟨i,k,p,q,eq,hp,hq,l⟩ := h
    exact ⟨m+i,k,p,q,by rw [eq,add_assoc],c.trans hp,hq,l⟩

theorem Play.permute (law : CanSwap r f) (perm : as.Perm bs) (h : Play r f as s m t) :
    Play r f bs s m t := by
  induction perm generalizing s m with
  | nil => exact h
  | cons _ _ ih =>
    obtain ⟨i,k,p,q,eq,hp,hq,l⟩ := h
    exact ⟨i,k,p,q,eq,hp,hq,ih l⟩
  | swap =>
    obtain ⟨p,o,s₁,s₂,e,hp,ha,q,n,s₃,s₄,g,hq,hb,tail⟩ := h
    obtain ⟨l,i,k,x,y,z,w,eq,hx,hy,hz,hw,ht⟩ := law ha hq hb
    exact ⟨p+l,i+(k+n),x,y,by simp only [e,g,eq,add_assoc],
      hp.trans hx,hy,i,k+n,z,w,rfl,hz,hw,Play.before ht tail⟩
  | trans _ _ ih ih' => exact ih' (ih h)

end EdgeLoss.Batch.Local

noncomputable section
open scoped Classical
open Finset

namespace EdgeLoss.Batch.Local

variable {V : Type} {J L : Type*} (g : Board V J) (p : L → Finset V)
    (guard : L → Finset V → Prop)

def Step : J ⊕ L → Finset V → Finset V → Prop
  | .inl j, s, t => Fire g j s t
  | .inr l, s, t => guard l s ∧ Remove (p l) s t

def Up (ok : Finset V → Prop) : Prop :=
  ∀ {s t}, s ⊆ t → ok s → ok t

def Down (ok : Finset V → Prop) : Prop :=
  ∀ {s t}, s ⊆ t → ok t → ok s

def GoodLeft (ok : Finset V → Prop) : Prop :=
  Up ok ∨ ∃ v, ∀ s, ok s ↔ v ∉ s

def GoodRight (ok : Finset V → Prop) : Prop :=
  Down ok ∨ ∃ v, ∀ s, ok s ↔ v ∈ s

lemma removals : swaps (@Remove V) := fun h k => disjoint_swap h k

lemma right_law (cond : ∀ l, GoodRight (guard l)) :
    backwards Remove (Step g p guard) := by
  intro j b s t u h k
  cases j with
  | inl j =>
    by_cases hit : g.put j ∈ b
    · obtain ⟨r,sep⟩ := absorb h k hit
      exact Or.inr ⟨_,r,fun h' => expand hit sep h'⟩
    · exact Or.inl (commute h k hit)
  | inr l =>
    change guard l s ∧ Remove (p l) s t at h
    obtain ⟨a,h⟩ := h
    obtain ⟨w,hb,hp⟩ := disjoint_swap h k
    by_cases valid : guard l w
    · exact Or.inl ⟨w,hb,valid,hp⟩
    · obtain ⟨v,gv⟩ : ∃ v, ∀ z, guard l z ↔ v ∈ z := by
        rcases cond l with d | e
        · exact (valid (d (by rw [hb.2]; exact sdiff_subset) a)).elim
        · exact e
      have vb : v ∈ b := by
        by_contra no
        exact valid ((gv w).mpr (by rw [hb.2]; exact mem_sdiff.mpr ⟨(gv _).mp a,no⟩))
      refine Or.inr ⟨p l ∪ b, ?_, ?_⟩
      · simp only [Remove,Finset.subset_iff,Finset.ext_iff,mem_sdiff,mem_union] at *
        grind
      · intro x y e
        have gx : guard l x := (gv x).mpr (e.1 (mem_union_right _ vb))
        refine Or.inl ⟨x \ p l, ⟨gx, ?_⟩, ?_⟩ <;>
          simp only [Remove,Finset.subset_iff,Finset.ext_iff,mem_sdiff,mem_union] at * <;> grind

lemma left_law (cond : ∀ l, GoodLeft (guard l)) :
    backwards (rev Remove) (rev (Step g p guard)) := by
  intro j a u t s h k
  change Remove a s t at k
  cases j with
  | inl j =>
    change Fire g j t u at h
    by_cases hit : g.put j ∈ a
    · have sep : ∀ v ∈ g.take j, v ∉ a := by
        intro v hv
        have vt := h.1 hv
        rw [k.2] at vt
        exact (mem_sdiff.mp vt).2
      refine Or.inr ⟨a.erase (g.put j) ∪ g.take j, ?_, ?_⟩
      · change Remove _ s u
        simp only [Remove,Fire,Finset.subset_iff,Finset.ext_iff,mem_sdiff,
          mem_union,mem_erase,mem_insert] at *
        grind
      · intro y x e
        rcases expand hit sep e with ⟨z,f,r⟩ | ⟨z,r,f⟩
        · exact Or.inr ⟨z,r,f⟩
        · exact Or.inl ⟨z,f,r⟩
    · refine Or.inl ⟨insert (g.put j) (s \ g.take j), ?_, ?_⟩ <;>
        simp only [rev,Step,Remove,Fire,Finset.subset_iff,Finset.ext_iff,mem_sdiff,mem_insert] at * <;> grind
  | inr l =>
    change guard l t ∧ Remove (p l) t u at h
    obtain ⟨b,h⟩ := h
    obtain ⟨w,hp,ha⟩ := disjoint_swap k h
    by_cases valid : guard l s
    · exact Or.inl ⟨w,ha,valid,hp⟩
    · obtain ⟨v,gv⟩ : ∃ v, ∀ z, guard l z ↔ v ∉ z := by
        rcases cond l with d | e
        · exact (valid (d (by rw [k.2]; exact sdiff_subset) b)).elim
        · exact e
      have va : v ∈ a := by
        by_contra no
        apply valid
        apply (gv _).mpr
        intro vs
        apply (gv _).mp b
        rw [k.2]
        exact mem_sdiff.mpr ⟨vs,no⟩
      refine Or.inr ⟨p l ∪ a, ?_, ?_⟩
      · simp only [rev,Remove,Finset.subset_iff,Finset.ext_iff,mem_sdiff,mem_union] at *
        grind
      · intro y x e
        have gx : guard l (x \ a) := (gv _).mpr (fun q => (mem_sdiff.mp q).2 va)
        refine Or.inl ⟨x \ a, ⟨gx, ?_⟩, ?_⟩ <;>
          simp only [rev,Remove,Finset.subset_iff,Finset.ext_iff,mem_sdiff,mem_union] at * <;> grind

/-- Unrestricted positive tests may coexist with single vacancy tests,
or unrestricted negative tests with single presence tests. -/
theorem guarded (cond : (∀ l, GoodLeft (guard l)) ∨ (∀ l, GoodRight (guard l)))
    {as bs : List (Finset V)} {s t : Finset V} {m : Multiset (J ⊕ L)}
    (perm : as.Perm bs) (h : Play Remove (Step g p guard) as s m t) :
    Play Remove (Step g p guard) bs s m t := by
  apply Play.permute _ perm h
  rcases cond with d | d
  · exact from_left removals (left_law g p guard d)
  · exact from_right removals (right_law g p guard d)

end EdgeLoss.Batch.Local

namespace EdgeLoss.Batch.Local

/-- A rule may be enabled on an arbitrary subset of the contexts in
which the input is full and every output site is vacant. -/
structure PartialRule (V : Type) where
  take : Finset V
  give : Finset V
  ready : Finset V → Prop
  active : ∃ s, ready s
  adds : give.Nonempty
  valid : ∀ s, ready s → take ⊆ s ∧ ∀ x ∈ give, x ∉ s

namespace PartialRule

variable {V : Type} (q : PartialRule V)

def move (s t : Finset V) := q.ready s ∧ t = (s \ q.take) ∪ q.give

/-- Test just one ordinary rule between two arbitrary removals.
The original last state must be empty. -/
def test : Prop := ∀ {s a b x y}, Remove a s x → q.move x y → Remove b y ∅ →
    (∃ t u, q.move s t ∧ Remove b t u ∧ Remove a u ∅) ∨
    (∃ t u, Remove b s t ∧ q.move t u ∧ Remove a u ∅) ∨
    (∃ t u, Remove b s t ∧ Remove a t u ∧ q.move u ∅)

def unguarded : Prop :=
  ∃ c, q.give = {c} ∧ ∀ s, q.ready s ↔ q.take ⊆ s ∧ c ∉ s

lemma minimum (pass : q.test) (c : V) (hc : c ∈ q.give) :
    q.give = {c} ∧ q.ready q.take := by
  obtain ⟨x,h⟩ := q.active
  obtain ⟨px,apart⟩ := q.valid _ h
  have cx := apart c hc
  let y := (x \ q.take) ∪ q.give
  have ra : Remove {c} (insert c x) x := by
    simp only [Remove,Finset.ext_iff,Finset.subset_iff,mem_sdiff,mem_insert,mem_singleton]
    grind
  have rb : Remove y y ∅ := ⟨Subset.rfl,by simp⟩
  have cy : c ∈ y := mem_union_right _ hc
  rcases pass ra (show q.move x y from ⟨h,rfl⟩) rb with
    ⟨t,u,f,_,_⟩ | ⟨t,u,k,f,_⟩ | ⟨t,u,k,r,_⟩
  · exact ((q.valid _ f.1).2 _ hc (mem_insert_self ..)).elim
  · have eq : t = q.take := by
      simp only [Remove,y,Finset.ext_iff,Finset.subset_iff,mem_sdiff,mem_insert,mem_union] at k px
      ext z
      grind
    have g : q.give = {c} := by
      simp only [Remove,y,Finset.subset_iff,mem_insert,mem_union] at k
      ext z
      simp only [mem_singleton]
      grind
    exact ⟨g,eq ▸ f.1⟩
  · have ct := r.1 (mem_singleton_self c)
    rw [k.2] at ct
    exact ((mem_sdiff.mp ct).2 cy).elim

theorem necessary (pass : q.test) : q.unguarded := by
  obtain ⟨c,hc⟩ := q.adds
  obtain ⟨g,h⟩ := q.minimum pass c hc
  refine ⟨c,g,fun s => ⟨fun e => ⟨(q.valid _ e).1,(q.valid _ e).2 c hc⟩,?_⟩⟩
  rintro ⟨p,d⟩
  have ra : Remove (s \ q.take) s q.take := by
    simp only [Remove,Finset.ext_iff,Finset.subset_iff,mem_sdiff] at *
    grind
  have f : q.move q.take {c} := ⟨h,by simp [g]⟩
  have rb : Remove {c} {c} ∅ := ⟨Subset.rfl,by simp⟩
  rcases pass ra f rb with ⟨t,u,k,_,_⟩ | ⟨t,u,k,_,_⟩ | ⟨t,u,k,_,_⟩
  · exact k.1
  · exact (d (k.1 (mem_singleton_self c))).elim
  · exact (d (k.1 (mem_singleton_self c))).elim

theorem criterion : q.test ↔ q.unguarded := by
  refine ⟨q.necessary,?_⟩
  rintro ⟨c,g,h⟩ s a b x y ha f hb
  have c0 : c ∉ x := ((h x).mp f.1).2
  have p0 : q.take ⊆ x := ((h x).mp f.1).1
  have eq : b = y := by
    simp only [Remove,Finset.subset_iff,Finset.ext_iff,mem_sdiff,notMem_empty] at hb
    ext z
    grind
  subst b
  have ey := f.2.trans (congrArg ((x \ q.take) ∪ ·) g)
  by_cases cs : c ∈ s
  · refine Or.inr (Or.inl ⟨s \ y,a,⟨?_,rfl⟩,⟨(h _).mpr ⟨?_,?_⟩,?_⟩,Subset.rfl,by simp⟩) <;>
      simp only [Remove,Finset.subset_iff,Finset.ext_iff,mem_singleton,mem_sdiff,mem_union] at * <;>
      grind
  · refine Or.inl ⟨(s \ q.take) ∪ q.give,a,⟨(h _).mpr ⟨?_,cs⟩,rfl⟩,⟨?_,?_⟩,Subset.rfl,by simp⟩ <;>
      simp only [Remove,Finset.subset_iff,Finset.ext_iff,mem_singleton,mem_sdiff,mem_union] at * <;>
      grind

end PartialRule
end EdgeLoss.Batch.Local
