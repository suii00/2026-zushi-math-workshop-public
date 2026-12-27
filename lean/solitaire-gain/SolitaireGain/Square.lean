import SolitaireGain.RemovalSwap
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Splitting a play at the first jump which crosses between parts. -/
noncomputable section

namespace EdgeLoss.Square
open Finset SimpleGraph Relation
open scoped Classical

variable {V : Type} {G H K : SimpleGraph V}
variable {s p q t u : Finset V} {x a b y : V} {c : V → V}

abbrev Play (G : SimpleGraph V) := ReflTransGen (Jump G)

def move (i j k : V) (s : Finset V) := insert k ((s.erase i).erase j)

lemma lift_play (le : H ≤ G) (h : Play H s p) : Play G s p := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨i,j,k,e,f,hi,hj,hk,rfl⟩ := step
    exact ih.tail ⟨i,j,k,le e,le f,hi,hj,hk,rfl⟩

lemma hop {i j k : V} (e : G.Adj i j) (f : G.Adj j k)
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∉ s) : Play G s (move i j k s) :=
  .single ⟨i,j,k,e,f,hi,hj,hk,rfl⟩

/-- Replace only the vertices satisfying P by their values in t. -/
def copy (P : V → Prop) (t s : Finset V) :=
  t.filter P ∪ s.filter (fun i => ¬ P i)

lemma mem_copy {P : V → Prop} {i : V} :
    i ∈ copy P t s ↔ (P i ∧ i ∈ t) ∨ (¬ P i ∧ i ∈ s) := by
  simp only [copy, mem_union, mem_filter, and_comm]

/-- Keep only the jumps in selected connected parts, and allow a different
initial state outside those parts. -/
lemma project (P : V → Prop) (closed : ∀ i j, K.Adj i j → (P i ↔ P j))
    (le : ∀ i j, K.Adj i j → P i → G.Adj i j)
    (h : Play K s p) (u : Finset V) :
    Play G (copy P s u) (copy P p u) := by
  induction h with
  | refl => exact .refl
  | @tail q t _ step ih =>
    obtain ⟨i,j,k,e,f,hi,hj,hk,rfl⟩ := step
    have ij := closed _ _ e
    have jk := closed _ _ f
    by_cases h : P i
    · refine ih.tail ⟨i,j,k,le _ _ e h,le _ _ f (ij.mp h),?_,?_,?_,?_⟩ <;>
        simp only [Finset.ext_iff, mem_copy, mem_insert, mem_erase] <;> grind
    · have eq : copy P (insert k ((q.erase i).erase j)) u = copy P q u := by
        ext v
        simp only [mem_copy, mem_insert, mem_erase]
        grind
      rw [eq]
      exact ih

lemma replay {P : V → Prop} (closed : ∀ i j, K.Adj i j → (P i ↔ P j))
    (le : ∀ i j, K.Adj i j → P i → G.Adj i j)
    (h : Play K s p) (hu : ∀ i, P i → (i ∈ u ↔ i ∈ s)) :
    Play G u (copy P p u) := by
  have eq : copy P s u = u := by ext i; rw [mem_copy]; grind
  simpa only [eq] using project P closed le h u

/-- Restrict edges by a predicate on their endpoints. -/
def restrict (G : SimpleGraph V) (P : V → Prop) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ P i ∧ P j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def Quiet (K : SimpleGraph V) (a : V) := ∀ i, ¬ K.Adj a i

lemma still (h : Play K s t) (ha : Quiet K a) : a ∈ t ↔ a ∈ s := by
  induction h with
  | refl => rfl
  | tail _ f ih =>
    obtain ⟨i,j,k,e,g,_,_,_,rfl⟩ := f
    have i₁ : a ≠ i := by rintro rfl; exact ha _ e
    have i₂ : a ≠ j := by rintro rfl; exact ha _ g
    have i₃ : a ≠ k := by rintro rfl; exact ha _ g.symm
    simpa [i₁,i₂,i₃]

lemma carry (h : Play K s t) (ha : Quiet K a) :
    Play K (insert a s) (insert a t) := by
  induction h with
  | refl => exact .refl
  | tail _ f ih =>
    obtain ⟨i,j,k,e,g,hi,hj,hk,rfl⟩ := f
    have i₁ : a ≠ i := by rintro rfl; exact ha _ e
    have i₂ : a ≠ j := by rintro rfl; exact ha _ g
    have i₃ : a ≠ k := by rintro rfl; exact ha _ g.symm
    refine ih.tail ⟨i,j,k,e,g,?_,?_,?_,?_⟩ <;>
      simp only [Finset.ext_iff, mem_insert, mem_erase] <;> grind

/-- Only the component containing x moves. The extra peg at x is absorbed
by two genuine jumps through y. This is the application of DU = UD. -/
lemma exchange_exit {w : V} (le : K ≤ G) (qa : Quiet K a) (qy : Quiet K y)
    (ay : a ≠ y) (xa : G.Adj x a) (xy : G.Adj x y) (wx : G.Adj w x)
    (ys : y ∉ s) (xs : x ∉ s) (atp : a ∉ p) (wp : w ∈ p) (xp : x ∈ p)
    (h : Play K s p) : Play G (insert x s) (move w x a p) := by
  have step : Batch.Two K {x} {x,w} (insert x s) (p \ {x,w}) := by
    refine ⟨insert x s,s,p,_,.refl,⟨by simp,?_⟩,h,⟨?_,rfl⟩,.refl⟩
    · ext i
      simp only [mem_insert,mem_sdiff,mem_singleton]
      grind
    · simp only [Finset.subset_iff,mem_insert,mem_singleton]
      grind
  obtain ⟨d,e,f,g,l,⟨hd,rfl⟩,m,⟨hf,rfl⟩,r⟩ := (Batch.du_iff_ud K x w).mp step
  have yd : y ∉ d := by
    rw [still l qy]
    simp [xy.ne.symm,ys]
  have af : a ∉ f := by
    have : a ∉ f \ {x} := by
      rw [← still r qa]
      simp [atp]
    simpa [xa.ne.symm] using this
  have xf : x ∈ f := hf (by simp)
  have first : Jump G d (insert y (d \ {x,w})) := by
    refine ⟨w,x,y,wx,xy,hd (by simp),hd (by simp),yd,?_⟩
    ext i
    simp only [mem_insert,mem_sdiff,mem_singleton,mem_erase]
    grind
  have second : Jump G (insert y f) (insert a (f \ {x})) := by
    refine ⟨y,x,a,xy.symm,xa,by simp,by simp [xf],by simp [ay,af],?_⟩
    ext i
    simp only [mem_insert,mem_sdiff,mem_singleton,mem_erase]
    have fy := still m qy
    simp [yd] at fy
    grind
  have endeq : move w x a p = insert a (p \ {x,w}) := by
    ext i
    simp only [move,mem_insert,mem_erase,mem_sdiff,mem_singleton]
    grind
  rw [endeq]
  exact (((lift_play le l).tail first).trans (lift_play le (carry m qy))).tail second
    |>.trans (lift_play le (carry r qa))

/-- x,a,b,y are the four distinguished vertices. K has only edges internal
to the fibres of c. All four fibres have distinct labels, the vertices themselves. -/
structure Box (G K : SimpleGraph V) (c : V → V) (x a b y : V) : Prop where
  xa : G.Adj x a
  ab : G.Adj a b
  by' : G.Adj b y
  xy : G.Adj x y
  xb : x ≠ b
  ay : a ≠ y
  cx : c x = x
  ca : c a = a
  cb : c b = b
  cy : c y = y
  le : K ≤ G
  same : ∀ i j, K.Adj i j → c i = c j

lemma Box.rev (d : Box G K c x a b y) : Box G K c y b a x :=
  ⟨d.by'.symm,d.ab.symm,d.xa.symm,d.xy.symm,d.ay.symm,d.xb.symm,
   d.cy,d.cb,d.ca,d.cx,d.le,d.same⟩

/-- The start of the reverse play. -/
structure Ready (s : Finset V) (x a b y : V) : Prop where
  xs : x ∉ s
  as' : a ∈ s
  bs : b ∈ s
  ys : y ∉ s

lemma Ready.rev (d : Ready s x a b y) : Ready s y b a x :=
  ⟨d.ys,d.bs,d.as',d.xs⟩

def Repair (G : SimpleGraph V) (x y : V) (s t : Finset V) : Prop :=
  Play G (insert x s) t ∨ Play G (insert y s) t

lemma Repair.rev (h : Repair G x y s t) : Repair G y x s t := Or.symm h

lemma Box.work (d : Box G K c x a b y) (h : Play K s p) (Q : V → Prop)
    (l : Play G t u) (agree : ∀ i, Q (c i) → (i ∈ u ↔ i ∈ s)) :
    Play G t (copy (fun i => Q (c i)) p u) :=
  l.trans (replay (fun i j e => by rw [d.same i j e]) (fun _ _ e _ => d.le e) h agree)

lemma start (G : SimpleGraph V) (s : Finset V) : Play G s s := .refl

lemma push {i j k : V} (l : Play G t s) (e : G.Adj i j) (f : G.Adj j k)
    (ok : i ∈ s ∧ j ∈ s ∧ k ∉ s) : Play G t (move i j k s) :=
  l.trans (hop e f ok.1 ok.2.1 ok.2.2)

lemma join (h : Play G s t) (eq : t = u) : Play G s u := eq ▸ h

local macro "cells" : tactic =>
  `(tactic| (simp only [Finset.ext_iff, mem_copy, move, mem_insert, mem_erase]; grind (splits := 24)))

/-- The jump uses the middle vertex a and at least one of x,b. -/
lemma through_a {i k : V} (d : Box G K c x a b y) (r : Ready s x a b y) (h : Play K s p)
    (ia : G.Adj i a) (ak : G.Adj a k) (ip : i ∈ p) (ap : a ∈ p) (kp : k ∉ p)
    (ic : i = x ∨ i = b ∨ c i = a) (kc : k = x ∨ k = b ∨ c k = a)
    (touch : c i ≠ a ∨ c k ≠ a) : Repair G x y s (move i a k p) := by
  have ⟨xs,as',bs,ys⟩ := r
  have ⟨xa,ab,by',xy,xb,ay,cx,ca,cb,cy,_,_⟩ := d
  have ne := xa.ne
  have nf := ab.ne
  have ng := by'.ne
  have nk := xy.ne
  have ni := ia.ne
  have nj := ak.ne
  rcases ic with rfl | rfl | ui <;> rcases kc with eq | eq | uk
  · subst k
    contradiction
  · subst k
    left
    have l := d.work h (fun z => z ≠ i ∧ z ≠ y) (start G (insert i s)) (by cells)
    have l := push l xa.symm xy (by cells)
    have l := d.work h (· = i) l (by cells)
    have l := push l xy by'.symm (by cells)
    have l := d.work h (· = y) l (by cells)
    exact join l (by cells)
  · right
    have l := d.work h (fun z => z ≠ y ∧ z ≠ b) (start G (insert y s)) (by cells)
    have l := push l ab.symm ak (by cells)
    have l := push l xy by'.symm (by cells)
    have l := d.work h (fun z => z = b ∨ z = y) l (by cells)
    exact join l (by cells)
  · subst k
    left
    have l := d.work h (fun z => z ≠ x ∧ z ≠ y) (start G (insert x s)) (by cells)
    have l := push l xa.symm xy (by cells)
    have l := d.work h (· = x) l (by cells)
    have l := push l by' xy.symm (by cells)
    have l := d.work h (· = y) l (by cells)
    exact join l (by cells)
  · subst k
    contradiction
  · right
    have l := d.work h (fun z => z ≠ x ∧ z ≠ y) (start G (insert y s)) (by cells)
    have l := push l by' xy.symm (by cells)
    have l := push l xa ak (by cells)
    have l := d.work h (fun z => z = x ∨ z = y) l (by cells)
    exact join l (by cells)
  · subst k
    right
    have l := d.work h (· ≠ y) (start G (insert y s)) (by cells)
    by_cases bp : b ∈ p
    · have l := push l by' xy.symm (by cells)
      have l := push l ia ab (by cells)
      have l := d.work h (· = y) l (by cells)
      exact join l (by cells)
    · have l := push l ia ab (by cells)
      have l := push l by' xy.symm (by cells)
      have l := d.work h (· = y) l (by cells)
      exact join l (by cells)
  · subst k
    right
    have l := d.work h (fun z => z ≠ x ∧ z ≠ y) (start G (insert y s)) (by cells)
    have l := push l ia xa.symm (by cells)
    have l := push l xy by'.symm (by cells)
    have l := d.work h (fun z => z = x ∨ z = y) l (by cells)
    exact join l (by cells)
  · grind

/-- The jump uses x as the middle vertex and a as one endpoint. -/
lemma through_x {i k : V} (d : Box G K c x a b y) (r : Ready s x a b y) (h : Play K s p)
    (ix : G.Adj i x) (xk : G.Adj x k) (ip : i ∈ p) (xp : x ∈ p) (kp : k ∉ p)
    (ic : i = a ∨ c i = x) (kc : k = a ∨ c k = x)
    (touch : c i ≠ x ∨ c k ≠ x) : Repair G x y s (move i x k p) := by
  have ⟨xs,as',bs,ys⟩ := r
  have ⟨xa,ab,by',xy,xb,ay,cx,ca,cb,cy,_,_⟩ := d
  have ne := xa.ne
  have nf := ab.ne
  have ng := by'.ne
  have nk := xy.ne
  have ni := ix.ne
  have nj := xk.ne
  left
  rcases ic with ei | ui <;> rcases kc with ek | uk
  · grind
  · subst i
    have l := d.work h (fun z => z ≠ x ∧ z ≠ y) (start G (insert x s)) (by cells)
    have l := push l xa.symm xy (by cells)
    have l := d.work h (· = x) l (by cells)
    have l := push l xy.symm xk (by cells)
    have l := d.work h (· = y) l (by cells)
    exact join l (by cells)
  · subst k
    let u := copy (fun i => c i ≠ x ∧ c i ≠ y) p s
    have l : Play G (insert x s) (insert x u) := by
      have l := d.work h (fun z => z ≠ x ∧ z ≠ y) (start G (insert x s)) (by cells)
      exact join l (by unfold u; cells)
    let v := copy (fun i => c i = x) p u
    let L := restrict K (fun i => c i = x)
    have sub : L ≤ G := fun _ _ e => d.le e.1
    have qa : Quiet L a := fun _ e => ne (ca.symm.trans e.2.1).symm
    have qy : Quiet L y := fun _ e => nk (cy.symm.trans e.2.1).symm
    have internal : Play L u v := by
      apply replay (P := fun i => c i = x) _ _ h
      · unfold u
        cells
      · intro j m e
        rw [d.same j m e]
      · intro j m e ce
        exact ⟨e,ce,(d.same j m e).symm.trans ce⟩
    have l := l.trans (exchange_exit sub qa qy ay xa xy ix
      (by unfold u; cells) (by unfold u; cells) (by unfold v u; cells)
      (by unfold v u; cells) (by unfold v u; cells) internal)
    have l := d.work h (· = y) l (by unfold v u; cells)
    exact join l (by unfold v u; cells)
  · grind

/-- Only the edges of x-a-b-y may join different fibres. -/
def Split (H : SimpleGraph V) (c : V → V) (x a b y : V) : Prop :=
  ∀ i j, H.Adj i j → c i = c j ∨
    i = x ∧ j = a ∨ i = a ∧ j = x ∨ i = a ∧ j = b ∨
    i = b ∧ j = a ∨ i = b ∧ j = y ∨ i = y ∧ j = b

def inside (H : SimpleGraph V) (c : V → V) : SimpleGraph V where
  Adj i j := H.Adj i j ∧ c i = c j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma first_crossing (d : Box G (inside H c) c x a b y)
    (r : Ready s x a b y) (split : Split H c x a b y) (le : H ≤ G)
    (h : Play H s t) : Play (inside H c) s t ∨ Repair G x y s t := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail p q _ step ih =>
    rcases ih with h | h
    · obtain ⟨i,j,k,e,f,ip,jp,kp,rfl⟩ := step
      by_cases same : c i = c j ∧ c j = c k
      · exact Or.inl (h.tail ⟨i,j,k,⟨e,same.1⟩,⟨f,same.2⟩,ip,jp,kp,rfl⟩)
      right
      have ei := split _ _ e
      have ek := split _ _ f
      have ⟨xa,ab,by',xy,xb,ay,cx,ca,cb,cy,_,_⟩ := d
      have ne := xa.ne
      have nf := ab.ne
      have ng := by'.ne
      have nk := xy.ne
      have mj : j = a ∨ j = b ∨ j = x ∨ j = y := by grind
      rcases mj with ja | jb | jx | jy
      · subst j
        exact through_a d r h (le e) (le f) ip jp kp (by grind) (by grind) (by grind)
      · subst j
        exact Repair.rev (through_a d.rev r.rev h (le e) (le f) ip jp kp
          (by grind) (by grind) (by grind))
      · subst j
        exact through_x d r h (le e) (le f) ip jp kp (by grind) (by grind) (by grind)
      · subst j
        exact Repair.rev (through_x d.rev r.rev h (le e) (le f) ip jp kp
          (by grind) (by grind) (by grind))
    · have l := lift_play le (ReflTransGen.single step)
      exact Or.inr (Or.imp (fun k => k.trans l) (fun k => k.trans l) h)

/-- No internal jump can remove the last peg of a fibre. -/
lemma survives (h : Play (inside H c) s t) (a : V) (ha : a ∈ s) : ∃ i ∈ t, c i = c a := by
  induction h with
  | refl => exact ⟨a,ha,rfl⟩
  | tail _ f ih =>
    obtain ⟨i,j,k,e,g,_,_,_,rfl⟩ := f
    obtain ⟨v,hv,cv⟩ := ih
    have ce := e.2
    have cg := g.2
    by_cases eq : v = i ∨ v = j
    · exact ⟨k,by simp,by grind⟩
    · exact ⟨v,by simp only [mem_insert,mem_erase]; grind,cv⟩

theorem to_one {z : V} (d : Box G (inside H c) c x a b y) (r : Ready s x a b y)
    (split : Split H c x a b y) (le : H ≤ G) (h : Play H s {z}) :
    Repair G x y s {z} := by
  rcases first_crossing d r split le h with k | k
  · obtain ⟨i,hi,ei⟩ := survives k a r.as'
    obtain ⟨j,hj,ej⟩ := survives k b r.bs
    simp only [mem_singleton] at hi hj
    exact (d.ab.ne (d.ca.symm.trans (ei.symm.trans (by rw [hi,← hj,ej,d.cb])))).elim
  · exact k

section Dual
variable [Fintype V]

lemma dual_jump (h : Jump G s t) : Jump G (tᶜ) (sᶜ) := by
  obtain ⟨i,j,k,ij,jk,hi,hj,hk,rfl⟩ := h
  refine ⟨i,j,k,ij,jk,?_,?_,?_,?_⟩ <;>
    simp only [Finset.ext_iff, mem_insert, mem_erase, mem_compl] <;> grind

lemma dual_play (h : Play G s t) : Play G (tᶜ) (sᶜ) := by
  induction h with
  | refl => exact .refl
  | tail _ f ih => exact ih.head (dual_jump f)

lemma forward {z : V} (h : Play G (insert x sᶜ) {z}) :
    Play G (univ.erase z) (s.erase x) := by
  have e : ({z} : Finset V)ᶜ = univ.erase z := by ext i; simp
  have f : (insert x sᶜ)ᶜ = s.erase x := by ext i; simp
  simpa only [e, f] using dual_play h

end Dual

/-- Delete the four edges of the given square. -/
def cut (G : SimpleGraph V) (x a b y : V) : SimpleGraph V :=
  G.deleteEdges {s(x,a),s(a,b),s(b,y),s(x,y)}

/-- The four vertices are pairwise separated after the cut.
There is no acyclicity hypothesis on any component. -/
structure Separated (G : SimpleGraph V) (x a b y : V) : Prop where
  xa : G.Adj x a
  ab : G.Adj a b
  by' : G.Adj b y
  xy : G.Adj x y
  hxa : ¬ (cut G x a b y).Reachable x a
  hxb : ¬ (cut G x a b y).Reachable x b
  hxy : ¬ (cut G x a b y).Reachable x y
  hab : ¬ (cut G x a b y).Reachable a b
  hay : ¬ (cut G x a b y).Reachable a y
  hby : ¬ (cut G x a b y).Reachable b y

abbrev opened (G : SimpleGraph V) (x y : V) := G.deleteEdges {s(x,y)}

lemma Separated.xb (d : Separated G x a b y) : x ≠ b := by
  rintro rfl
  exact d.hxb (.refl _)

lemma Separated.ay (d : Separated G x a b y) : a ≠ y := by
  rintro rfl
  exact d.hay (.refl _)

lemma Separated.partition (d : Separated G x a b y) :
    ∃ c, Box G (inside (opened G x y) c) c x a b y ∧ Split (opened G x y) c x a b y := by
  let L := cut G x a b y
  let f (v : V) := if L.Reachable x v then x else if L.Reachable a v then a
    else if L.Reachable b v then b else y
  have same : ∀ i j, L.Adj i j → f i = f j := by
    intro i j e
    have h (k : V) : L.Reachable k i ↔ L.Reachable k j :=
      ⟨fun p => p.trans e.reachable,fun p => p.trans e.symm.reachable⟩
    simp only [f, h]
  refine ⟨f,⟨d.xa,d.ab,d.by',d.xy,d.xb,d.ay,?_,?_,?_,?_,
    fun _ _ e => (deleteEdges_le _) e.1,fun _ _ e => e.2⟩,?_⟩
  · simp [f]
  · simp [f,L,d.hxa]
  · simp [f,L,d.hxb,d.hab]
  · simp [f,L,d.hxy,d.hay,d.hby]
  · intro i j e
    by_cases h : L.Adj i j
    · exact Or.inl (same _ _ h)
    · simp only [L, cut, opened, deleteEdges_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sym2.eq_iff] at e h
      grind

section Finish
variable [Fintype V]

omit [Fintype V] in
lemma stop_of_missing (ind : (opened G x y).IsIndepSet (s : Set V))
    (sub : t ⊆ s) (miss : x ∉ t ∨ y ∉ t) : ¬ ∃ q, Jump G t q := by
  apply no_jump
  intro i hi j hj ne e
  apply ind (sub hi) (sub hj) ne
  refine deleteEdges_adj.mpr ⟨e,?_⟩
  simp only [Set.mem_singleton_iff,Sym2.eq_iff]
  simp only [Finset.mem_coe] at hi hj
  grind

/-- On the larger board, preserve the hole and remove at most one terminal peg. -/
theorem same_hole (d : Separated G x a b y) (conn : (opened G x y).Connected)
    {z : V} (h : Play (opened G x y) (univ.erase z) s)
    (stop : ¬ ∃ q, Jump (opened G x y) s q) :
    ∃ t, Play G (univ.erase z) t ∧ (¬ ∃ q, Jump G t q) ∧
      (t = s ∨ t = s.erase x ∨ t = s.erase y) := by
  have ind := finish_independent conn (p := s) ⟨⟨z,h⟩,stop⟩
  have le : opened G x y ≤ G := deleteEdges_le _
  by_cases both : x ∈ s ∧ y ∈ s
  · have ax : (opened G x y).Adj x a :=
      deleteEdges_adj.mpr ⟨d.xa, by simp [d.ay,d.xy.ne]⟩
    have yb : (opened G x y).Adj y b :=
      deleteEdges_adj.mpr ⟨d.by'.symm, by simp [d.xb.symm,d.xy.ne.symm]⟩
    have na : a ∉ s := fun ha => ind both.1 ha ax.ne ax
    have nb : b ∉ s := fun hb => ind both.2 hb yb.ne yb
    have rs : Ready (sᶜ) x a b y := by
      constructor <;> simp [both.1,both.2,na,nb]
    obtain ⟨c,d₁,d₂⟩ := d.partition
    have dual : Play (opened G x y) sᶜ {z} := by
      simpa only [compl_erase,compl_univ,insert_empty_eq] using dual_play h
    rcases to_one d₁ rs d₂ le dual with l | l
    · exact ⟨_,forward l,stop_of_missing ind (erase_subset _ _) (.inl (by simp)),.inr (.inl rfl)⟩
    · exact ⟨_,forward l,stop_of_missing ind (erase_subset _ _) (.inr (by simp)),.inr (.inr rfl)⟩
  · exact ⟨_,lift_play le h,stop_of_missing ind (Subset.refl _) (by tauto),.inl rfl⟩

/-- A separated square never gives a gain of two, regardless of the four attached graphs. -/
theorem gain_le_one (d : Separated G x a b y) (conn : (opened G x y).Connected) :
    F (opened G x y) ≤ F G + 1 := by
  apply F_le
  rintro p ⟨⟨z,h⟩,stop⟩
  obtain ⟨t,h',stop',eq⟩ := same_hole d conn h stop
  have best := le_F (G := G) (p := t) ⟨⟨z,h'⟩,stop'⟩
  have bound (i : V) : p.card ≤ (p.erase i).card + 1 := by
    by_cases hi : i ∈ p
    · exact (card_erase_add_one hi).symm.le
    · rw [erase_eq_of_notMem hi]
      omega
  rcases eq with rfl | rfl | rfl
  · omega
  · exact (bound x).trans (Nat.add_le_add_right best 1)
  · exact (bound y).trans (Nat.add_le_add_right best 1)

end Finish

/-- If the three edges are bridges in the opened board, none of the four
vertices can still be connected to another one after all three are cut. -/
lemma separated_of_bridges (xa : G.Adj x a) (ab : G.Adj a b) (by' : G.Adj b y)
    (xy : G.Adj x y) (xb : x ≠ b) (ay : a ≠ y)
    (l : (opened G x y).IsBridge s(x,a)) (m : (opened G x y).IsBridge s(a,b))
    (r : (opened G x y).IsBridge s(b,y)) : Separated G x a b y := by
  let H := opened G x y
  let L := cut G x a b y
  have le (e : Sym2 V) (he : e = s(x,a) ∨ e = s(a,b) ∨ e = s(b,y)) :
      L ≤ H.deleteEdges {e} := by
    intro i j h
    simp only [L,cut,H,opened,deleteEdges_adj,Set.mem_singleton_iff,Set.mem_insert_iff] at h ⊢
    grind
  have ne := xa.ne
  have nf := ab.ne
  have ng := by'.ne
  have nk := xy.ne
  have ab₁ : (H.deleteEdges {s(x,a)}).Adj a b := by
    simp only [H,opened,deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
    grind
  have by₁ : (H.deleteEdges {s(x,a)}).Adj b y := by
    simp only [H,opened,deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
    grind
  have by₂ : (H.deleteEdges {s(a,b)}).Adj b y := by
    simp only [H,opened,deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
    grind
  have e₁ := le _ (.inl rfl)
  have e₂ := le _ (.inr (.inl rfl))
  have e₃ := le _ (.inr (.inr rfl))
  rw [isBridge_iff] at l m r
  exact ⟨xa,ab,by',xy,
    fun h => l (h.mono e₁),
    fun h => l ((h.mono e₁).trans ab₁.symm.reachable),
    fun h => l (((h.mono e₁).trans by₁.symm.reachable).trans ab₁.symm.reachable),
    fun h => m (h.mono e₂),
    fun h => m ((h.mono e₂).trans by₂.symm.reachable),
    fun h => r (h.mono e₃)⟩

/-- Original unicyclic question: connected, as many edges as vertices,
and a specified four-cycle. No hypotheses on the attached trees are required. -/
theorem unicyclic [Fintype V] (conn : G.Connected) (count : G.edgeSet.ncard = Nat.card V)
    (xa : G.Adj x a) (ab : G.Adj a b) (by' : G.Adj b y) (xy : G.Adj x y)
    (xb : x ≠ b) (ay : a ≠ y) : F (G.deleteEdges {s(x,y)}) ≤ F G + 1 := by
  have ne := xa.ne
  have nf := ab.ne
  have ng := by'.ne
  have nk := xy.ne
  have ex : (opened G x y).Adj x a := by
    simp only [opened,deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
    grind
  have em : (opened G x y).Adj a b := by
    simp only [opened,deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
    grind
  have ey : (opened G x y).Adj b y := by
    simp only [opened,deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
    grind
  have hc : (opened G x y).Connected := by
    apply conn.connected_delete_edge_of_not_isBridge
    exact fun h => isBridge_iff.mp h ((ex.reachable.trans em.reachable).trans ey.reachable)
  have tree : (opened G x y).IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨hc,?_⟩
    have mem : s(x,y) ∈ G.edgeSet := xy
    rw [opened,edgeSet_deleteEdges,Nat.card_coe_set_eq,Set.ncard_sdiff_singleton_add_one mem,count]
  have bridge := isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic
  exact gain_le_one (separated_of_bridges xa ab by' xy xb ay
    (bridge ex) (bridge em) (bridge ey)) hc

end EdgeLoss.Square
