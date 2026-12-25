module

public import Mathlib

@[expose] public section

/-!
# Shortcuts in leaf-covering spanning trees

Each nonroot vertex has a parent one level closer to the fixed root.
Among independent sets of the prescribed size and root status, and
parent maps covering all leaves, minimize the sum of depths.
-/

namespace EdgeLoss.MinDepth

open Finset Relation SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {r : V}

/-- Depth decreases by exactly one at each nonroot parent step, so the
parent map specifies a rooted spanning tree. -/
structure Tree (G : SimpleGraph V) (r : V) where
  par : V → V
  depth : V → ℕ
  fixed : par r = r
  zero : depth r = 0
  edge : ∀ u, u ≠ r → G.Adj u (par u)
  step : ∀ u, u ≠ r → depth u = depth (par u) + 1

namespace Tree

variable (T : Tree G r) {u y z : V}

def Under (u y : V) : Prop := ReflTransGen (fun a b => T.par a = b) u y

theorem depth_le (h : T.Under u y) : T.depth y ≤ T.depth u := by
  induction h with
  | refl => exact le_rfl
  | @tail a b _ e ih =>
    change T.par a = b at e
    subst b
    by_cases aroot : a = r
    · simpa [aroot, T.fixed] using ih
    · exact (Nat.le_of_lt (by rw [T.step a aroot]; exact Nat.lt_succ_self _ :
        T.depth (T.par a) < T.depth a)).trans ih

theorem under_parent (hne : u ≠ y) : T.Under u y ↔ T.Under (T.par u) y := by
  constructor
  · intro h
    obtain e | ⟨p,hp,h⟩ := ReflTransGen.cases_head h
    · exact (hne e).elim
    · change T.par u = p at hp
      subst p
      exact h
  · intro h
    exact ReflTransGen.head (r := fun a b => T.par a = b) (b := T.par u) rfl h

/-- The parent encoding reaches the designated root from every vertex. -/
theorem under_root (u : V) : T.Under u r := by
  by_cases e : u = r
  · subst u
    exact ReflTransGen.refl
  · exact (T.under_parent e).mpr (under_root (T.par u))
termination_by T.depth u
decreasing_by rw [T.step u e]; omega

noncomputable def newDepth (y z u : V) : ℕ :=
  if T.Under u y then T.depth z + 1 + (T.depth u - T.depth y) else T.depth u

@[simp] theorem newDepth_self (y z : V) : T.newDepth y z y = T.depth z + 1 := by
  simp [newDepth, show T.Under y y from ReflTransGen.refl]

theorem newDepth_of_lt (h : T.depth u < T.depth y) :
    T.newDepth y z u = T.depth u := by
  exact ite_eq_right (fun e => (T.depth_le e).not_gt h)

/-- Changing one parent translates the whole descendant subtree up. -/
noncomputable def move (edge : G.Adj y z) (d : T.depth z + 1 < T.depth y) : Tree G r where
  par := fun u => if u = y then z else T.par u
  depth := T.newDepth y z
  fixed := by
    have h : r ≠ y := by
      intro e
      rw [← e,T.zero] at d
      omega
    simp [h,T.fixed]
  zero := (T.newDepth_of_lt (by rw [T.zero]; omega)).trans T.zero
  edge := by
    intro u h
    split
    · subst u
      exact edge
    · exact T.edge u h
  step := by
    intro u h
    by_cases e : u = y
    · subst u
      rw [ite_eq_left rfl,T.newDepth_self,T.newDepth_of_lt (by omega : T.depth z < T.depth y)]
    rw [ite_eq_right e]
    have step := T.step u h
    by_cases k : T.Under (T.par u) y
    · have le := T.depth_le k
      rw [newDepth,ite_eq_left ((T.under_parent e).mpr k),newDepth,ite_eq_left k]
      omega
    · rw [newDepth,ite_eq_right (mt (T.under_parent e).mp k),newDepth,ite_eq_right k]
      exact step

variable [Fintype V]

def weight : ℕ := ∑ u, T.depth u

theorem lighter (edge : G.Adj y z) (d : T.depth z + 1 < T.depth y) :
    (T.move edge d).weight < T.weight := by
  apply sum_lt_sum
  · intro u _
    change T.newDepth y z u ≤ T.depth u
    rw [newDepth]
    split
    · rename_i e
      have := T.depth_le e
      omega
    · exact le_rfl
  · exact ⟨y,mem_univ y, (T.newDepth_self y z).trans_lt d⟩

end Tree

/-- Every unselected vertex has a child. -/
def Covers (T : Tree G r) (I : Finset V) : Prop :=
  ∀ v, v ∉ I → ∃ u, u ≠ r ∧ T.par u = v

variable [Fintype V] {T : Tree G r} {I : Finset V} {x y z : V}

/-- Fixing the root status allows an application where the root must be
avoided whenever some maximum independent set avoids it. -/
structure Optimal (T : Tree G r) (I : Finset V) : Prop where
  indep : G.IsIndepSet (I : Set V)
  covers : Covers T I
  best : ∀ (T' : Tree G r) (J : Finset V), J.card = I.card → (r ∈ J ↔ r ∈ I) →
    G.IsIndepSet (J : Set V) → Covers T' J → T.weight ≤ T'.weight

/-- Minimize over both the parent map and the selected set. -/
theorem exists_optimal (indep : G.IsIndepSet (I : Set V)) (covers : Covers T I) :
    ∃ (T' : Tree G r) (J : Finset V), J.card = I.card ∧ (r ∈ J ↔ r ∈ I) ∧ Optimal T' J := by
  let P := fun n => ∃ (A : Tree G r) (K : Finset V), K.card = I.card ∧ (r ∈ K ↔ r ∈ I) ∧
    G.IsIndepSet (K : Set V) ∧ Covers A K ∧ A.weight = n
  have ex : ∃ n, P n := ⟨T.weight,T,I,rfl,Iff.rfl,indep,covers,rfl⟩
  obtain ⟨A,K,c,rk,i,h,w⟩ := Nat.find_spec ex
  refine ⟨A,K,c,rk,i,h,?_⟩
  intro D L cl rl il hl
  rw [w]
  exact Nat.find_min' ex ⟨D,L,cl.trans c,rl.trans rk,il,hl,rfl⟩

theorem Optimal.no_shortcut (h : Optimal T I) {J : Finset V}
    (edge : G.Adj y z) (card : J.card = I.card) (root : r ∈ J ↔ r ∈ I)
    (indep : G.IsIndepSet (J : Set V))
    (survive : ∀ v, v ∉ J → ∃ u, u ≠ r ∧ u ≠ y ∧ T.par u = v) :
    T.depth y ≤ T.depth z + 1 := by
  by_contra! d
  refine (T.lighter edge d).not_ge (h.best _ J card root indep ?_)
  intro v hv
  obtain ⟨u,hu,ne,e⟩ := survive v hv
  exact ⟨u,hu,by change (if u = y then z else T.par u) = v; rw [ite_eq_right ne,e]⟩

/-- A selected or branching parent keeps all unselected leaves covered. -/
theorem Optimal.direct (h : Optimal T I) (edge : G.Adj y z)
    (free : T.par y ∈ I ∨ ∃ u, u ≠ r ∧ u ≠ y ∧ T.par u = T.par y) :
    T.depth y ≤ T.depth z + 1 := by
  apply h.no_shortcut (J := I) edge rfl Iff.rfl h.indep
  intro v hv
  obtain ⟨u,hu,e⟩ := h.covers v hv
  by_cases k : u = y
  · subst u
    subst v
    exact free.resolve_left hv
  · exact ⟨u,hu,k,e⟩

/-- A shortcut for a child of x forces a second selected neighbour of x.
It is at least as deep as the selected parent of x. -/
theorem Optimal.blocker (h : Optimal T I) (hy : T.par y = x) (hx : x ∉ I)
    (hq : T.par x ∈ I) (hr : T.par x ≠ r)
    (edge : G.Adj y z) (d : T.depth z + 1 < T.depth y) :
    ∃ w ∈ I, w ≠ T.par x ∧ G.Adj x w ∧ T.depth x ≤ T.depth w + 1 := by
  have xr : x ≠ r := by
    intro e
    exact hr (e ▸ T.fixed)
  have xy : x ≠ y := by
    intro e
    subst y
    exact hx (hy ▸ hq)
  by_contra! no
  have sep : ∀ w ∈ I.erase (T.par x), ¬ G.Adj x w := by
    intro w hw e
    obtain ⟨ne,hi⟩ := mem_erase.mp hw
    exact (no w hi ne e).not_ge (h.direct e (.inl hq))
  let J := insert x (I.erase (T.par x))
  have card : J.card = I.card := by
    unfold J
    rw [card_insert_of_notMem (by simp [hx]),card_erase_add_one hq]
  have root : r ∈ J ↔ r ∈ I := by simp [J,xr.symm,hr.symm]
  have indep : G.IsIndepSet (J : Set V) := by
    intro a ha b hb ne ab
    rcases mem_insert.mp (show a ∈ J from ha) with rfl | ha'
    · rcases mem_insert.mp (show b ∈ J from hb) with rfl | hb'
      · exact ne rfl
      · exact sep _ hb' ab
    · rcases mem_insert.mp (show b ∈ J from hb) with rfl | hb'
      · exact sep _ ha' ab.symm
      · exact h.indep (mem_of_mem_erase ha') (mem_of_mem_erase hb') ne ab
  apply d.not_ge
  apply h.no_shortcut edge card root indep
  intro v hv
  by_cases e : v = T.par x
  · exact ⟨x,xr,xy,e.symm⟩
  have nv : v ∉ I := fun k => hv (mem_insert_of_mem (mem_erase.mpr ⟨e,k⟩))
  obtain ⟨u,hu,p⟩ := h.covers v nv
  refine ⟨u,hu,?_,p⟩
  rintro rfl
  exact hv (mem_insert.mpr (.inl (p.symm.trans hy)))

/-- If the exterior is shallow, a shortcut would force the extra edge
to lie entirely inside the deep part B. -/
theorem Optimal.internal_blocker (h : Optimal T I) {B : Set V} {b : ℕ}
    (outside : ∀ v ∉ B, T.depth v ≤ b) (deep : b + 3 ≤ T.depth y)
    (hy : T.par y = x) (hx : x ∉ I) (hq : T.par x ∈ I)
    (edge : G.Adj y z) (hz : z ∉ B) :
    ∃ w ∈ I, w ∈ B ∧ w ≠ T.par x ∧ G.Adj x w ∧ T.depth (T.par x) ≤ T.depth w := by
  have yr : y ≠ r := by
    intro e
    rw [e,T.zero] at deep
    omega
  have ystep := T.step y yr
  rw [hy] at ystep
  have xr : x ≠ r := by
    intro e
    rw [e,T.zero] at ystep
    omega
  have xstep := T.step x xr
  have qr : T.par x ≠ r := by
    intro e
    rw [e,T.zero] at xstep
    omega
  have dz := outside z hz
  obtain ⟨w,hw,ne,adj,dw⟩ := h.blocker hy hx hq qr edge (by omega)
  refine ⟨w,hw,?_,ne,adj,by omega⟩
  by_contra k
  have := outside w k
  omega

/-- Sufficient checks on the original tree for all new targets in a set Y.
The obstruction is tested against the original selected set I. No
simultaneous exchange of several parents is needed. -/
theorem Optimal.shield (h : Optimal T I) {B Y : Set V} {b : ℕ}
    (outside : ∀ v ∉ B, T.depth v ≤ b)
    (eligible : ∀ y ∈ Y, b + 2 ≤ T.depth y ∧
      (T.par y ∈ I ∨ (∃ u, u ≠ r ∧ u ≠ y ∧ T.par u = T.par y) ∨
       (b + 3 ≤ T.depth y ∧ T.par (T.par y) ∈ I ∧
         ∀ w ∈ I, w ∈ B → w ≠ T.par (T.par y) → ¬ G.Adj (T.par y) w))) :
    ∀ y ∈ Y, ∀ z ∉ B, ¬ G.Adj y z := by
  intro y hy z hz edge
  obtain ⟨deep,v⟩ := eligible y hy
  have dz := outside z hz
  by_cases free : T.par y ∈ I ∨ ∃ u, u ≠ r ∧ u ≠ y ∧ T.par u = T.par y
  · have := h.direct edge free
    omega
  have hx : T.par y ∉ I := fun k => free (.inl k)
  obtain ⟨d,q,sep⟩ := (v.resolve_left hx).resolve_left (fun k => free (.inr k))
  obtain ⟨w,hw,hb,ne,e,_⟩ := h.internal_blocker outside d rfl hx q edge hz
  exact sep w hw hb ne e

end EdgeLoss.MinDepth
