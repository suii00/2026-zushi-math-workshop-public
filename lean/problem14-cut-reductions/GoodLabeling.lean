/-
GoodLabeling.lean
Core definitions and foundational lemmas for simple graphs, good edge-labelings,
increasing simple paths, finite Int band-bounding, and the cycle local-minimum
characterization (without Mathlib, Lean 4.36.0).
-/

namespace Problem14

/-- A finite simple graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ {u v : Fin n}, adj u v → adj v u
  loopless : ∀ u : Fin n, ¬ adj u u

namespace SimpleGraph

/-- Induced subgraph on a vertex predicate `S : Fin n → Prop`. -/
def induced {n : Nat} (G : SimpleGraph n) (S : Fin n → Prop) : SimpleGraph n where
  adj u v := S u ∧ S v ∧ G.adj u v
  symm := fun ⟨hu, hv, h⟩ => ⟨hv, hu, G.symm h⟩
  loopless := fun u ⟨_, _, h⟩ => G.loopless u h

/-- Edge-restricted subgraph keeping edges satisfying symmetric predicate `E`. -/
def restrictEdges {n : Nat} (G : SimpleGraph n) (E : Fin n → Fin n → Prop)
    (hE : ∀ {u v}, E u v → E v u) : SimpleGraph n where
  adj u v := G.adj u v ∧ E u v
  symm := fun ⟨hg, he⟩ => ⟨G.symm hg, hE he⟩
  loopless := fun u ⟨hg, _⟩ => G.loopless u hg

end SimpleGraph

/-- Triangle-free and C4-free (girth ≥ 5). -/
structure GirthGe5 {n : Nat} (G : SimpleGraph n) : Prop where
  no_c3 : ∀ a b c : Fin n, G.adj a b → G.adj b c → ¬ G.adj c a
  no_c4 : ∀ a b c d : Fin n, a ≠ c → b ≠ d →
    G.adj a b → G.adj b c → G.adj c d → ¬ G.adj d a

/-- An injective-on-edges symmetric integer edge labeling of `G`. -/
structure EdgeLabeling {n : Nat} (G : SimpleGraph n) where
  val : Fin n → Fin n → Int
  symm : ∀ u v : Fin n, val u v = val v u
  adj_inj : ∀ {u v x y : Fin n}, G.adj u v → G.adj x y →
    val u v = val x y → (u = x ∧ v = y) ∨ (u = y ∧ v = x)

/-- Consecutive vertices in a list are adjacent in `G`. -/
def IsAdjChain {n : Nat} (G : SimpleGraph n) : List (Fin n) → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => G.adj u v ∧ IsAdjChain G (v :: rest)

/-- Consecutive edges in a list have strictly increasing `φ` labels. -/
def IsIncChain {n : Nat} {G : SimpleGraph n} (φ : EdgeLabeling G) : List (Fin n) → Prop
  | [] => False
  | [_] => True
  | [_, _] => True
  | u :: v :: w :: rest => φ.val u v < φ.val v w ∧ IsIncChain φ (v :: w :: rest)

/-- A simple path from `u` to `v` in `G` (without label constraints). -/
structure SimplePath {n : Nat} (G : SimpleGraph n) (u v : Fin n) where
  verts : List (Fin n)
  head_eq : verts.head? = some u
  last_eq : verts.getLast? = some v
  nodup : verts.Nodup
  adjChain : IsAdjChain G verts

/-- A strictly `φ`-increasing simple path from `u` to `v` in `G`. -/
structure IncPath {n : Nat} (G : SimpleGraph n) (φ : EdgeLabeling G) (u v : Fin n) where
  verts : List (Fin n)
  head_eq : verts.head? = some u
  last_eq : verts.getLast? = some v
  nodup : verts.Nodup
  adjChain : IsAdjChain G verts
  incChain : IsIncChain φ verts

@[ext]
theorem IncPath.ext {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G} {u v : Fin n}
    {P₁ P₂ : IncPath G φ u v} (h : P₁.verts = P₂.verts) : P₁ = P₂ := by
  cases P₁; cases P₂; simp only [IncPath.mk.injEq]; exact h

/-- A labeling `φ` of `G` is good iff there is at most one increasing simple path between any two vertices. -/
def IsGood {n : Nat} (G : SimpleGraph n) (φ : EdgeLabeling G) : Prop :=
  ∀ u v : Fin n, ∀ P₁ P₂ : IncPath G φ u v, P₁ = P₂

/-- `G` admits a good edge-labeling. -/
def HasGoodLabeling {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ φ : EdgeLabeling G, IsGood G φ

/-- Reachability via a strictly `φ`-increasing simple path (includes 0-edge path when `u = v`). -/
def Reachable {n : Nat} (G : SimpleGraph n) (φ : EdgeLabeling G) (u v : Fin n) : Prop :=
  Nonempty (IncPath G φ u v)

/-! ## Basic List & Path Helpers -/

theorem head?_eq_some_of_cons {α : Type} {x : α} {xs : List α} {u : α}
    (h : (x :: xs).head? = some u) : x = u := by
  simp at h; exact h

theorem getLast?_cons_cons {α : Type} (x y : α) (xs : List α) :
    (x :: y :: xs).getLast? = (y :: xs).getLast? := by
  simp [List.getLast?_cons_cons]

theorem mem_of_head? {α : Type} {L : List α} {u : α} (h : L.head? = some u) : u ∈ L := by
  cases L with
  | nil => simp at h
  | cons a t => simp at h; subst h; simp

theorem mem_of_getLast? {α : Type} {L : List α} {v : α} (h : L.getLast? = some v) : v ∈ L := by
  induction L with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp at h; subst h; simp
    | cons b t' =>
      rw [getLast?_cons_cons] at h
      exact List.mem_cons_of_mem a (ih h)

theorem head_eq_last_of_nodup_len1 {α : Type} {L : List α} {u : α}
    (hn : L.Nodup) (hh : L.head? = some u) (hl : L.getLast? = some u) : L = [u] := by
  cases L with
  | nil => simp at hh
  | cons a t =>
    simp at hh; subst hh
    cases t with
    | nil => rfl
    | cons b t' =>
      rw [getLast?_cons_cons] at hl
      have hm : a ∈ b :: t' := mem_of_getLast? hl
      exact absurd hm (List.nodup_cons.mp hn).1

theorem nodup_getElem_inj {α : Type} {L : List α} (hn : L.Nodup)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length)
    (heq : L[i]'hi = L[j]'hj) : i = j := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    have hnd := List.nodup_cons.mp hn
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact hnd.1 (heq ▸ List.getElem_mem (by simp at hj; omega))
    | succ i' =>
      cases j with
      | zero =>
        exfalso
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact hnd.1 (heq.symm ▸ List.getElem_mem (by simp at hi; omega))
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        have := ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq
        omega

theorem getElem_congr_idx {α : Type} {L : List α} {i j : Nat}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

theorem isAdjChain_tail {n : Nat} {G : SimpleGraph n} {x : Fin n} {xs : List (Fin n)}
    (hxs : xs ≠ []) (ha : IsAdjChain G (x :: xs)) : IsAdjChain G xs := by
  cases xs with
  | nil => contradiction
  | cons y rest => exact ha.2

theorem isIncChain_tail {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    {x : Fin n} {xs : List (Fin n)} (hxs : xs ≠ []) (hi : IsIncChain φ (x :: xs)) :
    IsIncChain φ xs := by
  cases xs with
  | nil => contradiction
  | cons y rest =>
    cases rest with
    | nil => trivial
    | cons z rest' => exact hi.2

theorem getLast?_append_of_ne_nil {α : Type} {L₁ L₂ : List α} (h : L₂ ≠ []) :
    (L₁ ++ L₂).getLast? = L₂.getLast? := by
  induction L₁ with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => contradiction
      | cons b r => rfl
    | cons x xs =>
      simp only [List.cons_append]
      rw [getLast?_cons_cons, ← List.cons_append]
      exact ih

theorem isAdjChain_append_drop {n : Nat} {G : SimpleGraph n} {L₁ L₂ : List (Fin n)}
    (h1 : IsAdjChain G L₁) (h2 : IsAdjChain G L₂)
    (hlink : ∀ x y, L₁.getLast? = some x → L₂.head? = some y → G.adj x y) :
    IsAdjChain G (L₁ ++ L₂) := by
  induction L₁ with
  | nil => simp [IsAdjChain] at h1
  | cons a t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => simp [IsAdjChain] at h2
      | cons b t₂ => exact ⟨hlink a b rfl rfl, h2⟩
    | cons b t' =>
      have ih' := ih h1.2 (fun x y hx hy => by
        apply hlink x y _ hy
        simpa [getLast?_cons_cons] using hx)
      exact ⟨h1.1, ih'⟩

theorem isAdjChain_split_right {n : Nat} {G : SimpleGraph n} {L₁ L₂ : List (Fin n)}
    (h : IsAdjChain G (L₁ ++ L₂)) (h2 : L₂ ≠ []) : IsAdjChain G L₂ := by
  induction L₁ with
  | nil => simpa using h
  | cons a t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => contradiction
      | cons b r => exact h.2
    | cons b t' => exact ih h.2

theorem isAdjChain_split_left {n : Nat} {G : SimpleGraph n} {L₁ L₂ : List (Fin n)}
    (h : IsAdjChain G (L₁ ++ L₂)) (h1 : L₁ ≠ []) : IsAdjChain G L₁ := by
  induction L₁ with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t' =>
      exact ⟨h.1, ih h.2 (by simp)⟩

theorem isIncChain_split_left {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    {L₁ L₂ : List (Fin n)} (h : IsIncChain φ (L₁ ++ L₂)) (h1 : L₁ ≠ []) : IsIncChain φ L₁ := by
  induction L₁ with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t' =>
      cases t' with
      | nil => trivial
      | cons c t'' =>
        exact ⟨h.1, ih h.2 (by simp)⟩

theorem isIncChain_split_right {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    {L₁ L₂ : List (Fin n)} (h : IsIncChain φ (L₁ ++ L₂)) (h2 : L₂ ≠ []) : IsIncChain φ L₂ := by
  induction L₁ with
  | nil => simpa using h
  | cons a t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => contradiction
      | cons b r =>
        cases r with
        | nil => trivial
        | cons c r' => exact h.2
    | cons b t' =>
      cases t' with
      | nil =>
        cases L₂ with
        | nil => contradiction
        | cons c r => exact ih h.2
      | cons c t'' => exact ih h.2

theorem isAdjChain_get {n : Nat} {G : SimpleGraph n} {L : List (Fin n)}
    (ha : IsAdjChain G L) (i : Nat) (hi : i + 1 < L.length) :
    G.adj (L[i]'(Nat.lt_trans (Nat.lt_succ_self i) hi)) (L[i + 1]'hi) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b t' =>
      cases i with
      | zero => exact ha.1
      | succ i' =>
        have hi' : i' + 1 < (b :: t').length := by
          simp only [List.length_cons] at hi ⊢; omega
        exact ih ha.2 i' hi'

theorem isIncChain_get {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G} {L : List (Fin n)}
    (hi_chain : IsIncChain φ L) (i : Nat) (hi : i + 2 < L.length) :
    φ.val (L[i]'(by omega)) (L[i + 1]'(by omega)) <
      φ.val (L[i + 1]'(by omega)) (L[i + 2]'hi) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b t' =>
      cases t' with
      | nil => simp at hi; omega
      | cons c t'' =>
        cases i with
        | zero => exact hi_chain.1
        | succ i' =>
          have hi' : i' + 2 < (b :: c :: t'').length := by
            simp only [List.length_cons] at hi ⊢; omega
          exact ih hi_chain.2 i' hi'

theorem isAdjChain_of_get {n : Nat} {G : SimpleGraph n}
    {s : List (Fin n)} (hs : s ≠ [])
    (hget : ∀ j (hj : j + 1 < s.length), G.adj (s[j]'(by omega)) (s[j + 1]'hj)) :
    IsAdjChain G s := by
  induction s with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t' =>
      refine ⟨hget 0 (by simp), ih (by simp) (fun j hj => ?_)⟩
      have h' := hget (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
      exact h'

theorem isIncChain_of_get {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    {s : List (Fin n)} (hs : s ≠ [])
    (hget : ∀ j (hj : j + 2 < s.length),
      φ.val (s[j]'(by omega)) (s[j + 1]'(by omega)) < φ.val (s[j + 1]'(by omega)) (s[j + 2]'hj)) :
    IsIncChain φ s := by
  induction s with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t' =>
      cases t' with
      | nil => trivial
      | cons c t'' =>
        refine ⟨hget 0 (by simp), ih (by simp) (fun j hj => ?_)⟩
        have h' := hget (j + 1) (by simp only [List.length_cons] at hj ⊢; omega)
        exact h'

/-! ## `IncPath` Constructors & Manipulations -/

def IncPath.refl {n : Nat} {G : SimpleGraph n} (φ : EdgeLabeling G) (u : Fin n) :
    IncPath G φ u u where
  verts := [u]
  head_eq := rfl
  last_eq := rfl
  nodup := by simp
  adjChain := trivial
  incChain := trivial

def IncPath.single {n : Nat} {G : SimpleGraph n} (φ : EdgeLabeling G) {u v : Fin n}
    (h : G.adj u v) : IncPath G φ u v where
  verts := [u, v]
  head_eq := rfl
  last_eq := rfl
  nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, by simp⟩
    simp only [List.mem_singleton]
    intro heq; subst heq; exact G.loopless u h
  adjChain := ⟨h, trivial⟩
  incChain := trivial

theorem Reachable.refl {n : Nat} {G : SimpleGraph n} (φ : EdgeLabeling G) (u : Fin n) :
    Reachable G φ u u := ⟨IncPath.refl φ u⟩

theorem Reachable.single {n : Nat} {G : SimpleGraph n} (φ : EdgeLabeling G) {u v : Fin n}
    (h : G.adj u v) : Reachable G φ u v := ⟨IncPath.single φ h⟩

/-- Tail of a non-trivial `IncPath` starting at `u :: x :: rest`. -/
def IncPath.tailPath {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G} {u x v : Fin n}
    (P : IncPath G φ u v) {rest : List (Fin n)} (h : P.verts = u :: x :: rest) :
    IncPath G φ x v where
  verts := x :: rest
  head_eq := rfl
  last_eq := by
    have hl := P.last_eq
    rw [h, getLast?_cons_cons] at hl
    exact hl
  nodup := (List.nodup_cons.mp (by rw [← h]; exact P.nodup)).2
  adjChain := by
    have ha := P.adjChain
    rw [h] at ha
    exact ha.2
  incChain := by
    have hi := P.incChain
    rw [h] at hi
    exact isIncChain_tail (by simp) hi

/-- Drop the last vertex from a non-trivial `IncPath` when `P.verts = L ++ [v]`. -/
def IncPath.initPath {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G} {u w v : Fin n}
    (P : IncPath G φ u v) {L : List (Fin n)} (hL : P.verts = L ++ [v])
    (hhead : L.head? = some u) (hlast : L.getLast? = some w) :
    IncPath G φ u w where
  verts := L
  head_eq := hhead
  last_eq := hlast
  nodup := by
    have hn := P.nodup
    rw [hL] at hn
    exact List.Nodup.sublist (List.sublist_append_left L [v]) hn
  adjChain := by
    have ha := P.adjChain
    rw [hL] at ha
    have hne : L ≠ [] := by intro h0; rw [h0] at hhead; simp at hhead
    exact isAdjChain_split_left ha hne
  incChain := by
    have hi := P.incChain
    rw [hL] at hi
    have hne : L ≠ [] := by intro h0; rw [h0] at hhead; simp at hhead
    exact isIncChain_split_left hi hne

/-- Decomposition of any non-empty `List` into `init ++ [last]`. -/
theorem exists_init_last {α : Type} {L : List α} {v : α} (hl : L.getLast? = some v) :
    ∃ L', L = L' ++ [v] := by
  induction L with
  | nil => simp at hl
  | cons a t ih =>
    cases t with
    | nil =>
      simp at hl; subst hl
      exact ⟨[], rfl⟩
    | cons b t' =>
      rw [getLast?_cons_cons] at hl
      obtain ⟨L', hL'⟩ := ih hl
      exact ⟨a :: L', by rw [hL']; rfl⟩

/-- Map an `IncPath` from subgraph `H` to supergraph `G` when `φ_G` agrees with `φ_H` on `H`. -/
def IncPath.mapSubgraph {n : Nat} {H G : SimpleGraph n} {φH : EdgeLabeling H} {φG : EdgeLabeling G}
    (hsub : ∀ {x y}, H.adj x y → G.adj x y)
    (heq : ∀ {x y}, H.adj x y → φG.val x y = φH.val x y)
    {u v : Fin n} (P : IncPath H φH u v) : IncPath G φG u v where
  verts := P.verts
  head_eq := P.head_eq
  last_eq := P.last_eq
  nodup := P.nodup
  adjChain := by
    have hne : P.verts ≠ [] := by intro h0; have := P.head_eq; rw [h0] at this; simp at this
    exact isAdjChain_of_get hne (fun j hj => hsub (isAdjChain_get P.adjChain j hj))
  incChain := by
    have hne : P.verts ≠ [] := by intro h0; have := P.head_eq; rw [h0] at this; simp at this
    apply isIncChain_of_get hne
    intro j hj
    have hadj1 := isAdjChain_get P.adjChain j (by omega)
    have hadj2 := isAdjChain_get P.adjChain (j + 1) hj
    rw [heq hadj1, heq hadj2]
    exact isIncChain_get P.incChain j hj

/-- Transport an `IncPath` along a strictly order-preserving relabeling on edges of `G`. -/
def IncPath.mapOrder {n : Nat} {G : SimpleGraph n} {φ₁ φ₂ : EdgeLabeling G}
    (hord : ∀ {a b c : Fin n}, G.adj a b → G.adj b c → φ₁.val a b < φ₁.val b c → φ₂.val a b < φ₂.val b c)
    {u v : Fin n} (P : IncPath G φ₁ u v) : IncPath G φ₂ u v where
  verts := P.verts
  head_eq := P.head_eq
  last_eq := P.last_eq
  nodup := P.nodup
  adjChain := P.adjChain
  incChain := by
    have hne : P.verts ≠ [] := by intro h0; have := P.head_eq; rw [h0] at this; simp at this
    apply isIncChain_of_get hne
    intro j hj
    exact hord (isAdjChain_get P.adjChain j (by omega)) (isAdjChain_get P.adjChain (j + 1) hj)
      (isIncChain_get P.incChain j hj)

/-- Restrict an `EdgeLabeling G` to a subgraph `H` of `G`. -/
def EdgeLabeling.restrict {n : Nat} {H G : SimpleGraph n} (hsub : ∀ {u v}, H.adj u v → G.adj u v)
    (φ : EdgeLabeling G) : EdgeLabeling H where
  val := φ.val
  symm := φ.symm
  adj_inj h1 h2 heq := φ.adj_inj (hsub h1) (hsub h2) heq

/-- Any subgraph of a good graph admits a good edge-labeling. -/
theorem HasGoodLabeling.of_subgraph {n : Nat} {H G : SimpleGraph n}
    (hsub : ∀ {u v}, H.adj u v → G.adj u v) (hg : HasGoodLabeling G) : HasGoodLabeling H := by
  obtain ⟨φ, hφ⟩ := hg
  refine ⟨φ.restrict hsub, ?_⟩
  intro u v P₁ P₂
  let Q₁ := IncPath.mapSubgraph hsub (fun _ => rfl) P₁
  let Q₂ := IncPath.mapSubgraph hsub (fun _ => rfl) P₂
  have hv : Q₁.verts = Q₂.verts := congrArg IncPath.verts (hφ u v Q₁ Q₂)
  change P₁.verts = P₂.verts at hv
  exact IncPath.ext hv

/-! ## Finite `Int` Bounding & Unique Edge Codes -/

/-- Unique symmetric integer code for unordered pairs `{u, v}` on `Fin n`. -/
def edgeCode (n : Nat) (u v : Fin n) : Int :=
  ↑(min u.val v.val * n + max u.val v.val)

theorem edgeCode_symm (n : Nat) (u v : Fin n) : edgeCode n u v = edgeCode n v u := by
  unfold edgeCode
  rw [Nat.min_comm u.val v.val, Nat.max_comm u.val v.val]

theorem edgeCode_nonneg (n : Nat) (u v : Fin n) : 0 ≤ edgeCode n u v := by
  unfold edgeCode; exact Int.natCast_nonneg _

theorem edgeCode_inj (n : Nat) {u v x y : Fin n}
    (h : edgeCode n u v = edgeCode n x y) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  unfold edgeCode at h
  have hnat : min u.val v.val * n + max u.val v.val =
      min x.val y.val * n + max x.val y.val := Int.ofNat.inj h
  have hu := u.isLt; have hv := v.isLt; have hx := x.isLt; have hy := y.isLt
  have hmax1 : max u.val v.val < n := Nat.max_lt.mpr ⟨hu, hv⟩
  have hmax2 : max x.val y.val < n := Nat.max_lt.mpr ⟨hx, hy⟩
  have hmin : min u.val v.val = min x.val y.val := by
    rcases Nat.lt_trichotomy (min u.val v.val) (min x.val y.val) with hlt | heq | hgt
    · have h1 : min u.val v.val * n + max u.val v.val < (min u.val v.val + 1) * n := by
        rw [Nat.succ_mul]; omega
      have h2 : (min u.val v.val + 1) * n ≤ min x.val y.val * n := Nat.mul_le_mul_right n hlt
      omega
    · exact heq
    · have h1 : min x.val y.val * n + max x.val y.val < (min x.val y.val + 1) * n := by
        rw [Nat.succ_mul]; omega
      have h2 : (min x.val y.val + 1) * n ≤ min u.val v.val * n := Nat.mul_le_mul_right n hgt
      omega
  have hmax : max u.val v.val = max x.val y.val := by rw [hmin] at hnat; omega
  by_cases huv : u.val ≤ v.val
  · have hmuv : min u.val v.val = u.val := Nat.min_eq_left huv
    have hMuv : max u.val v.val = v.val := Nat.max_eq_right huv
    by_cases hxy : x.val ≤ y.val
    · have hmxy : min x.val y.val = x.val := Nat.min_eq_left hxy
      have hMxy : max x.val y.val = y.val := Nat.max_eq_right hxy
      left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · have hlt_xy : y.val ≤ x.val := Nat.le_of_not_le hxy
      have hmxy : min x.val y.val = y.val := Nat.min_eq_right hlt_xy
      have hMxy : max x.val y.val = x.val := Nat.max_eq_left hlt_xy
      right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · have hvu : v.val ≤ u.val := Nat.le_of_not_le huv
    have hmuv : min u.val v.val = v.val := Nat.min_eq_right hvu
    have hMuv : max u.val v.val = u.val := Nat.max_eq_left hvu
    by_cases hxy : x.val ≤ y.val
    · have hmxy : min x.val y.val = x.val := Nat.min_eq_left hxy
      have hMxy : max x.val y.val = y.val := Nat.max_eq_right hxy
      right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · have hlt_xy : y.val ≤ x.val := Nat.le_of_not_le hxy
      have hmxy : min x.val y.val = y.val := Nat.min_eq_right hlt_xy
      have hMxy : max x.val y.val = x.val := Nat.max_eq_left hlt_xy
      left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

def finMaxAux {n : Nat} (f : Fin n → Int) : (k : Nat) → k ≤ n → Int
  | 0, _ => 0
  | k + 1, hk =>
    let prev := finMaxAux f k (Nat.le_of_succ_le hk)
    let cur := f ⟨k, hk⟩
    if prev ≤ cur then cur else prev

theorem finMaxAux_nonneg {n : Nat} (f : Fin n → Int) (k : Nat) (hk : k ≤ n) :
    0 ≤ finMaxAux f k hk := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hk)
    simp only [finMaxAux]
    split <;> omega

theorem finMaxAux_le {n : Nat} (f : Fin n → Int) (k : Nat) (hk : k ≤ n) (i : Fin n)
    (hi : i.val < k) : f i ≤ finMaxAux f k hk := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [finMaxAux]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · have ih' := ih (Nat.le_of_succ_le hk) hlt
      split <;> omega
    · have hfin : (⟨k, hk⟩ : Fin n) = i := Fin.ext heq.symm
      rw [hfin]
      split <;> omega

def finMax {n : Nat} (f : Fin n → Int) : Int :=
  finMaxAux f n (Nat.le_refl n)

theorem finMax_nonneg {n : Nat} (f : Fin n → Int) : 0 ≤ finMax f :=
  finMaxAux_nonneg f n (Nat.le_refl n)

theorem le_finMax {n : Nat} (f : Fin n → Int) (i : Fin n) : f i ≤ finMax f :=
  finMaxAux_le f n (Nat.le_refl n) i i.isLt

/-- Non-negative upper bound `M` on `|φ.val u v|` over all `u, v : Fin n`. -/
def boundAbs {n : Nat} {G : SimpleGraph n} (φ : EdgeLabeling G) : Int :=
  finMax (fun u => finMax (fun v => max (φ.val u v) (-φ.val u v)))

theorem boundAbs_nonneg {n : Nat} {G : SimpleGraph n} (φ : EdgeLabeling G) :
    0 ≤ boundAbs φ :=
  finMax_nonneg _

theorem boundAbs_spec {n : Nat} {G : SimpleGraph n} (φ : EdgeLabeling G) (u v : Fin n) :
    -(boundAbs φ) ≤ φ.val u v ∧ φ.val u v ≤ boundAbs φ := by
  have h1 := le_finMax (fun u => finMax (fun v => max (φ.val u v) (-φ.val u v))) u
  have h2 := le_finMax (fun v => max (φ.val u v) (-φ.val u v)) v
  have h3 : max (φ.val u v) (-φ.val u v) ≤ boundAbs φ := Int.le_trans h2 h1
  omega

/-- Shift an `EdgeLabeling G` by constant `c`. -/
def EdgeLabeling.shift {n : Nat} {G : SimpleGraph n} (φ : EdgeLabeling G) (c : Int) :
    EdgeLabeling G where
  val u v := φ.val u v + c
  symm u v := by rw [φ.symm]
  adj_inj h1 h2 heq := φ.adj_inj h1 h2 (by omega)

theorem IsGood.shift {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G} (h : IsGood G φ) (c : Int) :
    IsGood G (φ.shift c) := by
  intro u v P₁ P₂
  let Q₁ := IncPath.mapOrder (φ₂ := φ) (fun _ _ hlt => by simp [EdgeLabeling.shift] at hlt; omega) P₁
  let Q₂ := IncPath.mapOrder (φ₂ := φ) (fun _ _ hlt => by simp [EdgeLabeling.shift] at hlt; omega) P₂
  have hv : Q₁.verts = Q₂.verts := congrArg IncPath.verts (h u v Q₁ Q₂)
  change P₁.verts = P₂.verts at hv
  exact IncPath.ext hv

/-- Normalize `φ` into `[1, 2 * boundAbs φ + 1]` (all values strictly positive). -/
def EdgeLabeling.normalize {n : Nat} {G : SimpleGraph n} (φ : EdgeLabeling G) :
    EdgeLabeling G :=
  φ.shift (boundAbs φ + 1)

theorem EdgeLabeling.normalize_bounds {n : Nat} {G : SimpleGraph n} (φ : EdgeLabeling G)
    (u v : Fin n) : 1 ≤ φ.normalize.val u v ∧ φ.normalize.val u v ≤ 2 * boundAbs φ + 1 := by
  have ⟨h1, h2⟩ := boundAbs_spec φ u v
  simp [EdgeLabeling.normalize, EdgeLabeling.shift]
  omega

theorem IsGood.normalize {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G} (h : IsGood G φ) :
    IsGood G φ.normalize :=
  h.shift (boundAbs φ + 1)

/-! ## Interval Min/Max & Simple Cycles -/

theorem exists_min_on_range (f : Nat → Int) (a b : Nat) (hab : a ≤ b) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ ∀ j, a ≤ j → j ≤ b → f k ≤ f j := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact ⟨0, Nat.le_refl _, Nat.le_refl _, fun j hj1 hj2 => by
      have : j = 0 := by omega
      subst this; exact Int.le_refl _⟩
  | succ b' ih =>
    rcases Nat.lt_or_eq_of_le hab with hlt | heq
    · obtain ⟨k, hk1, hk2, hkmin⟩ := ih (Nat.le_of_lt_succ hlt)
      by_cases hcmp : f k ≤ f (b' + 1)
      · refine ⟨k, hk1, Nat.le_succ_of_le hk2, fun j hj1 hj2 => ?_⟩
        rcases Nat.lt_or_eq_of_le hj2 with hjlt | hjeq
        · exact hkmin j hj1 (Nat.le_of_lt_succ hjlt)
        · rw [hjeq]; exact hcmp
      · refine ⟨b' + 1, hab, Nat.le_refl _, fun j hj1 hj2 => ?_⟩
        rcases Nat.lt_or_eq_of_le hj2 with hjlt | hjeq
        · have hlt2 : f (b' + 1) < f k := by omega
          exact Int.le_trans (Int.le_of_lt hlt2) (hkmin j hj1 (Nat.le_of_lt_succ hjlt))
        · rw [hjeq]; exact Int.le_refl _
    · subst heq
      exact ⟨b' + 1, Nat.le_refl _, Nat.le_refl _, fun j hj1 hj2 => by
        have : j = b' + 1 := by omega
        subst this; exact Int.le_refl _⟩

theorem exists_max_on_range (f : Nat → Int) (a b : Nat) (hab : a ≤ b) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ ∀ j, a ≤ j → j ≤ b → f j ≤ f k := by
  obtain ⟨k, hk1, hk2, hkmin⟩ := exists_min_on_range (fun i => -f i) a b hab
  exact ⟨k, hk1, hk2, fun j hj1 hj2 => by have := hkmin j hj1 hj2; omega⟩

def prevIdx (len i : Nat) : Nat := if i = 0 then len - 1 else i - 1
def nextIdx (len i : Nat) : Nat := if i + 1 < len then i + 1 else 0

theorem prevIdx_lt {len i : Nat} (hlen : 0 < len) (hi : i < len) : prevIdx len i < len := by
  unfold prevIdx; split <;> omega

theorem nextIdx_lt {len i : Nat} (hlen : 0 < len) : nextIdx len i < len := by
  unfold nextIdx; split <;> omega

/-- A simple cycle `verts` of length `≥ 3` in `G`. -/
structure SimpleCycle {n : Nat} (G : SimpleGraph n) where
  verts : List (Fin n)
  len_ge : 3 ≤ verts.length
  nodup : verts.Nodup
  adjChain : IsAdjChain G verts
  close_adj : ∀ h : 0 < verts.length,
    G.adj (verts[verts.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)) (verts[0]'h)

def SimpleCycle.edgeLabel {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G)
    (φ : EdgeLabeling G) (i : Nat) (hi : i < C.verts.length) : Int :=
  φ.val (C.verts[i]'hi)
    (C.verts[nextIdx C.verts.length i]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge)))

theorem SimpleCycle.edgeLabel_congr {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G)
    (φ : EdgeLabeling G) {i j : Nat} (hi : i < C.verts.length) (hj : j < C.verts.length)
    (heq : i = j) : C.edgeLabel φ i hi = C.edgeLabel φ j hj := by
  subst heq; rfl

theorem SimpleCycle.edge_adj {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G)
    (i : Nat) (hi : i < C.verts.length) :
    G.adj (C.verts[i]'hi)
      (C.verts[nextIdx C.verts.length i]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) := by
  dsimp [nextIdx]
  by_cases h : i + 1 < C.verts.length
  · simp only [h, ↓reduceIte]
    exact isAdjChain_get C.adjChain i h
  · simp only [h, ↓reduceIte]
    have hieq : i = C.verts.length - 1 := by omega
    subst hieq
    exact C.close_adj (Nat.lt_of_lt_of_le (by omega) C.len_ge)

def SimpleCycle.IsLocalMin {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G)
    (φ : EdgeLabeling G) (i : Nat) (hi : i < C.verts.length) : Prop :=
  have hpos : 0 < C.verts.length := Nat.lt_of_lt_of_le (by omega) C.len_ge
  C.edgeLabel φ i hi < C.edgeLabel φ (prevIdx C.verts.length i) (prevIdx_lt hpos hi) ∧
  C.edgeLabel φ i hi < C.edgeLabel φ (nextIdx C.verts.length i) (nextIdx_lt hpos)

theorem SimpleCycle.edgeLabel_inj {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G)
    (φ : EdgeLabeling G) (i j : Nat) (hi : i < C.verts.length) (hj : j < C.verts.length)
    (heq : C.edgeLabel φ i hi = C.edgeLabel φ j hj) : i = j := by
  have hadj_i := C.edge_adj i hi
  have hadj_j := C.edge_adj j hj
  rcases φ.adj_inj hadj_i hadj_j heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact nodup_getElem_inj C.nodup hi hj h1
  · exfalso
    have h1' := nodup_getElem_inj C.nodup hi (nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge)) h1
    have h2' := nodup_getElem_inj C.nodup (nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge)) hj h2
    have hlen := C.len_ge
    dsimp [nextIdx] at h1' h2'
    by_cases hi1 : i + 1 < C.verts.length <;> by_cases hj1 : j + 1 < C.verts.length
    · simp only [hi1, hj1, ↓reduceIte] at h1' h2'; omega
    · simp only [hi1, hj1, ↓reduceIte] at h1' h2'; omega
    · simp only [hi1, hj1, ↓reduceIte] at h1' h2'; omega
    · simp only [hi1, hj1, ↓reduceIte] at h1' h2'; omega

/-- Cyclic shift of a `SimpleCycle` by `r` steps (`r < C.verts.length`). -/
def SimpleCycle.rotate {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G)
    (r : Nat) (hr : r < C.verts.length) : SimpleCycle G where
  verts := C.verts.drop r ++ C.verts.take r
  len_ge := by simp [List.length_drop, List.length_take]; have := C.len_ge; omega
  nodup := by
    have hperm : List.Perm C.verts (C.verts.drop r ++ C.verts.take r) :=
      (List.perm_append_comm.trans (by rw [List.take_append_drop])).symm
    exact hperm.nodup C.nodup
  adjChain := by
    have hlen := C.len_ge
    have hne1 : C.verts.drop r ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    by_cases hr0 : r = 0
    · subst hr0; simp; exact C.adjChain
    · have hne2 : C.verts.take r ≠ [] := by
        intro h
        have hlt := congrArg List.length h
        rw [List.length_take] at hlt
        simp only [List.length_nil] at hlt
        omega
      have ha_drop : IsAdjChain G (C.verts.drop r) := by
        have hsp := C.adjChain
        rw [← List.take_append_drop r C.verts] at hsp
        exact isAdjChain_split_right hsp hne1
      have ha_take : IsAdjChain G (C.verts.take r) := by
        have hsp := C.adjChain
        rw [← List.take_append_drop r C.verts] at hsp
        exact isAdjChain_split_left hsp hne2
      apply isAdjChain_append_drop ha_drop ha_take
      intro x y hx hy
      have hx' : x = C.verts[C.verts.length - 1]'(by omega) := by
        have hgl : (C.verts.drop r).getLast? = C.verts.getLast? := by
          have := getLast?_append_of_ne_nil (L₁ := C.verts.take r) hne1
          rw [List.take_append_drop] at this
          exact this.symm
        rw [hgl] at hx
        have hgl2 : C.verts.getLast? = some (C.verts[C.verts.length - 1]'(by omega)) := by
          rw [List.getLast?_eq_getElem?]
          simp [List.getElem?_eq_getElem (by omega : C.verts.length - 1 < C.verts.length)]
        rw [hgl2] at hx; injection hx with hveq; exact hveq.symm
      have hy' : y = C.verts[0]'(by omega) := by
        have hhd : (C.verts.take r).head? = some (C.verts[0]'(by omega)) := by
          rw [List.head?_eq_getElem?]
          have h0 : 0 < (C.verts.take r).length := by simp [List.length_take]; omega
          rw [List.getElem?_eq_getElem h0]
          simp [List.getElem_take]
        rw [hhd] at hy; injection hy with hveq; exact hveq.symm
      rw [hx', hy']
      exact C.close_adj (by omega)
  close_adj := fun h0 => by
    have hlen := C.len_ge
    by_cases hr0 : r = 0
    · subst hr0; simp; exact C.close_adj (by omega)
    · have hlen_eq : (C.verts.drop r ++ C.verts.take r).length = C.verts.length := by
        simp [List.length_drop, List.length_take]; omega
      have hlast : (C.verts.drop r ++ C.verts.take r)[(C.verts.drop r ++ C.verts.take r).length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) =
          C.verts[r - 1]'(by omega) := by
        have hdlen : (C.verts.drop r).length = C.verts.length - r := List.length_drop
        rw [List.getElem_append_right (by omega)]
        simp only [List.getElem_take, hdlen, hlen_eq]
        exact getElem_congr_idx _ _ (by omega)
      have hfirst : (C.verts.drop r ++ C.verts.take r)[0]'h0 = C.verts[r]'hr := by
        have hdlen : (C.verts.drop r).length = C.verts.length - r := List.length_drop
        rw [List.getElem_append_left (by omega)]
        simp only [List.getElem_drop]
        exact getElem_congr_idx _ _ (by omega)
      rw [hlast, hfirst]
      have hadj := isAdjChain_get C.adjChain (r - 1) (by omega)
      have he : C.verts[r - 1 + 1]'(by omega) = C.verts[r]'hr := getElem_congr_idx _ _ (by omega)
      rw [he] at hadj
      exact hadj

theorem SimpleCycle.rotate_length {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G)
    (r : Nat) (hr : r < C.verts.length) :
    (C.rotate r hr).verts.length = C.verts.length := by
  simp [SimpleCycle.rotate, List.length_drop, List.length_take]; omega

theorem SimpleCycle.rotate_getElem {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G)
    (r : Nat) (hr : r < C.verts.length) (i : Nat) (hi : i < (C.rotate r hr).verts.length) :
    (C.rotate r hr).verts[i]'hi =
      C.verts[(r + i) % C.verts.length]'(Nat.mod_lt _ (Nat.lt_of_lt_of_le (by omega) C.len_ge)) := by
  have hlen := C.rotate_length r hr
  have hdlen : (C.verts.drop r).length = C.verts.length - r := List.length_drop
  have hi' : i < (C.verts.drop r ++ C.verts.take r).length := by
    simpa [SimpleCycle.rotate] using hi
  change (C.verts.drop r ++ C.verts.take r)[i]'hi' = _
  by_cases h : i < C.verts.length - r
  · rw [List.getElem_append_left (by omega)]
    simp only [List.getElem_drop]
    exact getElem_congr_idx _ _ (by rw [Nat.mod_eq_of_lt (by omega)])
  · rw [List.getElem_append_right (by omega)]
    simp only [List.getElem_take, hdlen]
    exact getElem_congr_idx _ _ (by
      have : r + i = C.verts.length + (i - (C.verts.length - r)) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)])

theorem nextIdx_mod_add (len r i : Nat) (hlen : 1 < len) (hr : r < len) (hi : i < len) :
    (r + nextIdx len i) % len = nextIdx len ((r + i) % len) := by
  dsimp [nextIdx]
  by_cases hi1 : i + 1 < len
  · simp only [hi1, ↓reduceIte]
    have h1 : (r + (i + 1)) % len = ((r + i) % len + 1) % len := by
      rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt hlen]
    by_cases hm : (r + i) % len + 1 < len
    · simp only [hm, ↓reduceIte]; rw [h1, Nat.mod_eq_of_lt hm]
    · have hm_eq : (r + i) % len = len - 1 := by
        have := Nat.mod_lt (r + i) (by omega : 0 < len); omega
      simp only [hm, ↓reduceIte]
      rw [h1, hm_eq, show len - 1 + 1 = len by omega, Nat.mod_self]
  · have hieq : i = len - 1 := by omega
    subst hieq
    simp only [hi1, ↓reduceIte, Nat.add_zero, Nat.mod_eq_of_lt hr]
    by_cases hr0 : r = 0
    · subst hr0
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : len - 1 < len)]
      simp only [show ¬(len - 1 + 1 < len) by omega, ↓reduceIte]
    · have hmod : (r + (len - 1)) % len = r - 1 := by
        have : r + (len - 1) = len + (r - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      simp only [show r - 1 + 1 < len by omega, ↓reduceIte]
      omega

theorem prevIdx_mod_add (len r i : Nat) (hlen : 1 < len) (hr : r < len) (hi : i < len) :
    (r + prevIdx len i) % len = prevIdx len ((r + i) % len) := by
  dsimp [prevIdx]
  by_cases hi0 : i = 0
  · subst hi0; simp only [↓reduceIte, Nat.add_zero, Nat.mod_eq_of_lt hr]
    by_cases hr0 : r = 0
    · subst hr0
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : len - 1 < len)]
      simp only [↓reduceIte]
    · simp only [hr0, ↓reduceIte]
      have : r + (len - 1) = len + (r - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · simp only [hi0, ↓reduceIte]
    by_cases hm0 : (r + i) % len = 0
    · simp only [hm0, ↓reduceIte]
      have hsum : r + i = len := by
        have hlt : r + i < 2 * len := by omega
        have hdiv := Nat.div_add_mod (r + i) len
        rw [hm0, Nat.add_zero] at hdiv
        have hge : len ≤ r + i := by
          rcases Nat.lt_or_ge (r + i) len with hlt2 | hge2
          · rw [Nat.mod_eq_of_lt hlt2] at hm0; omega
          · exact hge2
        have hq1 := Nat.div_pos hge (by omega : 0 < len)
        have hq2 := Nat.div_lt_of_lt_mul (by omega : r + i < len * 2)
        have hq : (r + i) / len = 1 := by omega
        rw [hq, Nat.mul_one] at hdiv; exact hdiv.symm
      rw [show r + (i - 1) = len - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · simp only [hm0, ↓reduceIte]
      have hdiv := (Nat.div_add_mod (r + i) len).symm
      have hm_pos : 0 < (r + i) % len := Nat.pos_of_ne_zero hm0
      have hm_lt : (r + i) % len < len := Nat.mod_lt _ (by omega)
      have hsum : r + i - 1 = ((r + i) / len) * len + ((r + i) % len - 1) := by
        have hmul : ((r + i) / len) * len = len * ((r + i) / len) := Nat.mul_comm _ _
        omega
      have hsum' : r + (i - 1) = ((r + i) / len) * len + ((r + i) % len - 1) := by omega
      rw [hsum', Nat.mul_comm ((r + i) / len) len, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem SimpleCycle.rotate_edgeLabel {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G)
    (φ : EdgeLabeling G) (r : Nat) (hr : r < C.verts.length)
    (i : Nat) (hi : i < (C.rotate r hr).verts.length) :
    (C.rotate r hr).edgeLabel φ i hi =
      C.edgeLabel φ ((r + i) % C.verts.length) (Nat.mod_lt _ (Nat.lt_of_lt_of_le (by omega) C.len_ge)) := by
  have hlen := C.rotate_length r hr
  have hlen_gt : 1 < C.verts.length := by have := C.len_ge; omega
  have hi' : i < C.verts.length := by omega
  dsimp [SimpleCycle.edgeLabel]
  rw [C.rotate_getElem r hr i hi]
  have hnx : nextIdx (C.rotate r hr).verts.length i < (C.rotate r hr).verts.length :=
    nextIdx_lt (by omega)
  rw [C.rotate_getElem r hr (nextIdx (C.rotate r hr).verts.length i) hnx]
  congr 1
  exact getElem_congr_idx _ _ (by simp only [hlen]; exact nextIdx_mod_add C.verts.length r i hlen_gt hr hi')

theorem SimpleCycle.rotate_isLocalMin {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G)
    (φ : EdgeLabeling G) (r : Nat) (hr : r < C.verts.length)
    (i : Nat) (hi : i < (C.rotate r hr).verts.length) :
    (C.rotate r hr).IsLocalMin φ i hi ↔
      C.IsLocalMin φ ((r + i) % C.verts.length) (Nat.mod_lt _ (Nat.lt_of_lt_of_le (by omega) C.len_ge)) := by
  have hlen := C.rotate_length r hr
  have hlen_gt : 1 < C.verts.length := by have := C.len_ge; omega
  have hi' : i < C.verts.length := by omega
  have hpos : 0 < C.verts.length := by omega
  have hm_lt : (r + i) % C.verts.length < C.verts.length := Nat.mod_lt _ hpos
  dsimp [SimpleCycle.IsLocalMin]
  have hp_eq : (r + prevIdx (C.rotate r hr).verts.length i) % C.verts.length =
      prevIdx C.verts.length ((r + i) % C.verts.length) := by
    simp only [hlen]; exact prevIdx_mod_add C.verts.length r i hlen_gt hr hi'
  have hn_eq : (r + nextIdx (C.rotate r hr).verts.length i) % C.verts.length =
      nextIdx C.verts.length ((r + i) % C.verts.length) := by
    simp only [hlen]; exact nextIdx_mod_add C.verts.length r i hlen_gt hr hi'
  have he0 := C.rotate_edgeLabel φ r hr i hi
  have hep := (C.rotate_edgeLabel φ r hr (prevIdx (C.rotate r hr).verts.length i) (prevIdx_lt (by omega) hi)).trans
    (C.edgeLabel_congr φ _ (prevIdx_lt hpos hm_lt) hp_eq)
  have hen := (C.rotate_edgeLabel φ r hr (nextIdx (C.rotate r hr).verts.length i) (nextIdx_lt (by omega))).trans
    (C.edgeLabel_congr φ _ (nextIdx_lt hpos) hn_eq)
  rw [he0, hep, hen]

/-- Slice `[l, r]` of a `SimpleCycle`'s vertex list as an `IncPath`. -/
def cycleSliceIncPath {n : Nat} {G : SimpleGraph n} (φ : EdgeLabeling G) (C : SimpleCycle G)
    (l r : Nat) (hlr : l ≤ r) (hr : r < C.verts.length)
    (hinc : ∀ i (hi1 : i + 1 < C.verts.length), l ≤ i → i + 1 < r →
      C.edgeLabel φ i (by omega) < C.edgeLabel φ (i + 1) hi1) :
    IncPath G φ (C.verts[l]'(by omega)) (C.verts[r]'hr) :=
  let sub := (C.verts.take (r + 1)).drop l
  have hsub_len : sub.length = r + 1 - l := by
    simp [sub, List.length_drop, List.length_take]; omega
  have hsub_ne : sub ≠ [] := by
    intro h0; have := congrArg List.length h0; rw [hsub_len] at this; simp at this; omega
  have hsub_get : ∀ i (hi : i < sub.length), sub[i]'hi = C.verts[l + i]'(by rw [hsub_len] at hi; omega) := by
    intro i hi; simp [sub, List.getElem_drop, List.getElem_take]
  { verts := sub
    head_eq := by
      have h0 : 0 < sub.length := by rw [hsub_len]; omega
      rw [List.head?_eq_getElem?]
      simp [List.getElem?_eq_getElem h0, hsub_get 0 h0]
    last_eq := by
      have hlast : sub.length - 1 < sub.length := by rw [hsub_len]; omega
      rw [List.getLast?_eq_getElem?]
      simp [List.getElem?_eq_getElem hlast, hsub_get (sub.length - 1) hlast]
      exact getElem_congr_idx _ _ (by omega)
    nodup := List.Nodup.sublist (List.drop_sublist _ _) (List.Nodup.sublist (List.take_sublist _ _) C.nodup)
    adjChain := isAdjChain_of_get hsub_ne (fun j hj => by
      have hj0 : j < sub.length := by omega
      have hj1 : j + 1 < sub.length := hj
      rw [hsub_get j hj0, hsub_get (j + 1) hj1]
      have := isAdjChain_get C.adjChain (l + j) (by rw [hsub_len] at hj1; omega)
      simpa only [Nat.add_assoc] using this)
    incChain := isIncChain_of_get hsub_ne (fun j hj => by
      have hj0 : j < sub.length := by omega
      have hj1 : j + 1 < sub.length := by omega
      have hj2 : j + 2 < sub.length := hj
      rw [hsub_get j hj0, hsub_get (j + 1) hj1, hsub_get (j + 2) hj2]
      have hcmp := hinc (l + j) (by rw [hsub_len] at hj2; omega) (by omega) (by rw [hsub_len] at hj2; omega)
      dsimp [SimpleCycle.edgeLabel, nextIdx] at hcmp
      simp only [show l + j + 1 < C.verts.length by rw [hsub_len] at hj2; omega,
                 show l + j + 1 + 1 < C.verts.length by rw [hsub_len] at hj2; omega, ↓reduceIte] at hcmp
      have he1 : C.verts[l + j + 1]'(by rw [hsub_len] at hj2; omega) =
          C.verts[l + (j + 1)]'(by rw [hsub_len] at hj2; omega) := getElem_congr_idx _ _ (by omega)
      have he2 : C.verts[l + j + 1 + 1]'(by rw [hsub_len] at hj2; omega) =
          C.verts[l + (j + 2)]'(by rw [hsub_len] at hj2; omega) := getElem_congr_idx _ _ (by omega)
      rw [← he1, ← he2]; exact hcmp) }

/-- In any good labeling, every simple cycle has at least two distinct local minima. -/
theorem cycles_two_minima_of_good {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    (hgood : IsGood G φ) (C : SimpleCycle G) :
    ∃ i, ∃ j, ∃ hi : i < C.verts.length, ∃ hj : j < C.verts.length,
      i ≠ j ∧ C.IsLocalMin φ i hi ∧ C.IsLocalMin φ j hj := by
  have hlen := C.len_ge
  let f : Nat → Int := fun i => if h : i < C.verts.length then C.edgeLabel φ i h else 0
  obtain ⟨r, hr0, hr_le, hr_min⟩ := exists_min_on_range f 0 (C.verts.length - 1) (by omega)
  have hr : r < C.verts.length := by omega
  let C' := C.rotate r hr
  have hlen' : C'.verts.length = C.verts.length := C.rotate_length r hr
  have hlen'_ge : 3 ≤ C'.verts.length := by rw [hlen']; exact C.len_ge
  have hpos' : 0 < C'.verts.length := Nat.lt_of_lt_of_le (by omega) hlen'_ge
  have h0_min : ∀ j (hj : j < C'.verts.length), j ≠ 0 →
      C'.edgeLabel φ 0 hpos' < C'.edgeLabel φ j hj := by
    intro j hj hj0
    have h1 := C.rotate_edgeLabel φ r hr 0 hpos'
    have h2 := C.rotate_edgeLabel φ r hr j hj
    have hle : C'.edgeLabel φ 0 hpos' ≤ C'.edgeLabel φ j hj := by
      rw [h1, h2]
      have hm := hr_min ((r + j) % C.verts.length) (Nat.zero_le _)
        (Nat.le_pred_of_lt (Nat.mod_lt _ (by omega)))
      dsimp [f] at hm
      simp only [show (r + j) % C.verts.length < C.verts.length from Nat.mod_lt _ (by omega),
                 hr, ↓reduceDIte] at hm
      rw [← C.edgeLabel_congr φ (i := (r + 0) % C.verts.length) _ hr (by simp [Nat.mod_eq_of_lt hr])] at hm
      exact hm
    have hne : C'.edgeLabel φ 0 hpos' ≠ C'.edgeLabel φ j hj := by
      intro heq
      exact hj0 (C'.edgeLabel_inj φ 0 j hpos' hj heq).symm
    omega
  have h0_lmin : C'.IsLocalMin φ 0 hpos' := by
    dsimp [SimpleCycle.IsLocalMin, prevIdx, nextIdx]
    simp only [↓reduceIte, show 0 + 1 < C'.verts.length by omega]
    exact ⟨h0_min (C'.verts.length - 1) (by omega) (by omega), h0_min 1 (by omega) (by omega)⟩
  by_cases hex : ∃ j, ∃ hj : j < C'.verts.length, j ≠ 0 ∧ C'.IsLocalMin φ j hj
  · obtain ⟨j, hj, hj0, hj_lmin⟩ := hex
    have h0_orig := (C.rotate_isLocalMin φ r hr 0 hpos').mp h0_lmin
    have hj_orig := (C.rotate_isLocalMin φ r hr j hj).mp hj_lmin
    refine ⟨(r + 0) % C.verts.length, (r + j) % C.verts.length,
      Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_, h0_orig, hj_orig⟩
    intro heq
    have hd : (r + 0) % C.verts.length = r := by simpa using Nat.mod_eq_of_lt hr
    rw [hd] at heq
    by_cases hrj : r + j < C.verts.length
    · rw [Nat.mod_eq_of_lt hrj] at heq; omega
    · have hj_lt : j < C.verts.length := by rw [← hlen']; exact hj
      have hmod : (r + j) % C.verts.length = r + j - C.verts.length :=
        calc (r + j) % C.verts.length
            = (C.verts.length + (r + j - C.verts.length)) % C.verts.length := by congr 1; omega
          _ = (r + j - C.verts.length) % C.verts.length := Nat.add_mod_left _ _
          _ = r + j - C.verts.length := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at heq
      omega
  · exfalso
    have hno : ∀ j (hj : j < C'.verts.length), j ≠ 0 → ¬ C'.IsLocalMin φ j hj :=
      fun j hj hj0 h => hex ⟨j, hj, hj0, h⟩
    let f' : Nat → Int := fun i => if h : i < C'.verts.length then C'.edgeLabel φ i h else 0
    obtain ⟨m, hm1, hm_le, hm_max⟩ := exists_max_on_range f' 1 (C'.verts.length - 1) (by omega)
    have hm : m < C'.verts.length := by omega
    have hinc_left : ∀ j (hj_lt : j < m),
        C'.edgeLabel φ j (by omega) < C'.edgeLabel φ (j + 1) (by omega) := by
      intro j hj_lt
      by_cases hj0 : j = 0
      · subst hj0; exact h0_min 1 (by omega) (by omega)
      · exact Classical.byContradiction fun hnot => by
          have hne : C'.edgeLabel φ j (by omega) ≠ C'.edgeLabel φ (j + 1) (by omega) :=
            fun heq => by have := C'.edgeLabel_inj φ j (j + 1) (by omega) (by omega) heq; omega
          have hgt : C'.edgeLabel φ (j + 1) (by omega) < C'.edgeLabel φ j (by omega) := by omega
          have hjm1 : j + 1 ≤ m - 1 := by
            rcases Nat.lt_or_ge j (m - 1) with h1 | h2
            · exact h1
            · exfalso
              have hjm_eq : j + 1 = m := by omega
              have hle := hm_max j (by omega) (by omega)
              simp only [f', hm, show j < C'.verts.length by omega, ↓reduceDIte] at hle
              rw [C'.edgeLabel_congr φ _ hm hjm_eq] at hgt
              omega
          obtain ⟨p, hp1, hp2, hp_min⟩ := exists_min_on_range f' (j + 1) (m - 1) hjm1
          have hp_lmin : C'.IsLocalMin φ p (by omega) := by
            dsimp [SimpleCycle.IsLocalMin, prevIdx, nextIdx]
            simp only [show p ≠ 0 by omega, show p + 1 < C'.verts.length by omega, ↓reduceIte]
            constructor
            · by_cases hp_eq : p = j + 1
              · rw [C'.edgeLabel_congr φ _ (by omega) hp_eq,
                    C'.edgeLabel_congr φ _ (by omega) (by omega : p - 1 = j)]
                exact hgt
              · have hle := hp_min (p - 1) (by omega) (by omega)
                dsimp [f'] at hle
                simp only [show p < C'.verts.length by omega, show p - 1 < C'.verts.length by omega, ↓reduceDIte] at hle
                have hne2 : C'.edgeLabel φ p (by omega) ≠ C'.edgeLabel φ (p - 1) (by omega) :=
                  fun heq => by have := C'.edgeLabel_inj φ p (p - 1) (by omega) (by omega) heq; omega
                omega
            · by_cases hp_eq : p = m - 1
              · have hpm : p + 1 = m := by omega
                rw [C'.edgeLabel_congr φ _ hm hpm]
                have hle1 := hp_min (j + 1) (by omega) (by omega)
                have hle2 := hm_max (j + 1) (by omega) (by omega)
                dsimp [f'] at hle1 hle2
                simp only [show p < C'.verts.length by omega, show j + 1 < C'.verts.length by omega,
                           hm, ↓reduceDIte] at hle1 hle2
                have hne2 : C'.edgeLabel φ p (by omega) ≠ C'.edgeLabel φ m hm :=
                  fun heq => by have := C'.edgeLabel_inj φ p m (by omega) hm heq; omega
                omega
              · have hle := hp_min (p + 1) (by omega) (by omega)
                dsimp [f'] at hle
                simp only [show p < C'.verts.length by omega, show p + 1 < C'.verts.length by omega, ↓reduceDIte] at hle
                have hne2 : C'.edgeLabel φ p (by omega) ≠ C'.edgeLabel φ (p + 1) (by omega) :=
                  fun heq => by have := C'.edgeLabel_inj φ p (p + 1) (by omega) (by omega) heq; omega
                omega
          exact hno p (by omega) (by omega) hp_lmin
    have hdec_right : ∀ j (hmj : m ≤ j) (hj1 : j + 1 < C'.verts.length),
        C'.edgeLabel φ (j + 1) (by omega) < C'.edgeLabel φ j (by omega) := by
      intro j hmj hj1
      exact Classical.byContradiction fun hnot => by
        have hne : C'.edgeLabel φ j (by omega) ≠ C'.edgeLabel φ (j + 1) (by omega) :=
          fun heq => by have := C'.edgeLabel_inj φ j (j + 1) (by omega) hj1 heq; omega
        have hgt : C'.edgeLabel φ j (by omega) < C'.edgeLabel φ (j + 1) (by omega) := by omega
        have hmj_strict : m + 1 ≤ j := by
          rcases Nat.lt_or_ge m j with h1 | h2
          · exact h1
          · exfalso
            have hjm : j = m := by omega
            have hle := hm_max (j + 1) (by omega) (by omega)
            simp only [f', hj1, hm, ↓reduceDIte] at hle
            rw [C'.edgeLabel_congr φ _ hm hjm] at hgt
            omega
        obtain ⟨p, hp1, hp2, hp_min⟩ := exists_min_on_range f' (m + 1) j hmj_strict
        have hp_lmin : C'.IsLocalMin φ p (by omega) := by
          dsimp [SimpleCycle.IsLocalMin, prevIdx, nextIdx]
          simp only [show p ≠ 0 by omega, show p + 1 < C'.verts.length by omega, ↓reduceIte]
          constructor
          · by_cases hp_eq : p = m + 1
            · have hpm : p - 1 = m := by omega
              rw [C'.edgeLabel_congr φ _ hm hpm]
              have hle1 := hp_min j (by omega) (by omega)
              have hle2 := hm_max j (by omega) (by omega)
              dsimp [f'] at hle1 hle2
              simp only [show p < C'.verts.length by omega, show j < C'.verts.length by omega,
                         hm, ↓reduceDIte] at hle1 hle2
              have hne2 : C'.edgeLabel φ p (by omega) ≠ C'.edgeLabel φ m hm :=
                fun heq => by have := C'.edgeLabel_inj φ p m (by omega) hm heq; omega
              omega
            · have hle := hp_min (p - 1) (by omega) (by omega)
              dsimp [f'] at hle
              simp only [show p < C'.verts.length by omega, show p - 1 < C'.verts.length by omega, ↓reduceDIte] at hle
              have hne2 : C'.edgeLabel φ p (by omega) ≠ C'.edgeLabel φ (p - 1) (by omega) :=
                fun heq => by have := C'.edgeLabel_inj φ p (p - 1) (by omega) (by omega) heq; omega
              omega
          · by_cases hp_eq : p = j
            · rw [C'.edgeLabel_congr φ _ (by omega) hp_eq,
                  C'.edgeLabel_congr φ _ (by omega) (by omega : p + 1 = j + 1)]
              exact hgt
            · have hle := hp_min (p + 1) (by omega) (by omega)
              dsimp [f'] at hle
              simp only [show p < C'.verts.length by omega, show p + 1 < C'.verts.length by omega, ↓reduceDIte] at hle
              have hne2 : C'.edgeLabel φ p (by omega) ≠ C'.edgeLabel φ (p + 1) (by omega) :=
                fun heq => by have := C'.edgeLabel_inj φ p (p + 1) (by omega) (by omega) heq; omega
              omega
        exact hno p (by omega) (by omega) hp_lmin
    by_cases hm_end : m = C'.verts.length - 1
    · let u := C'.verts[1]'(by omega)
      let v := C'.verts[0]'hpos'
      let P1_tail := cycleSliceIncPath φ C' 1 (C'.verts.length - 1) (by omega) (by omega)
        (fun i _ _ hi2 => hinc_left i (by omega))
      let L1 := P1_tail.verts ++ [v]
      have hL1_ne : L1 ≠ [] := by simp [L1]
      have hpt_len : P1_tail.verts.length = C'.verts.length - 1 := by
        simp [P1_tail, cycleSliceIncPath, List.length_take]; omega
      have hL1_len : L1.length = C'.verts.length := by simp [L1, hpt_len]; omega
      let P1 : IncPath G φ u v :=
        { verts := L1
          head_eq := by
            have := P1_tail.head_eq
            cases hpt : P1_tail.verts with
            | nil => rw [hpt] at this; simp at this
            | cons a t =>
              rw [hpt] at this; simp at this
              simp only [L1, hpt, List.cons_append, List.head?_cons]
              exact congrArg some this
          last_eq := getLast?_append_of_ne_nil (by simp)
          nodup := by
            refine List.nodup_append.mpr ⟨P1_tail.nodup, by simp, ?_⟩
            intro z hz y hy heq
            simp only [List.mem_singleton] at hy; subst hy; rw [heq] at hz
            have hx' : v ∈ C'.verts.drop 1 := by
              have : P1_tail.verts = (C'.verts.take C'.verts.length).drop 1 := by
                simp [P1_tail, cycleSliceIncPath, show C'.verts.length - 1 + 1 = C'.verts.length by omega]
              rw [this, List.take_length] at hz; exact hz
            have hhead0 : C'.verts = v :: C'.verts.drop 1 := by
              cases hC : C'.verts with
              | nil => rw [hC] at hlen'_ge; simp at hlen'_ge
              | cons hd tl => simp [v, hC]
            have hnd := C'.nodup
            rw [hhead0, List.nodup_cons] at hnd
            exact hnd.1 hx'
          adjChain := isAdjChain_append_drop P1_tail.adjChain (by trivial : IsAdjChain G [v]) (fun x y hx hy => by
            have hx' : x = C'.verts[C'.verts.length - 1]'(by omega) := by
              rw [P1_tail.last_eq] at hx; injection hx with heq; exact heq.symm
            have hy' : y = v := by simp at hy; exact hy.symm
            rw [hx', hy']
            exact C'.close_adj hpos')
          incChain := isIncChain_of_get hL1_ne (fun j hj => by
            by_cases hj_in : j + 2 < P1_tail.verts.length
            · have hget_eq : ∀ t (ht : t < P1_tail.verts.length), L1[t]'(by simp [L1]; omega) = P1_tail.verts[t]'ht :=
                fun t ht => List.getElem_append_left ht
              rw [hget_eq j (by omega), hget_eq (j + 1) (by omega), hget_eq (j + 2) hj_in]
              exact isIncChain_get P1_tail.incChain j hj_in
            · have hj_eq : j = C'.verts.length - 3 := by omega
              have hj0 : L1[j]'(by omega) = C'.verts[C'.verts.length - 2]'(by omega) := by
                rw [List.getElem_append_left (by omega)]
                simp [P1_tail, cycleSliceIncPath, List.getElem_take]
                exact getElem_congr_idx _ _ (by omega)
              have hj1 : L1[j + 1]'(by omega) = C'.verts[C'.verts.length - 1]'(by omega) := by
                rw [List.getElem_append_left (by omega)]
                simp [P1_tail, cycleSliceIncPath, List.getElem_take]
                exact getElem_congr_idx _ _ (by omega)
              have hj2 : L1[j + 2]'hj = v := by
                rw [List.getElem_append_right (by omega)]
                have hidx0 : j + 2 - P1_tail.verts.length = 0 := by omega
                simp only [hidx0, List.getElem_singleton]
              rw [hj0, hj1, hj2]
              have hcmp := hinc_left (C'.verts.length - 2) (by omega)
              dsimp [SimpleCycle.edgeLabel, nextIdx] at hcmp
              simp only [show C'.verts.length - 2 + 1 < C'.verts.length by omega,
                         show ¬(C'.verts.length - 2 + 1 + 1 < C'.verts.length) by omega, ↓reduceIte] at hcmp
              simpa only [getElem_congr_idx (L := C'.verts) (i := C'.verts.length - 2 + 1)
                (j := C'.verts.length - 1) (by omega) (by omega) (by omega)] using hcmp) }
      let P2 : IncPath G φ u v := IncPath.single φ (G.symm (isAdjChain_get C'.adjChain 0 (by omega)))
      have heq := congrArg (fun P => P.verts.length) (hgood u v P1 P2)
      simp only [P1, P2, hL1_len] at heq
      have h2_len : (IncPath.single φ (G.symm (isAdjChain_get C'.adjChain 0 (by omega)))).verts.length = 2 := rfl
      rw [h2_len] at heq
      omega
    · let u := C'.verts[0]'hpos'
      let v := C'.verts[m + 1]'(by omega)
      let P1 : IncPath G φ u v :=
        cycleSliceIncPath φ C' 0 (m + 1) (by omega) (by omega) (fun i _ _ _ => hinc_left i (by omega))
      let tail2 := (C'.verts.drop (m + 1)).reverse
      have ht2_len : tail2.length = C'.verts.length - (m + 1) := by
        simp [tail2, List.length_reverse, List.length_drop]
      have ht2_get : ∀ i (hi : i < tail2.length),
          tail2[i]'hi = C'.verts[C'.verts.length - 1 - i]'(by rw [ht2_len] at hi; omega) := by
        intro i hi
        simp only [tail2, List.getElem_reverse, List.getElem_drop, List.length_drop]
        exact getElem_congr_idx _ _ (by rw [ht2_len] at hi; omega)
      let L2 := u :: tail2
      have hL2_ne : L2 ≠ [] := by simp [L2]
      have hL2_len : L2.length = C'.verts.length - m := by simp [L2, ht2_len]; omega
      have hL2_get0 : L2[0]'(by simp [L2]) = C'.verts[0]'hpos' := rfl
      have hL2_get_succ : ∀ i (hi : i + 1 < L2.length),
          L2[i + 1]'hi = C'.verts[C'.verts.length - 1 - i]'(by rw [hL2_len] at hi; omega) := by
        intro i hi
        simp only [L2, List.getElem_cons_succ]
        exact ht2_get i (by simp [L2] at hi; omega)
      let P2 : IncPath G φ u v :=
        { verts := L2
          head_eq := rfl
          last_eq := by
            have hlast : L2.length - 1 < L2.length := by rw [hL2_len]; omega
            rw [List.getLast?_eq_getElem?]
            simp only [List.getElem?_eq_getElem hlast]
            have hl1 : L2.length - 1 = (L2.length - 2) + 1 := by rw [hL2_len]; omega
            have hl2 : (L2.length - 2) + 1 < L2.length := by omega
            have hget := hL2_get_succ (L2.length - 2) hl2
            have heq_idx : C'.verts.length - 1 - (L2.length - 2) = m + 1 := by rw [hL2_len]; omega
            have hget_last : L2[L2.length - 1]'hlast = L2[(L2.length - 2) + 1]'hl2 := getElem_congr_idx _ _ hl1
            rw [hget_last, hget]
            congr 1; exact getElem_congr_idx _ _ heq_idx
          nodup := by
            have hperm : List.Perm L2 (u :: C'.verts.drop (m + 1)) :=
              List.Perm.cons u (List.reverse_perm _)
            apply List.Perm.nodup hperm.symm
            have hsub : (u :: C'.verts.drop (m + 1)).Sublist C'.verts := by
              cases hC : C'.verts with
              | nil => rw [hC] at hlen'_ge; simp at hlen'_ge
              | cons hd tl =>
                have hhd : hd = u := by simp [u, hC]
                rw [hhd]
                simp only [List.drop_succ_cons]
                exact List.Sublist.cons_cons u (List.drop_sublist m tl)
            exact List.Nodup.sublist hsub C'.nodup
          adjChain := isAdjChain_of_get hL2_ne (fun j hj => by
            cases j with
            | zero =>
              rw [hL2_get0, hL2_get_succ 0 hj]
              simp only [Nat.sub_zero]
              exact G.symm (C'.close_adj (by omega))
            | succ j' =>
              rw [hL2_get_succ j' (by omega), hL2_get_succ (j' + 1) hj]
              have hidx : C'.verts.length - 1 - j' = (C'.verts.length - 1 - (j' + 1)) + 1 := by
                rw [hL2_len] at hj; omega
              have he_idx : C'.verts[C'.verts.length - 1 - j']'(by rw [hL2_len] at hj; omega) =
                  C'.verts[(C'.verts.length - 1 - (j' + 1)) + 1]'(by rw [hL2_len] at hj; omega) :=
                getElem_congr_idx _ _ hidx
              rw [he_idx]
              exact G.symm (isAdjChain_get C'.adjChain (C'.verts.length - 1 - (j' + 1)) (by rw [hL2_len] at hj; omega)))
          incChain := isIncChain_of_get hL2_ne (fun j hj => by
            cases j with
            | zero =>
              rw [hL2_get0, hL2_get_succ 0 (by omega), hL2_get_succ 1 hj]
              simp only [Nat.sub_zero]
              have h1 : φ.val (C'.verts[0]'(by omega)) (C'.verts[C'.verts.length - 1]'(by omega)) =
                  C'.edgeLabel φ (C'.verts.length - 1) (by omega) := by
                rw [φ.symm]
                dsimp [SimpleCycle.edgeLabel, nextIdx]
                simp only [show ¬(C'.verts.length - 1 + 1 < C'.verts.length) by omega, ↓reduceIte]
              have h2 : φ.val (C'.verts[C'.verts.length - 1]'(by omega)) (C'.verts[C'.verts.length - 1 - 1]'(by omega)) =
                  C'.edgeLabel φ (C'.verts.length - 2) (by omega) := by
                rw [φ.symm]
                dsimp [SimpleCycle.edgeLabel, nextIdx]
                simp only [show C'.verts.length - 2 + 1 < C'.verts.length by omega, ↓reduceIte]
                congr 2 <;> omega
              rw [h1, h2]
              have hdec := hdec_right (C'.verts.length - 2) (by rw [hL2_len] at hj; omega) (by omega)
              rw [C'.edgeLabel_congr φ (i := C'.verts.length - 2 + 1) (j := C'.verts.length - 1)
                (by omega) (by omega) (by omega)] at hdec
              exact hdec
            | succ j' =>
              rw [hL2_get_succ j' (by omega), hL2_get_succ (j' + 1) (by omega), hL2_get_succ (j' + 2) hj]
              have h1 : φ.val (C'.verts[C'.verts.length - 1 - j']'(by rw [hL2_len] at hj; omega))
                    (C'.verts[C'.verts.length - 1 - (j' + 1)]'(by rw [hL2_len] at hj; omega)) =
                  C'.edgeLabel φ (C'.verts.length - 1 - (j' + 1)) (by rw [hL2_len] at hj; omega) := by
                rw [φ.symm]
                dsimp [SimpleCycle.edgeLabel, nextIdx]
                simp only [show C'.verts.length - 1 - (j' + 1) + 1 < C'.verts.length by rw [hL2_len] at hj; omega, ↓reduceIte]
                congr 2; rw [hL2_len] at hj; omega
              have h2 : φ.val (C'.verts[C'.verts.length - 1 - (j' + 1)]'(by rw [hL2_len] at hj; omega))
                    (C'.verts[C'.verts.length - 1 - (j' + 2)]'(by rw [hL2_len] at hj; omega)) =
                  C'.edgeLabel φ (C'.verts.length - 1 - (j' + 2)) (by rw [hL2_len] at hj; omega) := by
                rw [φ.symm]
                dsimp [SimpleCycle.edgeLabel, nextIdx]
                simp only [show C'.verts.length - 1 - (j' + 2) + 1 < C'.verts.length by rw [hL2_len] at hj; omega, ↓reduceIte]
                congr 2; rw [hL2_len] at hj; omega
              rw [h1, h2]
              have hdec := hdec_right (C'.verts.length - 1 - (j' + 2)) (by rw [hL2_len] at hj; omega) (by rw [hL2_len] at hj; omega)
              rw [C'.edgeLabel_congr φ (i := C'.verts.length - 1 - (j' + 2) + 1)
                (j := C'.verts.length - 1 - (j' + 1)) (by rw [hL2_len] at hj; omega)
                (by rw [hL2_len] at hj; omega) (by rw [hL2_len] at hj; omega)] at hdec
              exact hdec) }
      have heq := congrArg (fun P => P.verts[1]?) (hgood u v P1 P2)
      have hget1 : P1.verts[1]? = some (C'.verts[1]'(by omega)) := by
        have hlen1 : 1 < P1.verts.length := by simp [P1, cycleSliceIncPath, List.length_take]; omega
        rw [List.getElem?_eq_getElem hlen1]
        simp [P1, cycleSliceIncPath, List.getElem_take]
      have hget2 : P2.verts[1]? = some (C'.verts[C'.verts.length - 1]'(by omega)) := by
        simp only [P2, L2, List.getElem?_cons_succ]
        have : 0 < tail2.length := by rw [ht2_len]; omega
        rw [List.getElem?_eq_getElem this, ht2_get 0 this]
        simp only [Nat.sub_zero]
      rw [hget1, hget2] at heq
      injection heq with hv_eq
      have hidx := nodup_getElem_inj C'.nodup (by omega) (by omega) hv_eq
      omega

/-- Find the first index `j ≥ 1` in `L` belonging to `T`. -/
theorem exists_first_mem_from_one {n : Nat} (L T : List (Fin n))
    (h1 : ∃ j, ∃ hj : j < L.length, 1 ≤ j ∧ L[j]'hj ∈ T) :
    ∃ j, ∃ hj : j < L.length, 1 ≤ j ∧ (L[j]'hj ∈ T) ∧
      ∀ i (hi : i < L.length), 1 ≤ i → i < j → L[i]'hi ∉ T := by
  suffices h : ∀ (k : Nat) (hk : k < L.length),
      (∃ j, ∃ hj : j < L.length, 1 ≤ j ∧ j ≤ k ∧ L[j]'hj ∈ T) →
      ∃ j, ∃ hj : j < L.length, 1 ≤ j ∧ j ≤ k ∧ L[j]'hj ∈ T ∧
        ∀ i (hi : i < L.length), 1 ≤ i → i < j → L[i]'hi ∉ T by
    obtain ⟨j0, hj0_lt, hj0_1, hj0_mem⟩ := h1
    obtain ⟨j, hj_lt, hj1, _, hjmem, hjmin⟩ := h j0 hj0_lt ⟨j0, hj0_lt, hj0_1, Nat.le_refl _, hj0_mem⟩
    exact ⟨j, hj_lt, hj1, hjmem, hjmin⟩
  intro k
  induction k with
  | zero => intro _ ⟨j, _, hj1, hj0, _⟩; omega
  | succ k' ih =>
    intro hk ⟨j0, hj0_lt, hj0_1, hj0_le, hj0_mem⟩
    by_cases hex_prev : ∃ j, ∃ hj : j < L.length, 1 ≤ j ∧ j ≤ k' ∧ L[j]'hj ∈ T
    · obtain ⟨j, hj_lt, hj1, hjk, hjmem, hjmin⟩ := ih (by omega) hex_prev
      exact ⟨j, hj_lt, hj1, Nat.le_succ_of_le hjk, hjmem, hjmin⟩
    · have hj0_eq : j0 = k' + 1 :=
        Classical.byContradiction fun hne => hex_prev ⟨j0, hj0_lt, hj0_1, by omega, hj0_mem⟩
      subst hj0_eq
      refine ⟨k' + 1, hj0_lt, hj0_1, Nat.le_refl _, hj0_mem, fun i hi hi1 hi2 hmem => ?_⟩
      exact hex_prev ⟨i, hi, hi1, by omega, hmem⟩

/-- Find the unique index `k < L.length` of `y ∈ L`. -/
theorem exists_index_of_mem {n : Nat} {L : List (Fin n)} {y : Fin n} (hy : y ∈ L) :
    ∃ k, ∃ hk : k < L.length, L[k]'hk = y := by
  induction L with
  | nil => simp at hy
  | cons a t ih =>
    rcases List.mem_cons.mp hy with heq | hmem
    · subst heq; exact ⟨0, by simp, rfl⟩
    · obtain ⟨k, hk, hget⟩ := ih hmem
      exact ⟨k + 1, by simp; omega, hget⟩

/-- If every simple cycle has at least two local minima, then `φ` is good. -/
theorem good_of_cycles_two_minima {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    (hcyc : ∀ C : SimpleCycle G,
      ∃ i, ∃ j, ∃ hi : i < C.verts.length, ∃ hj : j < C.verts.length,
        i ≠ j ∧ C.IsLocalMin φ i hi ∧ C.IsLocalMin φ j hj) :
    IsGood G φ := by
  intro u v P₁ P₂
  suffices h : ∀ (m : Nat) (u : Fin n) (P₁ P₂ : IncPath G φ u v),
      P₁.verts.length ≤ m → P₁.verts = P₂.verts by
    exact IncPath.ext (h P₁.verts.length u P₁ P₂ (Nat.le_refl _))
  intro m
  induction m with
  | zero =>
    intro u P₁ P₂ hlen
    cases hP1 : P₁.verts with
    | nil => have := P₁.head_eq; rw [hP1] at this; simp at this
    | cons _ _ => rw [hP1] at hlen; simp at hlen
  | succ m ih =>
    intro u P₁ P₂ hlen
    refine Classical.byContradiction fun hne_verts => ?_
    cases hL1 : P₁.verts with
    | nil => have := P₁.head_eq; rw [hL1] at this; simp at this
    | cons a1 t1 =>
      have ha1 : a1 = u := head?_eq_some_of_cons (by rw [← hL1]; exact P₁.head_eq)
      rw [ha1] at hL1
      cases t1 with
      | nil =>
        have hv1 : u = v := by
          have := P₁.last_eq; rw [hL1] at this; simp at this; exact this
        subst hv1
        have hP2_eq := head_eq_last_of_nodup_len1 P₂.nodup P₂.head_eq P₂.last_eq
        exact hne_verts (hL1.trans hP2_eq.symm)
      | cons x1 r1 =>
        cases hL2 : P₂.verts with
        | nil => have := P₂.head_eq; rw [hL2] at this; simp at this
        | cons a2 t2 =>
          have ha2 : a2 = u := head?_eq_some_of_cons (by rw [← hL2]; exact P₂.head_eq)
          rw [ha2] at hL2
          cases t2 with
          | nil =>
            have hv2 : u = v := by
              have := P₂.last_eq; rw [hL2] at this; simp at this; exact this
            subst hv2
            have hP1_eq := head_eq_last_of_nodup_len1 P₁.nodup P₁.head_eq P₁.last_eq
            exact hne_verts (hP1_eq.trans hL2.symm)
          | cons x2 r2 =>
            by_cases hx : x1 = x2
            · subst hx
              have htail := ih x1 (P₁.tailPath hL1) (P₂.tailPath hL2) (by
                rw [hL1] at hlen; simp [IncPath.tailPath] at hlen ⊢; omega)
              simp only [IncPath.tailPath] at htail
              exact hne_verts (by rw [hL1, hL2, htail])
            · have hv_in2 : v ∈ P₂.verts := mem_of_getLast? P₂.last_eq
              have hlast_lt : P₁.verts.length - 1 < P₁.verts.length := by rw [hL1]; simp
              have hlast_ge1 : 1 ≤ P₁.verts.length - 1 := by rw [hL1]; simp
              have hv_get1 : P₁.verts[P₁.verts.length - 1]'hlast_lt = v := by
                have hgl := P₁.last_eq
                rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast_lt] at hgl
                injection hgl
              obtain ⟨j, hj_lt, hj1, hj_mem, hj_min⟩ :=
                exists_first_mem_from_one P₁.verts P₂.verts
                  ⟨P₁.verts.length - 1, hlast_lt, hlast_ge1, by rw [hv_get1]; exact hv_in2⟩
              let y := P₁.verts[j]'hj_lt
              obtain ⟨k, hk_lt, hk_get⟩ := exists_index_of_mem hj_mem
              have hk1 : 1 ≤ k :=
                Classical.byContradiction fun hk0 => by
                  have hk_eq0 : k = 0 := by omega
                  subst hk_eq0
                  have hu2 : P₂.verts[0]'hk_lt = u := by simp [hL2]
                  have hu1 : P₁.verts[0]'(by rw [hL1]; simp) = u := by simp [hL1]
                  have h0_eq : P₁.verts[j]'hj_lt = P₁.verts[0]'(by rw [hL1]; simp) := by
                    rw [← hk_get, hu2, hu1]
                  have hidx0 := nodup_getElem_inj P₁.nodup hj_lt (by rw [hL1]; simp) h0_eq
                  omega
              have hjk_ge3 : 3 ≤ j + k :=
                Classical.byContradiction fun hlt => by
                  have hj_eq1 : j = 1 := by omega
                  have hk_eq1 : k = 1 := by omega
                  subst hj_eq1 hk_eq1
                  have hy1 : P₁.verts[1]'hj_lt = x1 := by simp [hL1]
                  have hy2 : P₂.verts[1]'hk_lt = x2 := by simp [hL2]
                  exact hx (hy1.symm.trans (hk_get.symm ▸ hy2))
              let q1 := P₁.verts.take (j + 1)
              let q2_mid := ((P₂.verts.take k).drop 1).reverse
              have hq1_len : q1.length = j + 1 := by simp [q1, List.length_take]; omega
              have hq2_len : q2_mid.length = k - 1 := by
                simp [q2_mid, List.length_reverse, List.length_take]; omega
              let Cverts := q1 ++ q2_mid
              have hC_len : Cverts.length = j + k := by simp [Cverts, hq1_len, hq2_len]; omega
              have hq1_get : ∀ i (hi : i < q1.length), q1[i]'hi = P₁.verts[i]'(by rw [hq1_len] at hi; omega) := by
                intro i hi; simp [q1, List.getElem_take]
              have hq2_get : ∀ i (hi : i < q2_mid.length),
                  q2_mid[i]'hi = P₂.verts[k - 1 - i]'(by rw [hq2_len] at hi; omega) := by
                intro i hi
                simp only [q2_mid, List.getElem_reverse, List.getElem_drop, List.getElem_take,
                           List.length_drop, List.length_take]
                exact getElem_congr_idx _ _ (by rw [hq2_len] at hi; omega)
              have hC_nodup : Cverts.Nodup := by
                refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
                · exact List.Nodup.sublist (List.take_sublist _ _) P₁.nodup
                · have hsub : ((P₂.verts.take k).drop 1).Sublist P₂.verts :=
                    List.Sublist.trans (List.drop_sublist _ _) (List.take_sublist _ _)
                  exact List.Perm.nodup (List.reverse_perm _).symm (List.Nodup.sublist hsub P₂.nodup)
                · intro z hz1 z' hz2 heqz
                  subst heqz
                  have hz2' : z ∈ (P₂.verts.take k).drop 1 := List.mem_reverse.mp hz2
                  have hz_in_p2 : z ∈ P₂.verts :=
                    List.mem_of_mem_take (List.mem_of_mem_drop hz2')
                  obtain ⟨i, hi_lt, hi_get⟩ := exists_index_of_mem hz1
                  rw [hq1_get i hi_lt] at hi_get
                  have hi_lt_p1 : i < P₁.verts.length := by rw [hq1_len] at hi_lt; omega
                  by_cases hi0 : i = 0
                  · subst hi0
                    have hzu : z = u := by simpa [hL1] using hi_get.symm
                    subst hzu
                    have hnd2 := P₂.nodup
                    rw [hL2, List.nodup_cons] at hnd2
                    obtain ⟨t, ht, ht_get⟩ := exists_index_of_mem hz2'
                    have ht_len : ((P₂.verts.take k).drop 1).length = k - 1 := by
                      simp [List.length_take]; omega
                    have ht_lt_k : t < k - 1 := by rw [← ht_len]; exact ht
                    have hp2_len : P₂.verts.length = r2.length + 2 := by rw [hL2]; simp
                    have ht_p2 : ((P₂.verts.take k).drop 1)[t]'ht = P₂.verts[1 + t]'(by omega) := by
                      rw [List.getElem_drop, List.getElem_take]
                    rw [ht_p2] at ht_get
                    have h_in_tail : P₂.verts[1 + t]'(by omega) ∈ x2 :: r2 := by
                      have hmem_idx : (x2 :: r2)[t]'(by simp; omega) ∈ x2 :: r2 := List.getElem_mem _
                      have heq_elem : P₂.verts[1 + t]'(by omega) = (x2 :: r2)[t]'(by simp; omega) := by
                        have hsub : P₂.verts[1 + t]'(by omega) = (z :: x2 :: r2)[t + 1]'(by simp; omega) := by
                          simp only [hL2]
                          exact getElem_congr_idx _ _ (by omega)
                        rw [hsub]
                        rfl
                      rw [heq_elem]
                      exact hmem_idx
                    exact hnd2.1 (ht_get ▸ h_in_tail)
                  · by_cases hij : i = j
                    · subst hij
                      have hzy : z = y := hi_get.symm
                      subst hzy
                      obtain ⟨t, ht, ht_get⟩ := exists_index_of_mem hz2'
                      have ht_len : ((P₂.verts.take k).drop 1).length = k - 1 := by
                        simp [List.length_take]; omega
                      have ht_lt_k : t < k - 1 := by rw [← ht_len]; exact ht
                      have ht_p2 : ((P₂.verts.take k).drop 1)[t]'ht = P₂.verts[1 + t]'(by omega) := by
                        rw [List.getElem_drop, List.getElem_take]
                      rw [ht_p2] at ht_get
                      have hidx_eq := nodup_getElem_inj P₂.nodup (by omega) hk_lt (ht_get.trans hk_get.symm)
                      omega
                    · have hi_ge1 : 1 ≤ i := by omega
                      have hi_lt_j : i < j := by rw [hq1_len] at hi_lt; omega
                      exact (hj_min i hi_lt_p1 hi_ge1 hi_lt_j) (by rw [hi_get]; exact hz_in_p2)
              have hC_adj : IsAdjChain G Cverts := by
                have hq1_ne : q1 ≠ [] := by
                  intro h0; have := congrArg List.length h0; rw [hq1_len] at this; simp at this
                have hq1_adj : IsAdjChain G q1 := by
                  have hsp := P₁.adjChain
                  rw [← List.take_append_drop (j + 1) P₁.verts] at hsp
                  exact isAdjChain_split_left hsp hq1_ne
                by_cases hq2_empty : q2_mid = []
                · simp [Cverts, hq2_empty]; exact hq1_adj
                · have hq2_adj : IsAdjChain G q2_mid := isAdjChain_of_get hq2_empty (fun i hi => by
                    rw [hq2_get i (by omega), hq2_get (i + 1) hi]
                    have he_idx : P₂.verts[k - 1 - i]'(by rw [hq2_len] at hi; omega) =
                        P₂.verts[(k - 1 - (i + 1)) + 1]'(by rw [hq2_len] at hi; omega) :=
                      getElem_congr_idx _ _ (by rw [hq2_len] at hi; omega)
                    rw [he_idx]
                    exact G.symm (isAdjChain_get P₂.adjChain (k - 1 - (i + 1)) (by rw [hq2_len] at hi; omega)))
                  apply isAdjChain_append_drop hq1_adj hq2_adj
                  intro a b ha hb
                  have ha' : a = y := by
                    rw [List.getLast?_eq_getElem?] at ha
                    have hl1 : q1.length - 1 < q1.length := by rw [hq1_len]; omega
                    rw [List.getElem?_eq_getElem hl1, hq1_get (q1.length - 1) hl1] at ha
                    injection ha with ha_eq
                    rw [← ha_eq]
                    exact getElem_congr_idx _ _ (by rw [hq1_len]; omega)
                  have hb' : b = P₂.verts[k - 1]'(by omega) := by
                    rw [List.head?_eq_getElem?] at hb
                    have hpos : 0 < q2_mid.length := by
                      cases hq2 : q2_mid with
                      | nil => contradiction
                      | cons _ _ => simp
                    rw [List.getElem?_eq_getElem hpos, hq2_get 0 hpos] at hb
                    injection hb with hb_eq
                    exact hb_eq.symm
                  dsimp [y] at ha' ⊢
                  rw [ha', hb', ← hk_get]
                  have hadj := isAdjChain_get P₂.adjChain (k - 1) (by omega)
                  have he_idx : P₂.verts[(k - 1) + 1]'(by omega) = P₂.verts[k]'hk_lt :=
                    getElem_congr_idx _ _ (by omega)
                  rw [he_idx] at hadj
                  exact G.symm hadj
              have hC_close : ∀ h : 0 < Cverts.length,
                  G.adj (Cverts[Cverts.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)) (Cverts[0]'h) := by
                intro h
                have hfirst : Cverts[0]'h = u := by
                  rw [List.getElem_append_left (by rw [hq1_len]; omega), hq1_get 0 (by rw [hq1_len]; omega)]
                  simp [hL1]
                rw [hfirst]
                by_cases hk1_eq : k = 1
                · have hlast_idx : Cverts.length - 1 < q1.length := by rw [hC_len, hq1_len, hk1_eq]; omega
                  rw [List.getElem_append_left hlast_idx, hq1_get (Cverts.length - 1) hlast_idx]
                  have hget_j : P₁.verts[Cverts.length - 1]'(by rw [hq1_len] at hlast_idx; omega) = y :=
                    getElem_congr_idx _ _ (by rw [hC_len, hk1_eq]; omega)
                  have hy_eq_x2 : y = x2 := by dsimp [y]; rw [← hk_get]; simp [hL2, hk1_eq]
                  rw [hget_j, hy_eq_x2]
                  have hadj0 := G.symm (isAdjChain_get P₂.adjChain 0 (by rw [hL2]; simp))
                  have hp2_0 : P₂.verts[0]'(by rw [hL2]; simp) = u := by simp [hL2]
                  have hp2_1 : P₂.verts[1]'(by rw [hL2]; simp) = x2 := by simp [hL2]
                  simpa only [hp2_0, hp2_1] using hadj0
                · have hq2_pos : 0 < q2_mid.length := by rw [hq2_len]; omega
                  have hge_q1 : q1.length ≤ Cverts.length - 1 := by rw [hC_len, hq1_len]; omega
                  rw [List.getElem_append_right hge_q1]
                  rw [hq2_get (Cverts.length - 1 - q1.length) (by rw [hq2_len]; omega)]
                  have he_x2 : P₂.verts[k - 1 - (Cverts.length - 1 - q1.length)]'(by rw [hC_len, hq1_len]; omega) = x2 := by
                    have h1 := getElem_congr_idx (L := P₂.verts) (i := k - 1 - (Cverts.length - 1 - q1.length))
                      (j := 1) (by rw [hC_len, hq1_len]; omega) (by rw [hL2]; simp) (by rw [hC_len, hq1_len]; omega)
                    simpa [hL2] using h1
                  rw [he_x2]
                  have hadj0 := G.symm (isAdjChain_get P₂.adjChain 0 (by rw [hL2]; simp))
                  have hp2_0 : P₂.verts[0]'(by rw [hL2]; simp) = u := by simp [hL2]
                  have hp2_1 : P₂.verts[1]'(by rw [hL2]; simp) = x2 := by simp [hL2]
                  simpa only [hp2_0, hp2_1] using hadj0
              let C : SimpleCycle G :=
                { verts := Cverts
                  len_ge := by rw [hC_len]; exact hjk_ge3
                  nodup := hC_nodup
                  adjChain := hC_adj
                  close_adj := hC_close }
              obtain ⟨i1, i2, hi1, hi2, hne_i, hmin1, hmin2⟩ := hcyc C
              have hnot_q1 : ∀ i (hi : i < C.verts.length), 0 < i → i < j → ¬ C.IsLocalMin φ i hi := by
                intro i hi hi0 hij hlm
                have hlt := hlm.1
                dsimp [prevIdx] at hlt
                simp only [show i ≠ 0 by omega, ↓reduceIte] at hlt
                have h1 : C.edgeLabel φ (i - 1) (by omega) = φ.val (P₁.verts[i - 1]'(by omega)) (P₁.verts[i]'(by omega)) := by
                  dsimp [SimpleCycle.edgeLabel, C, nextIdx]
                  simp only [show i - 1 + 1 < Cverts.length by rw [hC_len]; omega, ↓reduceIte]
                  have hgl : Cverts[i - 1]'(by omega) = P₁.verts[i - 1]'(by omega) := by
                    rw [List.getElem_append_left (by rw [hq1_len]; omega), hq1_get _ _]
                  have hgr : Cverts[i - 1 + 1]'(by rw [hC_len]; omega) = P₁.verts[i]'(by omega) := by
                    rw [List.getElem_append_left (by rw [hq1_len]; omega), hq1_get _ _]
                    exact getElem_congr_idx _ _ (by omega)
                  rw [hgl, hgr]
                have h2 : C.edgeLabel φ i hi = φ.val (P₁.verts[i]'(by omega)) (P₁.verts[i + 1]'(by omega)) := by
                  dsimp [SimpleCycle.edgeLabel, C, nextIdx]
                  simp only [show i + 1 < Cverts.length by rw [hC_len]; omega, ↓reduceIte]
                  have hgl : Cverts[i]'(by omega) = P₁.verts[i]'(by omega) := by
                    rw [List.getElem_append_left (by rw [hq1_len]; omega), hq1_get _ _]
                  have hgr : Cverts[i + 1]'(by rw [hC_len]; omega) = P₁.verts[i + 1]'(by omega) := by
                    rw [List.getElem_append_left (by rw [hq1_len]; omega), hq1_get _ _]
                  rw [hgl, hgr]
                rw [h1, h2] at hlt
                have hinc1 := isIncChain_get P₁.incChain (i - 1) (by omega)
                have he1 : P₁.verts[i - 1 + 1]'(by omega) = P₁.verts[i]'(by omega) := getElem_congr_idx _ _ (by omega)
                have he2 : P₁.verts[i - 1 + 2]'(by omega) = P₁.verts[i + 1]'(by omega) := getElem_congr_idx _ _ (by omega)
                rw [he1, he2] at hinc1
                omega
              have hnot_q2 : ∀ i (hi : i < C.verts.length), j ≤ i → i + 1 < j + k → ¬ C.IsLocalMin φ i hi := by
                intro i hi hij hik hlm
                have hlt := hlm.2
                have hnx_eq : nextIdx C.verts.length i = i + 1 := by
                  dsimp [nextIdx, C]; simp only [show i + 1 < Cverts.length by rw [hC_len]; exact hik, ↓reduceIte]
                have hget_c : ∀ p (hp : j ≤ p) (hplt : p < j + k),
                    Cverts[p]'(by rw [hC_len]; exact hplt) = P₂.verts[j + k - p]'(by omega) := by
                  intro p hp hplt
                  by_cases hpj : p = j
                  · rw [List.getElem_append_left (by rw [hq1_len]; omega), hq1_get p (by rw [hq1_len]; omega)]
                    exact (getElem_congr_idx _ _ hpj).trans (hk_get.symm.trans (getElem_congr_idx _ _ (by omega)))
                  · rw [List.getElem_append_right (by rw [hq1_len]; omega),
                        hq2_get (p - q1.length) (by rw [hq1_len, hq2_len]; omega)]
                    exact getElem_congr_idx _ _ (by rw [hq1_len]; omega)
                have h1 : C.edgeLabel φ i hi =
                    φ.val (P₂.verts[j + k - i - 1]'(by omega)) (P₂.verts[j + k - i]'(by omega)) := by
                  dsimp [SimpleCycle.edgeLabel, C, nextIdx]
                  simp only [show i + 1 < Cverts.length by rw [hC_len]; exact hik, ↓reduceIte]
                  rw [hget_c i hij (by omega), hget_c (i + 1) (by omega) hik, φ.symm]
                  rw [getElem_congr_idx _ _ (by omega : j + k - (i + 1) = j + k - i - 1)]
                have h2 : C.edgeLabel φ (nextIdx C.verts.length i) (nextIdx_lt (by rw [hC_len]; omega)) =
                    φ.val (P₂.verts[j + k - i - 2]'(by omega)) (P₂.verts[j + k - i - 1]'(by omega)) := by
                  rw [C.edgeLabel_congr φ _ (by rw [hC_len]; exact hik) hnx_eq]
                  dsimp [SimpleCycle.edgeLabel, C, nextIdx]
                  by_cases hi2_last : i + 2 < j + k
                  · simp only [show i + 1 + 1 < Cverts.length by rw [hC_len]; omega, ↓reduceIte]
                    rw [hget_c (i + 1) (by omega) hik, hget_c (i + 2) (by omega) hi2_last, φ.symm]
                    congr 2 <;> omega
                  · simp only [show ¬(i + 1 + 1 < Cverts.length) by rw [hC_len]; omega, ↓reduceIte]
                    rw [hget_c (i + 1) (by omega) hik]
                    have h0_u : Cverts[0]'(by rw [hC_len]; omega) = P₂.verts[0]'(by omega) := by
                      rw [List.getElem_append_left (by rw [hq1_len]; omega), hq1_get 0 (by rw [hq1_len]; omega)]
                      simp [hL1, hL2]
                    rw [h0_u, φ.symm]
                    congr 2 <;> omega
                rw [h1, h2] at hlt
                have hinc2 := isIncChain_get P₂.incChain (j + k - i - 2) (by omega)
                have he1 : P₂.verts[j + k - i - 2 + 1]'(by omega) = P₂.verts[j + k - i - 1]'(by omega) :=
                  getElem_congr_idx _ _ (by omega)
                have he2 : P₂.verts[j + k - i - 2 + 2]'(by omega) = P₂.verts[j + k - i]'(by omega) :=
                  getElem_congr_idx _ _ (by omega)
                rw [he1, he2] at hinc2
                omega
              have hmem_set : ∀ i (hi : i < C.verts.length), C.IsLocalMin φ i hi →
                  i = 0 ∨ i = C.verts.length - 1 := by
                intro i hi hlm
                by_cases hi0 : i = 0
                · left; exact hi0
                · by_cases hi_last : i = C.verts.length - 1
                  · right; exact hi_last
                  · exfalso
                    by_cases hij : i < j
                    · exact hnot_q1 i hi (by omega) hij hlm
                    · exact hnot_q2 i hi (by omega) (by rw [hC_len] at hi hi_last; omega) hlm
              rcases hmem_set i1 hi1 hmin1 with h1_0 | h1_last <;>
                rcases hmem_set i2 hi2 hmin2 with h2_0 | h2_last
              · exact hne_i (h1_0.trans h2_0.symm)
              · subst h1_0 h2_last
                have ha := hmin1.1
                have hb := hmin2.2
                dsimp [prevIdx, nextIdx] at ha hb
                simp only [↓reduceIte, show ¬(C.verts.length - 1 + 1 < C.verts.length) by omega] at ha hb
                omega
              · subst h1_last h2_0
                have ha := hmin1.2
                have hb := hmin2.1
                dsimp [prevIdx, nextIdx] at ha hb
                simp only [↓reduceIte, show ¬(C.verts.length - 1 + 1 < C.verts.length) by omega] at ha hb
                omega
              · exact hne_i (h1_last.trans h2_last.symm)

end Problem14
