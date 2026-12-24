/-
TreeDecomp.lean: Standalone Lean 4.36 formalization of trees (`Connected` + `Acyclic`),
walk reduction and uniqueness, leaf existence, vertex and edge decompositions,
and exact independence-number bounds (`alpha_le_at_vertex`, `alpha_le_at_edge`).
Zero sorry, zero native_decide, standard axioms only.
-/

import Graph

namespace Problem13

open SimpleGraph

/-! ## Non-Backtracking Walks, Reduction, and Acyclicity -/

namespace Walk

/-- Second vertex of a non-empty walk, if any. -/
def second? {n : Nat} {G : SimpleGraph n} : {u v : Fin n} → Walk G u v → Option (Fin n)
  | _, _, .nil _ => none
  | _, _, .cons (v := x) _ _ => some x

/-- Penultimate vertex of a non-empty walk, if any. -/
def penult? {n : Nat} {G : SimpleGraph n} : {u v : Fin n} → Walk G u v → Option (Fin n)
  | _, _, .nil _ => none
  | u, _, .cons _ (.nil _) => some u
  | _, _, .cons _ (.cons h2 q) => (Walk.cons h2 q).penult?

@[simp] theorem penult?_cons_nil {n : Nat} {G : SimpleGraph n} {u v : Fin n} (h : G.adj u v) :
    (Walk.cons h (.nil v)).penult? = some u := rfl

@[simp] theorem penult?_cons_cons {n : Nat} {G : SimpleGraph n} {u v w z : Fin n}
    (h1 : G.adj u v) (h2 : G.adj v w) (q : Walk G w z) :
    (Walk.cons h1 (.cons h2 q)).penult? = (Walk.cons h2 q).penult? := rfl

/-- A walk is non-backtracking if no two consecutive steps reverse each other. -/
inductive NoBacktrack {n : Nat} {G : SimpleGraph n} : {u v : Fin n} → Walk G u v → Prop where
  | nil (u : Fin n) : NoBacktrack (.nil u)
  | single {u v : Fin n} (h : G.adj u v) : NoBacktrack (.cons h (.nil v))
  | step {u v w z : Fin n} (h1 : G.adj u v) (h2 : G.adj v w) (p : Walk G w z) :
      u ≠ w → NoBacktrack (.cons h2 p) → NoBacktrack (.cons h1 (.cons h2 p))

theorem NoBacktrack.tail {n : Nat} {G : SimpleGraph n} {u x v : Fin n}
    {h : G.adj u x} {p : Walk G x v} (hnb : (Walk.cons h p).NoBacktrack) :
    p.NoBacktrack := by
  cases hnb with
  | single => exact NoBacktrack.nil x
  | step _ _ _ _ hp => exact hp

theorem NoBacktrack.head_ne_second {n : Nat} {G : SimpleGraph n} {u x v : Fin n}
    {h : G.adj u x} {p : Walk G x v} (hnb : (Walk.cons h p).NoBacktrack)
    {w : Fin n} (hs : p.second? = some w) : u ≠ w := by
  cases hnb with
  | single => simp [second?] at hs
  | step _ _ _ hne _ =>
    simp [second?] at hs
    subst hs
    exact hne

theorem NoBacktrack.of_cons {n : Nat} {G : SimpleGraph n} {u x v : Fin n}
    {h : G.adj u x} {p : Walk G x v} (hp : p.NoBacktrack)
    (hsec : ∀ w, p.second? = some w → u ≠ w) : (Walk.cons h p).NoBacktrack := by
  cases p with
  | nil => exact NoBacktrack.single h
  | @cons _ w _ h2 q =>
    exact NoBacktrack.step h h2 q (hsec w rfl) hp

theorem penult?_some_mem {n : Nat} {G : SimpleGraph n} :
    {u v : Fin n} → (p : Walk G u v) → {a : Fin n} → p.penult? = some a → a ∈ p.toList
  | _, _, .nil _, _, h => by simp [penult?] at h
  | u, _, .cons _ (.nil _), a, h => by
    simp [penult?] at h
    subst h
    simp [toList]
  | _, _, .cons _ (.cons h2 q), a, h => by
    rw [penult?_cons_cons] at h
    exact List.mem_cons_of_mem _ (penult?_some_mem (Walk.cons h2 q) h)

theorem penult?_append_of_cons {n : Nat} {G : SimpleGraph n} {u v x z : Fin n}
    (p : Walk G u v) (h : G.adj v x) (q : Walk G x z) :
    (p.append (Walk.cons h q)).penult? = (Walk.cons h q).penult? := by
  induction p with
  | nil _ => rfl
  | @cons a b _ hab r ih =>
    cases r with
    | nil _ => rfl
    | @cons _ c _ hbc r' =>
      change (Walk.cons hab ((Walk.cons hbc r').append (Walk.cons h q))).penult? =
        (Walk.cons h q).penult?
      have hne : ((Walk.cons hbc r').append (Walk.cons h q)) =
          Walk.cons hbc (r'.append (Walk.cons h q)) := rfl
      rw [hne, penult?_cons_cons]
      exact ih h

theorem NoBacktrack.append {n : Nat} {G : SimpleGraph n} {u v z : Fin n} :
    {p : Walk G u v} → {q : Walk G v z} →
    p.NoBacktrack → q.NoBacktrack →
    (∀ a b, p.penult? = some a → q.second? = some b → a ≠ b) →
    (p.append q).NoBacktrack
  | .nil _, _, _, hq, _ => hq
  | .cons hab (.nil _), q, _, hq, hjunc =>
    NoBacktrack.of_cons hq (fun w hw => hjunc _ w rfl hw)
  | .cons hab (.cons hbc r'), q, hp, hq, hjunc =>
    NoBacktrack.step hab hbc (r'.append q) (hp.head_ne_second rfl)
      (NoBacktrack.append hp.tail hq
        (fun x y hx hy => hjunc x y (by rw [penult?_cons_cons]; exact hx) hy))

theorem penult?_reverse_eq_second? {n : Nat} {G : SimpleGraph n} :
    {u v : Fin n} → (p : Walk G u v) → p.reverse.penult? = p.second?
  | _, _, .nil _ => rfl
  | _, _, .cons _ (.nil _) => rfl
  | _, _, .cons h (.cons h2 q) => by
    change ((Walk.cons h2 q).reverse.append (Walk.cons (G.symm h) (.nil _))).penult? = _
    rw [penult?_append_of_cons (Walk.cons h2 q).reverse (G.symm h) (.nil _)]
    rfl

theorem second?_reverse_eq_penult? {n : Nat} {G : SimpleGraph n} :
    {u v : Fin n} → (p : Walk G u v) → p.reverse.second? = p.penult?
  | _, _, .nil _ => rfl
  | _, _, .cons _ (.nil _) => rfl
  | _, _, .cons h (.cons h2 q) => by
    let p := Walk.cons h2 q
    have ih := second?_reverse_eq_penult? p
    change (p.reverse.append (Walk.cons (G.symm h) (.nil _))).second? = p.penult?
    cases hrev : p.reverse with
    | nil =>
      exfalso
      have hlen := p.length_reverse
      rw [hrev] at hlen
      simp [p, length] at hlen
    | cons h' r =>
      rw [hrev] at ih
      simpa [append, second?] using ih

theorem NoBacktrack.reverse {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    {p : Walk G u v} (hp : p.NoBacktrack) : p.reverse.NoBacktrack := by
  induction hp with
  | nil u => exact NoBacktrack.nil u
  | single h => exact NoBacktrack.single (G.symm h)
  | @step a b c _ hab hbc q hne _ ih =>
    change ((Walk.cons hbc q).reverse.append (Walk.cons (G.symm hab) (.nil a))).NoBacktrack
    apply NoBacktrack.append ih (NoBacktrack.single (G.symm hab))
    intro x y hx hy
    simp [second?] at hy
    subst hy
    rw [penult?_reverse_eq_second?] at hx
    simp [second?] at hx
    subst hx
    exact hne.symm

/-- Prepend an edge to a non-backtracking walk, cancelling an immediate reversal. -/
def consNB {n : Nat} {G : SimpleGraph n} {u v w : Fin n}
    (h : G.adj u v) : Walk G v w → Walk G u w
  | .nil _ => .cons h (.nil v)
  | .cons (v := x) h2 q =>
    if hux : x = u then hux ▸ q else .cons h (.cons h2 q)

theorem consNB_noBacktrack {n : Nat} {G : SimpleGraph n} {u v w : Fin n}
    (h : G.adj u v) (p : Walk G v w) (hp : p.NoBacktrack) :
    (consNB h p).NoBacktrack := by
  cases p with
  | nil => exact NoBacktrack.single h
  | @cons _ x _ h2 q =>
    dsimp [consNB]
    split
    · next hux =>
      subst hux
      exact hp.tail
    · next hux =>
      exact NoBacktrack.step h h2 q (fun heq => hux heq.symm) hp

/-- Reduce any walk to a non-backtracking walk between the same endpoints. -/
def reduce {n : Nat} {G : SimpleGraph n} : {u v : Fin n} → Walk G u v → Walk G u v
  | _, _, .nil u => .nil u
  | _, _, .cons h p => consNB h p.reduce

theorem reduce_noBacktrack {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (p : Walk G u v) : p.reduce.NoBacktrack := by
  induction p with
  | nil u => exact NoBacktrack.nil u
  | cons h p ih => exact consNB_noBacktrack h p.reduce ih

/-- Lift a walk along a graph embedding. -/
def mapEmb {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) : {a b : Fin m} → Walk H a b → Walk G (e.toFun a) (e.toFun b)
  | _, _, .nil a => .nil (e.toFun a)
  | _, _, .cons h p => .cons (e.map_adj.mp h) (mapEmb e p)

theorem mapEmb_length {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) {a b : Fin m} (p : Walk H a b) :
    (mapEmb e p).length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ ih => simp [mapEmb, length, ih]

theorem mapEmb_noBacktrack {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) {a b : Fin m} {p : Walk H a b} (hp : p.NoBacktrack) :
    (mapEmb e p).NoBacktrack := by
  induction hp with
  | nil x => exact NoBacktrack.nil (e.toFun x)
  | single h => exact NoBacktrack.single (e.map_adj.mp h)
  | step h1 h2 q hne _ ih =>
    exact NoBacktrack.step (e.map_adj.mp h1) (e.map_adj.mp h2) (mapEmb e q)
      (fun heq => hne (e.inj heq)) ih

end Walk

namespace WalkOn

def consNB {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool} {u v w : Fin n}
    (hu : U u = true) (h : G.adj u v) : WalkOn G U v w → WalkOn G U u w
  | .nil hv => .cons hu h (.nil hv)
  | .cons (v := x) _ h2 q =>
    if hux : x = u then hux ▸ q else .cons hu h (.cons ‹_› h2 q)

def reduce {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool} :
    {u v : Fin n} → WalkOn G U u v → WalkOn G U u v
  | _, _, .nil hu => .nil hu
  | _, _, .cons hu h p => consNB hu h p.reduce

theorem consNB_noBacktrack {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool}
    {u v w : Fin n} (hu : U u = true) (h : G.adj u v) (p : WalkOn G U v w)
    (hp : p.toWalk.NoBacktrack) : (consNB hu h p).toWalk.NoBacktrack := by
  cases p with
  | nil _ => exact Walk.NoBacktrack.single h
  | @cons _ x _ hv h2 q =>
    dsimp [consNB]
    split
    · next hux =>
      subst hux
      exact hp.tail
    · next hux =>
      exact Walk.NoBacktrack.step h h2 q.toWalk (fun heq => hux heq.symm) hp

theorem reduce_noBacktrack {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool}
    {u v : Fin n} (p : WalkOn G U u v) : p.reduce.toWalk.NoBacktrack := by
  induction p with
  | nil hu => exact Walk.NoBacktrack.nil _
  | cons hu h p ih => exact consNB_noBacktrack hu h p.reduce ih

theorem toWalk_append {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool}
    {u v w : Fin n} (p : WalkOn G U u v) (q : WalkOn G U v w) :
    (p.append q).toWalk = p.toWalk.append q.toWalk := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ ih => simp [append, toWalk, Walk.append, ih]

theorem mem_of_walkOn_toList {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool}
    {u v : Fin n} (p : WalkOn G U u v) :
    ∀ x ∈ p.toWalk.toList, U x = true := by
  induction p with
  | nil hu =>
    intro x hx
    simp [toWalk, Walk.toList] at hx
    subst hx
    exact hu
  | cons hu _ _ ih =>
    intro x hx
    simp [toWalk, Walk.toList] at hx
    rcases hx with rfl | hrest
    · exact hu
    · exact ih x hrest

def ofWalk {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool} :
    {u v : Fin n} → (p : Walk G u v) → (∀ x ∈ p.toList, U x = true) → WalkOn G U u v
  | u, _, .nil _, h => .nil (h u (by simp [Walk.toList]))
  | u, _, .cons hadj p, h =>
    .cons (h u (by simp [Walk.toList])) hadj
      (ofWalk p (fun x hx => h x (by simp [Walk.toList, hx])))

end WalkOn

/-- `G` is acyclic if every non-backtracking closed walk has length 0. -/
def Acyclic {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ {u : Fin n} (w : Walk G u u), w.NoBacktrack → w.length = 0

/-- A finite simple graph is a tree if it is connected and acyclic. -/
structure IsTree {n : Nat} (G : SimpleGraph n) : Prop where
  connected : Connected G
  acyclic : Acyclic G

/-! ## Walk Prefixes, Simple Paths, and Uniqueness in Trees -/

private def walkPrefix {n : Nat} {G : SimpleGraph n} {z : Fin n} :
    {u v : Fin n} → (p : Walk G u v) → p.NoBacktrack → z ∈ p.toList →
      Σ' (q : Walk G u z), q.NoBacktrack ∧
        (∀ w ∈ q.toList, w ∈ p.toList) ∧
        (∀ x, q.second? = some x → p.second? = some x)
  | u, _, .nil _, _, hz =>
    have hzu : u = z := by
      simp [Walk.toList] at hz
      exact hz.symm
    ⟨hzu ▸ Walk.nil u, by subst hzu; exact Walk.NoBacktrack.nil u,
      fun w hw => by
        subst hzu
        simpa [Walk.toList] using hw,
      fun _ hs => by
        subst hzu
        simp [Walk.second?] at hs⟩
  | u, _, .cons (v := y) huv p, hnb, hz =>
    if huz : u = z then
      ⟨huz ▸ Walk.nil u, by subst huz; exact Walk.NoBacktrack.nil u,
        fun w hw => by
          subst huz
          simp [Walk.toList] at hw ⊢
          exact Or.inl hw,
        fun x hs => by
          subst huz
          simp [Walk.second?] at hs⟩
    else
      have hz' : z ∈ p.toList := by
        simp [Walk.toList] at hz
        rcases hz with rfl | hpz
        · exact absurd rfl huz
        · exact hpz
      let res := walkPrefix p hnb.tail hz'
      let q := Walk.cons huv res.1
      have hq_nb : q.NoBacktrack :=
        Walk.NoBacktrack.of_cons res.2.1 (fun w hw => hnb.head_ne_second (res.2.2.2 w hw))
      ⟨q, hq_nb, fun w hw => by
        simp [q, Walk.toList] at hw ⊢
        rcases hw with rfl | hwr
        · exact Or.inl rfl
        · exact Or.inr (res.2.2.1 w hwr),
        fun x hs => by
          simp [q, Walk.second?] at hs
          subst hs
          rfl⟩

private def walkPrefixFirstIn {n : Nat} {G : SimpleGraph n} (L : List (Fin n)) :
    {u v : Fin n} → (p : Walk G u v) → p.NoBacktrack → v ∈ L →
      Σ (z : Fin n), Σ' (q : Walk G u z), q.NoBacktrack ∧ z ∈ L ∧
        (∀ w ∈ q.toList, w ∈ p.toList) ∧
        (∀ x, q.second? = some x → p.second? = some x) ∧
        (∀ a, q.penult? = some a → a ∉ L)
  | u, _, .nil _, _, hv =>
    ⟨u, Walk.nil u, Walk.NoBacktrack.nil u, hv, fun _ hw => hw,
      fun _ hs => by simp [Walk.second?] at hs,
      fun _ hp => by simp [Walk.penult?] at hp⟩
  | u, _, .cons huv p, hnb, hv =>
    if huL : u ∈ L then
      ⟨u, Walk.nil u, Walk.NoBacktrack.nil u, huL, fun w hw => by
        simp [Walk.toList] at hw ⊢; exact Or.inl hw,
        fun _ hs => by simp [Walk.second?] at hs,
        fun _ hp => by simp [Walk.penult?] at hp⟩
    else
      let ⟨z, q', hq'nb, hzL, hq'mem, hq'sec, hq'pen⟩ :=
        walkPrefixFirstIn L p hnb.tail hv
      let q := Walk.cons huv q'
      have hq_nb : q.NoBacktrack :=
        Walk.NoBacktrack.of_cons hq'nb (fun w hw => hnb.head_ne_second (hq'sec w hw))
      ⟨z, q, hq_nb, hzL,
        fun w hw => by
          simp [q, Walk.toList] at hw ⊢
          rcases hw with rfl | hw'
          · exact Or.inl rfl
          · exact Or.inr (hq'mem w hw'),
        fun x hs => by
          simp [q, Walk.second?] at hs
          subst hs
          rfl,
        fun a hp => by
          cases hq' : q' with
          | nil =>
            simp [q, hq'] at hp
            subst hp
            exact huL
          | cons h2 r =>
            dsimp [q] at hp
            rw [hq'] at hp
            rw [Walk.penult?_cons_cons, ← hq'] at hp
            exact hq'pen a hp⟩

theorem NoBacktrack.nodup_toList {n : Nat} {G : SimpleGraph n} (hacyc : Acyclic G) :
    {u v : Fin n} → (p : Walk G u v) → p.NoBacktrack → p.toList.Nodup
  | _, _, .nil _, _ => by simp [Walk.toList]
  | _, _, .cons huv p, hnb => by
    simp only [Walk.toList, List.nodup_cons]
    refine ⟨?_, NoBacktrack.nodup_toList hacyc p hnb.tail⟩
    intro humem
    let ⟨q, hqnb, _, hqsec⟩ := walkPrefix p hnb.tail humem
    have hnb_loop : (Walk.cons huv q).NoBacktrack :=
      Walk.NoBacktrack.of_cons hqnb (fun w hw => hnb.head_ne_second (hqsec w hw))
    have hlen := hacyc (Walk.cons huv q) hnb_loop
    simp [Walk.length] at hlen

private theorem walk_nil_eq_of_acyclic {n : Nat} {G : SimpleGraph n} (hacyc : Acyclic G)
    {u : Fin n} (p : Walk G u u) (hp : p.NoBacktrack) : p = .nil u := by
  cases p with
  | nil => rfl
  | cons h q =>
    have hlen := hacyc (Walk.cons h q) hp
    simp [Walk.length] at hlen

theorem NoBacktrack.unique {n : Nat} {G : SimpleGraph n} (hacyc : Acyclic G) :
    {u v : Fin n} → (w₁ w₂ : Walk G u v) →
      w₁.NoBacktrack → w₂.NoBacktrack → w₁ = w₂
  | u, _, .nil _, w₂, _, h2 => (walk_nil_eq_of_acyclic hacyc w₂ h2).symm
  | u, v, .cons (v := x₁) h₁ p₁, w₂, h1, h2 => by
    cases w₂ with
    | nil =>
      have hlen := hacyc (Walk.cons h₁ p₁) h1
      simp [Walk.length] at hlen
    | @cons _ x₂ _ h₂ p₂ =>
      by_cases hx : x₁ = x₂
      · subst hx
        have hp := NoBacktrack.unique hacyc p₁ p₂ h1.tail h2.tail
        subst hp
        rfl
      · exfalso
        have hnd1 : (Walk.cons h₁ p₁).toList.Nodup :=
          NoBacktrack.nodup_toList hacyc (Walk.cons h₁ p₁) h1
        have hnd2 : (Walk.cons h₂ p₂).toList.Nodup :=
          NoBacktrack.nodup_toList hacyc (Walk.cons h₂ p₂) h2
        have hu1 : u ∉ p₁.toList := (List.nodup_cons.mp hnd1).1
        have hu2 : u ∉ p₂.toList := (List.nodup_cons.mp hnd2).1
        have hv2 : v ∈ p₂.toList := p₂.last_mem_toList
        let ⟨z, q₁', hq₁'nb, hz2, hq₁'mem, hq₁'sec, hq₁'pen⟩ :=
          walkPrefixFirstIn p₂.toList p₁ h1.tail hv2
        let q₁ := Walk.cons h₁ q₁'
        have hq₁_nb : q₁.NoBacktrack :=
          Walk.NoBacktrack.of_cons hq₁'nb (fun w hw => h1.head_ne_second (hq₁'sec w hw))
        let ⟨q₂', hq₂'nb, hq₂'mem, hq₂'sec⟩ :=
          walkPrefix p₂ h2.tail hz2
        let q₂ := Walk.cons h₂ q₂'
        have hq₂_nb : q₂.NoBacktrack :=
          Walk.NoBacktrack.of_cons hq₂'nb (fun w hw => h2.head_ne_second (hq₂'sec w hw))
        have hq₁_pen_mem : ∀ a, q₁'.penult? = some a → a ∈ p₁.toList := fun a ha =>
          hq₁'mem a (Walk.penult?_some_mem q₁' ha)
        have hq₂_pen_mem : ∀ a, q₂'.penult? = some a → a ∈ p₂.toList := fun a ha =>
          hq₂'mem a (Walk.penult?_some_mem q₂' ha)
        have hnb_loop : (q₁.append q₂.reverse).NoBacktrack := by
          apply Walk.NoBacktrack.append hq₁_nb hq₂_nb.reverse
          intro a₁ a₂ ha₁ ha₂
          rw [Walk.second?_reverse_eq_penult?] at ha₂
          cases hq1c : q₁' with
          | nil =>
            cases hq2c : q₂' with
            | nil =>
              exact absurd rfl hx
            | cons h2q r2 =>
              dsimp [q₁] at ha₁
              rw [hq1c] at ha₁
              simp [Walk.penult?] at ha₁
              subst ha₁
              dsimp [q₂] at ha₂
              rw [hq2c] at ha₂
              rw [Walk.penult?_cons_cons, ← hq2c] at ha₂
              have ha₂_in := hq₂_pen_mem a₂ ha₂
              exact fun heq => hu2 (heq ▸ ha₂_in)
          | cons h1q r1 =>
            dsimp [q₁] at ha₁
            rw [hq1c] at ha₁
            rw [Walk.penult?_cons_cons, ← hq1c] at ha₁
            have ha₁_not := hq₁'pen a₁ ha₁
            have ha₁_in := hq₁_pen_mem a₁ ha₁
            cases hq2c : q₂' with
            | nil =>
              dsimp [q₂] at ha₂
              rw [hq2c] at ha₂
              simp [Walk.penult?] at ha₂
              subst ha₂
              exact fun heq => hu1 (heq ▸ ha₁_in)
            | cons h2q r2 =>
              dsimp [q₂] at ha₂
              rw [hq2c] at ha₂
              rw [Walk.penult?_cons_cons, ← hq2c] at ha₂
              have ha₂_in := hq₂_pen_mem a₂ ha₂
              exact fun heq => ha₁_not (heq ▸ ha₂_in)
        have hlen := hacyc (q₁.append q₂.reverse) hnb_loop
        rw [Walk.length_append, Walk.length_reverse] at hlen
        simp [q₁, q₂, Walk.length] at hlen

/-- Canonical unique non-backtracking walk between `u` and `v` in a tree. -/
noncomputable def treePath {n : Nat} {G : SimpleGraph n} (hT : IsTree G) (u v : Fin n) :
    Walk G u v :=
  (Classical.choice (hT.connected u v)).reduce

theorem treePath_noBacktrack {n : Nat} {G : SimpleGraph n} (hT : IsTree G) (u v : Fin n) :
    (treePath hT u v).NoBacktrack :=
  Walk.reduce_noBacktrack _

theorem treePath_eq_of_noBacktrack {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (w : Walk G u v) (hw : w.NoBacktrack) :
    w = treePath hT u v :=
  NoBacktrack.unique hT.acyclic w (treePath hT u v) hw (treePath_noBacktrack hT u v)

/-! ## Leaf Existence in Trees -/

private theorem walk_penult_of_length_pos {n : Nat} {G : SimpleGraph n} :
    {u v : Fin n} → (p : Walk G u v) → 1 ≤ p.length →
      ∃ x : Fin n, G.adj x v ∧ p.penult? = some x
  | _, _, .nil _, h => by simp [Walk.length] at h
  | u, _, .cons h (.nil _), _ => ⟨u, h, rfl⟩
  | _, _, .cons h1 (.cons h2 q), _ => by
    obtain ⟨x, hx, hpen⟩ := walk_penult_of_length_pos (Walk.cons h2 q) (by simp [Walk.length])
    exact ⟨x, hx, by rw [Walk.penult?_cons_cons]; exact hpen⟩

theorem IsTree.exists_leaf_ne {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (hn : 2 ≤ n) (r : Fin n) :
    ∃ v : Fin n, v ≠ r ∧ G.deg v = 1 := by
  let dist : Fin n → Nat := fun v => (treePath hT r v).length
  let maxD : Nat := ((List.finRange n).map dist).foldl max 0
  have hmax_le : ∀ w : Fin n, dist w ≤ maxD := by
    intro w
    suffices ∀ (l : List (Fin n)) (init : Nat),
        (∀ x ∈ l, dist x ≤ (l.map dist).foldl max init) ∧
        init ≤ (l.map dist).foldl max init by
      exact (this (List.finRange n) 0).1 w (List.mem_finRange w)
    intro l
    induction l with
    | nil => intro init; exact ⟨fun _ hx => by simp at hx, Nat.le_refl _⟩
    | cons a t ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons]
      have ⟨ih1, ih2⟩ := ih (max init (dist a))
      refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hx with rfl | ht
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 x ht
  have hex_max : ∃ v : Fin n, dist v = maxD := by
    have hcases : ∀ (l : List (Fin n)) (init : Nat),
        (l.map dist).foldl max init = init ∨
        ∃ v ∈ l, dist v = (l.map dist).foldl max init := by
      intro l
      induction l with
      | nil => intro init; exact Or.inl rfl
      | cons a t ih =>
        intro init
        simp only [List.map_cons, List.foldl_cons]
        rcases ih (max init (dist a)) with heq | ⟨v, hv, hdv⟩
        · by_cases hle : init ≤ dist a
          · have hm : max init (dist a) = dist a := Nat.max_eq_right hle
            rw [hm] at heq; rw [hm]
            exact Or.inr ⟨a, List.mem_cons_self, heq.symm⟩
          · have hm : max init (dist a) = init := Nat.max_eq_left (Nat.le_of_not_ge hle)
            rw [hm] at heq; rw [hm]
            exact Or.inl heq
        · exact Or.inr ⟨v, List.mem_cons_of_mem a hv, hdv⟩
    rcases hcases (List.finRange n) 0 with h0 | ⟨v, _, hv⟩
    · have hle : dist r ≤ 0 := by
        have hm := hmax_le r
        dsimp [maxD] at hm
        rw [h0] at hm
        exact hm
      refine ⟨r, ?_⟩
      change dist r = ((List.finRange n).map dist).foldl max 0
      rw [h0]
      exact Nat.eq_zero_of_le_zero hle
    · exact ⟨v, hv⟩
  obtain ⟨v, hvmax⟩ := hex_max
  have hne_exists : ∃ w : Fin n, w ≠ r := by
    by_cases hr0 : r.val = 0
    · refine ⟨⟨1, by omega⟩, fun heq => ?_⟩
      have hv := congrArg Fin.val heq
      simp [hr0] at hv
    · refine ⟨⟨0, by omega⟩, fun heq => ?_⟩
      have hv := congrArg Fin.val heq
      simp at hv
      exact hr0 hv.symm
  obtain ⟨w₀, hw₀⟩ := hne_exists
  have hw₀_pos : 1 ≤ dist w₀ := by
    cases hpath : treePath hT r w₀ with
    | nil => exact absurd rfl hw₀
    | cons _ _ => simp [dist, hpath]
  have hv_pos : 1 ≤ dist v := by
    have := hmax_le w₀
    omega
  have hv_ne_r : v ≠ r := by
    intro heq
    subst heq
    have := hT.acyclic (treePath hT v v) (treePath_noBacktrack hT v v)
    dsimp [dist] at hv_pos
    omega
  obtain ⟨p, hpv, hpen⟩ := walk_penult_of_length_pos (treePath hT r v) hv_pos
  refine ⟨v, hv_ne_r, (G.deg_eq_one_iff v).mpr ⟨p, G.symm hpv, ?_⟩⟩
  intro y hvy
  by_cases hyp : y = p
  · exact hyp
  · exfalso
    let q : Walk G r y := (treePath hT r v).append (.cons hvy (.nil y))
    have hq_nb : q.NoBacktrack := by
      apply Walk.NoBacktrack.append (treePath_noBacktrack hT r v) (Walk.NoBacktrack.single hvy)
      intro a b ha hb
      rw [hpen] at ha
      simp [Walk.second?] at hb
      injection ha with ha'
      subst ha' hb
      exact fun heq => hyp heq.symm
    have hq_eq := treePath_eq_of_noBacktrack hT q hq_nb
    have hlen : dist y = dist v + 1 := by
      dsimp [dist]
      rw [← hq_eq]
      simp [q, Walk.length_append, Walk.length]
    have := hmax_le y
    omega

theorem IsTree.exists_leaf {n : Nat} {G : SimpleGraph n} (hT : IsTree G) (hn : 2 ≤ n) :
    ∃ v : Fin n, G.deg v = 1 := by
  obtain ⟨v, _, hdeg⟩ := hT.exists_leaf_ne hn ⟨0, by omega⟩
  exact ⟨v, hdeg⟩

/-! ## Vertex Removal Component Decomposition -/

/-- The connected component of `G - r` containing neighbor `c` of `r`. -/
noncomputable def comp {n : Nat} (G : SimpleGraph n) (r c v : Fin n) : Bool :=
  @decide (Nonempty (WalkOn G (fun x => decide (x ≠ r)) c v)) (Classical.propDecidable _)

theorem comp_iff {n : Nat} (G : SimpleGraph n) (r c v : Fin n) :
    comp G r c v = true ↔ Nonempty (WalkOn G (fun x => decide (x ≠ r)) c v) := by
  dsimp [comp]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem comp_r_false {n : Nat} (G : SimpleGraph n) (r c : Fin n) :
    comp G r c r = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [comp_iff] at h
  obtain ⟨w⟩ := h
  have hend := w.end_mem
  simp at hend

theorem comp_ne_r {n : Nat} {G : SimpleGraph n} {r c v : Fin n}
    (h : comp G r c v = true) : v ≠ r := by
  intro heq
  subst heq
  rw [comp_r_false] at h
  exact Bool.noConfusion h

theorem comp_self {n : Nat} {G : SimpleGraph n} {r c : Fin n} (hrc : G.adj r c) :
    comp G r c c = true := by
  rw [comp_iff]
  have hne : c ≠ r := (G.ne_of_adj hrc).symm
  exact ⟨WalkOn.nil (by simp [hne])⟩

theorem comp_walkOn_mem {n : Nat} {G : SimpleGraph n} {r c u v : Fin n}
    (hu : comp G r c u = true) (w : WalkOn G (fun x => decide (x ≠ r)) u v) :
    comp G r c v = true := by
  rw [comp_iff] at hu ⊢
  obtain ⟨w0⟩ := hu
  exact ⟨w0.append w⟩

theorem comp_unique {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r c₁ c₂ x : Fin n} (hrc₁ : G.adj r c₁) (hrc₂ : G.adj r c₂)
    (h1 : comp G r c₁ x = true) (h2 : comp G r c₂ x = true) :
    c₁ = c₂ := by
  by_cases hcc : c₁ = c₂
  · exact hcc
  · exfalso
    obtain ⟨w₁⟩ := (comp_iff G r c₁ x).mp h1
    obtain ⟨w₂⟩ := (comp_iff G r c₂ x).mp h2
    let w := (w₁.append w₂.reverse).reduce
    have hw_nb : w.toWalk.NoBacktrack := WalkOn.reduce_noBacktrack (w₁.append w₂.reverse)
    have hno_r : ∀ z ∈ w.toWalk.toList, z ≠ r := fun z hz => by
      have := w.mem_of_walkOn_toList z hz
      simpa using this
    let loop : Walk G r r := .cons hrc₁ (w.toWalk.append (.cons (G.symm hrc₂) (.nil r)))
    have hloop_nb : loop.NoBacktrack := by
      have happ_nb : (w.toWalk.append (.cons (G.symm hrc₂) (.nil r))).NoBacktrack := by
        apply Walk.NoBacktrack.append hw_nb (Walk.NoBacktrack.single (G.symm hrc₂))
        intro a b ha hb
        simp [Walk.second?] at hb
        subst hb
        exact hno_r a (Walk.penult?_some_mem w.toWalk ha)
      cases hw : w.toWalk with
      | nil =>
        exact absurd rfl hcc
      | @cons _ z _ hcz q =>
        have hz_mem : z ∈ w.toWalk.toList := by
          rw [hw]; exact List.mem_cons_of_mem c₁ q.head_mem_toList
        have hr_ne_z : r ≠ z := (hno_r z hz_mem).symm
        change (Walk.cons hrc₁ (w.toWalk.append (.cons (G.symm hrc₂) (.nil r)))).NoBacktrack
        have happ_eq : w.toWalk.append (.cons (G.symm hrc₂) (.nil r)) =
            Walk.cons hcz (q.append (.cons (G.symm hrc₂) (.nil r))) := by
          rw [hw]; rfl
        rw [happ_eq]
        exact Walk.NoBacktrack.step hrc₁ hcz (q.append (.cons (G.symm hrc₂) (.nil r)))
          hr_ne_z (by rw [← happ_eq]; exact happ_nb)
    have hlen := hT.acyclic loop hloop_nb
    simp [loop, Walk.length, Walk.length_append] at hlen

theorem comp_cover {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r x : Fin n} (hx : x ≠ r) :
    ∃ c : Fin n, G.adj r c ∧ comp G r c x = true := by
  let p := treePath hT r x
  have hp_nb : p.NoBacktrack := treePath_noBacktrack hT r x
  have hp_nd : p.toList.Nodup := NoBacktrack.nodup_toList hT.acyclic p hp_nb
  cases hp : p with
  | nil => exact absurd rfl hx
  | @cons _ c _ hrc q =>
    refine ⟨c, hrc, (comp_iff G r c x).mpr ⟨?_⟩⟩
    rw [hp] at hp_nd
    have hr_not : r ∉ q.toList := (List.nodup_cons.mp hp_nd).1
    exact WalkOn.ofWalk q (fun z hz => by
      have hne : z ≠ r := fun heq => hr_not (heq ▸ hz)
      simp [hne])

theorem comp_no_edge {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r c₁ c₂ x y : Fin n} (hrc₁ : G.adj r c₁) (hrc₂ : G.adj r c₂)
    (hne : c₁ ≠ c₂) (hx : comp G r c₁ x = true) (hy : comp G r c₂ y = true) :
    ¬ G.adj x y := by
  intro hxy
  have hy_ne : y ≠ r := comp_ne_r hy
  have hy1 : comp G r c₁ y = true :=
    comp_walkOn_mem hx (.cons (by simp [comp_ne_r hx]) hxy (.nil (by simp [hy_ne])))
  exact hne (comp_unique hT hrc₁ hrc₂ hy1 hy)

theorem comp_unique_neighbor {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r c x : Fin n} (hrc : G.adj r c) (hx : comp G r c x = true) (hrx : G.adj r x) :
    x = c :=
  comp_unique hT hrx hrc (comp_self hrx) hx

theorem comp_adj_mem_of_ne {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r c x y : Fin n} (hrc : G.adj r c) (hx : comp G r c x = true)
    (hxne : x ≠ c) (hxy : G.adj x y) :
    comp G r c y = true := by
  have hyr : y ≠ r := by
    intro hyr
    subst hyr
    exact hxne (comp_unique_neighbor hT hrc hx (G.symm hxy))
  exact comp_walkOn_mem hx (.cons (by simp [comp_ne_r hx]) hxy (.nil (by simp [hyr])))

theorem comp_isTree {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r c : Fin n} (hrc : G.adj r c) :
    IsTree (induceGraph G (comp G r c)) := by
  refine ⟨?_, ?_⟩
  · apply induceGraph_connected_of_walkOn
    intro u v hu hv
    obtain ⟨wu⟩ := (comp_iff G r c u).mp hu
    obtain ⟨wv⟩ := (comp_iff G r c v).mp hv
    let w := wu.reverse.append wv
    refine ⟨WalkOn.ofWalk w.toWalk (fun z hz => ?_)⟩
    dsimp [w] at hz
    rw [WalkOn.toWalk_append] at hz
    have hmem_walkOn : ∀ {a b : Fin n} (p : WalkOn G (fun x => decide (x ≠ r)) a b),
        comp G r c a = true → ∀ z ∈ p.toWalk.toList, comp G r c z = true := by
      intro a b p ha z hz
      induction p with
      | nil _ =>
        simp [WalkOn.toWalk, Walk.toList] at hz
        subst hz
        exact ha
      | @cons x y _ hx hxy _ ih =>
        simp [WalkOn.toWalk, Walk.toList] at hz
        rcases hz with rfl | hz'
        · exact ha
        · have hy : comp G r c y = true := by
            have hyr : y ≠ r := by
              cases ‹WalkOn G (fun x => decide (x ≠ r)) y _› with
              | nil hy' => simpa using hy'
              | cons hy' _ _ => simpa using hy'
            exact comp_walkOn_mem ha (.cons hx hxy (.nil (by simp [hyr])))
          exact ih hy hz'
    have hc_mem : comp G r c c = true := comp_self hrc
    have hrev_mem : ∀ {a b : Fin n} (p : WalkOn G (fun x => decide (x ≠ r)) a b)
        {z : Fin n}, z ∈ p.reverse.toWalk.toList → z ∈ p.toWalk.toList := by
      intro a b p
      induction p with
      | nil _ => intro z hz; exact hz
      | @cons x y _ hxr hxy p' ih =>
        intro z hz
        simp only [WalkOn.reverse] at hz
        rw [WalkOn.toWalk_append] at hz
        have hmem_app : ∀ {s t r0 : Fin n} {p₁ : Walk G s t} {p₂ : Walk G t r0} {w0 : Fin n},
            w0 ∈ (p₁.append p₂).toList → w0 ∈ p₁.toList ∨ w0 ∈ p₂.toList := by
          intro s t r0 p₁ p₂ w0 hw
          induction p₁ with
          | nil _ => exact Or.inr hw
          | cons _ _ ihp =>
            simp [Walk.append, Walk.toList] at hw ⊢
            rcases hw with rfl | hw'
            · exact Or.inl (Or.inl rfl)
            · rcases ihp hw' with h1 | h2
              · exact Or.inl (Or.inr h1)
              · exact Or.inr h2
        rcases hmem_app hz with h1 | h2
        · simp [WalkOn.toWalk, Walk.toList]
          exact Or.inr (ih h1)
        · simp [WalkOn.toWalk, Walk.toList] at h2 ⊢
          rcases h2 with rfl | h2'
          · exact Or.inr (Walk.head_mem_toList _)
          · exact Or.inl h2'
    have hmem_app : ∀ {s t r0 : Fin n} {p₁ : Walk G s t} {p₂ : Walk G t r0} {w0 : Fin n},
        w0 ∈ (p₁.append p₂).toList → w0 ∈ p₁.toList ∨ w0 ∈ p₂.toList := by
      intro s t r0 p₁ p₂ w0 hw
      induction p₁ with
      | nil _ => exact Or.inr hw
      | cons _ _ ihp =>
        simp [Walk.append, Walk.toList] at hw ⊢
        rcases hw with rfl | hw'
        · exact Or.inl (Or.inl rfl)
        · rcases ihp hw' with h1 | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2
    rcases hmem_app hz with h1 | h2
    · exact hmem_walkOn wu hc_mem z (hrev_mem wu h1)
    · exact hmem_walkOn wv hc_mem z h2
  · intro a w hw
    let e := induceEmb G (comp G r c)
    have hlen := hT.acyclic (Walk.mapEmb e w) (Walk.mapEmb_noBacktrack e hw)
    rw [Walk.mapEmb_length] at hlen
    exact hlen

theorem comp_length_lt {n : Nat} (G : SimpleGraph n) (r c : Fin n) :
    (vertsOf (comp G r c)).length < n :=
  vertsOf_length_lt ⟨r, comp_r_false G r c⟩

theorem deg_pos_of_adj {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (h : G.adj u v) : 1 ≤ G.deg u := by
  rw [G.deg_eq_neighbors_length]
  have hmem : v ∈ G.neighbors u := (G.mem_neighbors).mpr h
  cases hnb : G.neighbors u with
  | nil => rw [hnb] at hmem; simp at hmem
  | cons _ _ => simp

theorem comp_eq_singleton_of_deg_one {n : Nat} {G : SimpleGraph n}
    {r c : Fin n} (hrc : G.adj r c) (hdeg : G.deg c = 1) :
    ∀ x, comp G r c x = true → x = c := by
  intro x hx
  obtain ⟨w⟩ := (comp_iff G r c x).mp hx
  cases w with
  | nil => rfl
  | @cons _ y _ _ hcy p =>
    exfalso
    obtain ⟨w₀, _, huniq⟩ := (G.deg_eq_one_iff c).mp hdeg
    have hyr : y = r := (huniq y hcy).trans (huniq r (G.symm hrc)).symm
    have hy_mem : y ≠ r := by
      cases p with
      | nil hy' => simpa using hy'
      | cons hy' _ _ => simpa using hy'
    exact hy_mem hyr

theorem two_le_comp_length_of_two_le_deg {n : Nat} {G : SimpleGraph n}
    {r c : Fin n} (hrc : G.adj r c) (hdeg : 2 ≤ G.deg c) :
    2 ≤ (vertsOf (comp G r c)).length := by
  obtain ⟨c', hcc', hc'ne⟩ := G.exists_adj_ne_of_two_le_deg (r := r) hdeg
  have hc_mem : comp G r c c = true := comp_self hrc
  have hc'_mem : comp G r c c' = true :=
    comp_walkOn_mem hc_mem (.cons (by simp [(G.ne_of_adj hrc).symm]) hcc' (.nil (by simp [hc'ne])))
  have hne : c ≠ c' := G.ne_of_adj hcc'
  have hc_in : c ∈ vertsOf (comp G r c) := mem_vertsOf.mpr hc_mem
  have hc'_in : c' ∈ vertsOf (comp G r c) := mem_vertsOf.mpr hc'_mem
  cases hvs : vertsOf (comp G r c) with
  | nil => rw [hvs] at hc_in; simp at hc_in
  | cons a rest =>
    cases rest with
    | nil =>
      rw [hvs] at hc_in hc'_in
      simp at hc_in hc'_in
      exact absurd (hc_in.trans hc'_in.symm) hne
    | cons _ _ => simp

/-! ## Edge Removal Decomposition (`T_u` and `T_v`) -/

theorem comp_edge_disjoint {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v) :
    ∀ x : Fin n, ¬ (comp G v u x = true ∧ comp G u v x = true) := by
  intro x ⟨hTu, hTv⟩
  have hxu : x ≠ u := comp_ne_r hTv
  obtain ⟨w_orig⟩ := (comp_iff G v u x).mp hTu
  let w := w_orig.reduce
  have hw_nb : w.toWalk.NoBacktrack := WalkOn.reduce_noBacktrack w_orig
  have hw_nd : w.toWalk.toList.Nodup := NoBacktrack.nodup_toList hT.acyclic w.toWalk hw_nb
  cases hw : w.toWalk with
  | nil => exact absurd rfl hxu
  | @cons _ c _ huc q =>
    have hcv : c ≠ v := by
      have hc_mem : c ∈ w.toWalk.toList := by
        rw [hw]; exact List.mem_cons_of_mem u q.head_mem_toList
      have := w.mem_of_walkOn_toList c hc_mem
      simpa using this
    rw [hw] at hw_nd
    have hu_not : u ∉ q.toList := (List.nodup_cons.mp hw_nd).1
    have hcx : comp G u c x = true := by
      rw [comp_iff]
      exact ⟨WalkOn.ofWalk q (fun z hz => by
        have hzu : z ≠ u := fun heq => hu_not (heq ▸ hz)
        simp [hzu])⟩
    exact hcv (comp_unique hT huc huv hcx hTv)

theorem comp_edge_cover {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v) :
    ∀ x : Fin n, comp G v u x = true ∨ comp G u v x = true := by
  intro x
  by_cases hxu : x = u
  · subst hxu
    exact Or.inl (comp_self (G.symm huv))
  · obtain ⟨c, huc, hcx⟩ := comp_cover hT hxu
    by_cases hcv : c = v
    · subst hcv
      exact Or.inr hcx
    · left
      obtain ⟨w⟩ := (comp_iff G u c x).mp hcx
      have hv_not : comp G u c v = false := by
        rw [Bool.eq_false_iff]
        intro hcv_mem
        exact hcv (comp_unique hT huc huv hcv_mem (comp_self huv))
      have hw_ne_v : ∀ z ∈ w.toWalk.toList, z ≠ v := by
        intro z hz heqv
        have hmem_walkOn : ∀ {a b : Fin n} (p : WalkOn G (fun y => decide (y ≠ u)) a b),
            comp G u c a = true → ∀ y ∈ p.toWalk.toList, comp G u c y = true := by
          intro a b p ha y hy
          induction p with
          | nil _ =>
            simp [WalkOn.toWalk, Walk.toList] at hy
            subst hy
            exact ha
          | @cons s t _ hs hst _ ih =>
            simp [WalkOn.toWalk, Walk.toList] at hy
            rcases hy with rfl | hy'
            · exact ha
            · have ht : comp G u c t = true := by
                have htu : t ≠ u := by
                  cases ‹WalkOn G (fun y => decide (y ≠ u)) t _› with
                  | nil ht' => simpa using ht'
                  | cons ht' _ _ => simpa using ht'
                exact comp_walkOn_mem ha (.cons hs hst (.nil (by simp [htu])))
              exact ih ht hy'
        have hz_mem := hmem_walkOn w (comp_self huc) z hz
        rw [heqv, hv_not] at hz_mem
        exact Bool.noConfusion hz_mem
      have w' : WalkOn G (fun y => decide (y ≠ v)) c x :=
        WalkOn.ofWalk w.toWalk (fun z hz => by simp [hw_ne_v z hz])
      rw [comp_iff]
      exact ⟨WalkOn.cons (by simp [G.ne_of_adj huv]) huc w'⟩

theorem comp_edge_only_edge {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v x y : Fin n} (huv : G.adj u v)
    (hx : comp G v u x = true) (hy : comp G u v y = true) (hxy : G.adj x y) :
    x = u ∧ y = v := by
  by_cases hxu : x = u
  · subst hxu
    exact ⟨rfl, comp_unique_neighbor hT huv hy hxy⟩
  · exfalso
    obtain ⟨c, huc, hcx⟩ := comp_cover hT hxu
    have hcv : c ≠ v := by
      intro heq
      subst heq
      exact comp_edge_disjoint hT huv x ⟨hx, hcx⟩
    exact comp_no_edge hT huc huv hcv hcx hy hxy

theorem comp_sub_edge {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v c x : Fin n} (huv : G.adj u v) (huc : G.adj u c) (hcv : c ≠ v)
    (hx : comp G u c x = true) : comp G v u x = true := by
  rcases comp_edge_cover hT huv x with hTu | hTv
  · exact hTu
  · exfalso
    exact hcv (comp_unique hT huc huv hx hTv)

/-! ## Neighbor Lists and Independence Number Upper Bounds -/

/-- Leaf neighbors of `r` in `G`. -/
def leafNeighbors {n : Nat} (G : SimpleGraph n) (r : Fin n) : List (Fin n) :=
  (G.neighbors r).filter (fun c => decide (G.deg c = 1))

/-- Non-leaf (nontrivial) neighbors of `r` in `G`. -/
def nontrivNeighbors {n : Nat} (G : SimpleGraph n) (r : Fin n) : List (Fin n) :=
  (G.neighbors r).filter (fun c => decide (2 ≤ G.deg c))

/-- Leaf neighbors of `u` in `T_u` (relative to edge `uv`). -/
def leafNeighborsEdge {n : Nat} (G : SimpleGraph n) (u v : Fin n) : List (Fin n) :=
  (leafNeighbors G u).filter (fun c => decide (c ≠ v))

/-- Nontrivial neighbors of `u` in `T_u` (relative to edge `uv`). -/
def nontrivNeighborsEdge {n : Nat} (G : SimpleGraph n) (u v : Fin n) : List (Fin n) :=
  (nontrivNeighbors G u).filter (fun c => decide (c ≠ v))

theorem mem_leafNeighbors {n : Nat} {G : SimpleGraph n} {r c : Fin n} :
    c ∈ leafNeighbors G r ↔ G.adj r c ∧ G.deg c = 1 := by
  simp [leafNeighbors, List.mem_filter, G.mem_neighbors]

theorem mem_nontrivNeighbors {n : Nat} {G : SimpleGraph n} {r c : Fin n} :
    c ∈ nontrivNeighbors G r ↔ G.adj r c ∧ 2 ≤ G.deg c := by
  simp [nontrivNeighbors, List.mem_filter, G.mem_neighbors]

theorem mem_leafNeighborsEdge {n : Nat} {G : SimpleGraph n} {u v c : Fin n} :
    c ∈ leafNeighborsEdge G u v ↔ G.adj u c ∧ G.deg c = 1 ∧ c ≠ v := by
  simp [leafNeighborsEdge, List.mem_filter, mem_leafNeighbors, and_assoc]

theorem mem_nontrivNeighborsEdge {n : Nat} {G : SimpleGraph n} {u v c : Fin n} :
    c ∈ nontrivNeighborsEdge G u v ↔ G.adj u c ∧ 2 ≤ G.deg c ∧ c ≠ v := by
  simp [nontrivNeighborsEdge, List.mem_filter, mem_nontrivNeighbors, and_assoc]

theorem nodup_leafNeighbors {n : Nat} (G : SimpleGraph n) (r : Fin n) :
    (leafNeighbors G r).Nodup :=
  (G.nodup_neighbors r).filter _

theorem nodup_nontrivNeighbors {n : Nat} (G : SimpleGraph n) (r : Fin n) :
    (nontrivNeighbors G r).Nodup :=
  (G.nodup_neighbors r).filter _

theorem nodup_leafNeighborsEdge {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    (leafNeighborsEdge G u v).Nodup :=
  (nodup_leafNeighbors G u).filter _

theorem nodup_nontrivNeighborsEdge {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    (nontrivNeighborsEdge G u v).Nodup :=
  (nodup_nontrivNeighbors G u).filter _

private theorem countP_any_disjoint {n : Nat} {α : Type}
    (l : List α) (hnd : l.Nodup) (f : α → Fin n → Bool)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ v, ¬ (f a v = true ∧ f b v = true))
    (S : Fin n → Bool) :
    (List.finRange n).countP (fun v => l.any (fun a => f a v) && S v) =
      sumNat (l.map (fun a => (List.finRange n).countP (fun v => f a v && S v))) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have hna : a ∉ t := (List.nodup_cons.mp hnd).1
    have hdisj_t : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ∀ v, ¬ (f x v = true ∧ f y v = true) :=
      fun x hx y hy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    have hdisj_at : ∀ v ∈ List.finRange n,
        ¬ (f a v = true ∧ t.any (fun b => f b v) = true) := by
      intro v _ ⟨hfa, hft⟩
      simp only [List.any_eq_true] at hft
      obtain ⟨b, hb, hfb⟩ := hft
      have hne : a ≠ b := fun h => hna (h ▸ hb)
      exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hne v ⟨hfa, hfb⟩
    have hsp := countP_disjoint_or (f a) (fun v => t.any (fun b => f b v)) S (List.finRange n) hdisj_at
    have heq : (List.finRange n).countP (fun v => (a :: t).any (fun x => f x v) && S v) =
        (List.finRange n).countP (fun v => (f a v || t.any (fun x => f x v)) && S v) := by
      apply countP_congr
      intro v _
      simp [List.any_cons]
    rw [heq, hsp, ih hnd_t hdisj_t]
    simp

private theorem countP_leafList_eq {n : Nat} (l : List (Fin n)) (hnd : l.Nodup) :
    (List.finRange n).countP (fun v => decide (v ∈ l)) = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have hna : a ∉ t := (List.nodup_cons.mp hnd).1
    have hdisj : ∀ v ∈ List.finRange n,
        ¬ (decide (v = a) = true ∧ decide (v ∈ t) = true) := by
      intro v _ ⟨h1, h2⟩
      simp at h1 h2
      subst h1
      exact hna h2
    have heq : (List.finRange n).countP (fun v => decide (v ∈ a :: t)) =
        (List.finRange n).countP (fun v => (decide (v = a) || decide (v ∈ t)) && true) := by
      apply countP_congr
      intro v _
      simp [List.mem_cons]
    have h1 : (List.finRange n).countP (fun v => decide (v = a) && true) = 1 := by
      simpa using countP_singleton_eq_one a
    have h2 : (List.finRange n).countP (fun v => decide (v ∈ t) && true) = t.length := by
      simpa using ih hnd_t
    rw [heq, countP_disjoint_or _ _ _ _ hdisj, h1, h2]
    simp
    omega

private theorem countP_comp_le_alpha {n : Nat} (G : SimpleGraph n)
    (U I : Fin n → Bool) (hI : IsIndep G I) :
    (List.finRange n).countP (fun v => U v && I v) ≤ alpha (induceGraph G U) := by
  let e := induceEmb G U
  have hpull : (List.finRange n).countP (fun v => U v && I v) = card (e.pull I) := by
    rw [e.card_pull_eq]
    apply countP_congr
    intro v _
    rw [induceEmb_inSet]
  rw [hpull]
  exact le_alpha_of_indep (e.isIndep_pull hI)

private theorem vertex_partition_card {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (r : Fin n) (I : Fin n → Bool) :
    card I = (if I r then 1 else 0) +
      (List.finRange n).countP (fun v => decide (v ∈ leafNeighbors G r) && I v) +
      sumNat ((nontrivNeighbors G r).map (fun c => (List.finRange n).countP (fun v => comp G r c v && I v))) := by
  let isR : Fin n → Bool := fun v => decide (v = r)
  let isLeaf : Fin n → Bool := fun v => decide (v ∈ leafNeighbors G r)
  let isNT : Fin n → Bool := fun v => (nontrivNeighbors G r).any (fun c => comp G r c v)
  have hdisj_RL : ∀ v ∈ List.finRange n, ¬ (isR v = true ∧ isLeaf v = true) := by
    intro v _ ⟨h1, h2⟩
    simp [isR, isLeaf, mem_leafNeighbors] at h1 h2
    subst h1
    exact G.loopless v h2.1
  have hdisj_RL_NT : ∀ v ∈ List.finRange n,
      ¬ ((isR v || isLeaf v) = true ∧ isNT v = true) := by
    intro v _ ⟨h1, h2⟩
    simp only [isNT, List.any_eq_true] at h2
    obtain ⟨c, hc, hcv⟩ := h2
    have hrc : G.adj r c := (mem_nontrivNeighbors.mp hc).1
    rcases Bool.or_eq_true _ _ |>.mp h1 with hR | hL
    · simp [isR] at hR
      subst hR
      rw [comp_r_false] at hcv
      exact Bool.noConfusion hcv
    · simp only [isLeaf, decide_eq_true_eq, mem_leafNeighbors] at hL
      have hvc : v = c := comp_unique_neighbor hT hrc hcv hL.1
      subst hvc
      have hc2 : 2 ≤ G.deg v := (mem_nontrivNeighbors.mp hc).2
      omega
  have hcover : ∀ v, ((isR v || isLeaf v) || isNT v) = true := by
    intro v
    by_cases hvr : v = r
    · subst hvr; simp [isR]
    · obtain ⟨c, hrc, hcv⟩ := comp_cover hT hvr
      have hdeg := deg_pos_of_adj (G.symm hrc)
      by_cases hd1 : G.deg c = 1
      · have hvc := comp_eq_singleton_of_deg_one hrc hd1 v hcv
        subst hvc
        have hmem : v ∈ leafNeighbors G r := mem_leafNeighbors.mpr ⟨hrc, hd1⟩
        simp [isLeaf, hmem]
      · have hd2 : 2 ≤ G.deg c := by omega
        have hmem : c ∈ nontrivNeighbors G r := mem_nontrivNeighbors.mpr ⟨hrc, hd2⟩
        have hnt : isNT v = true := by
          dsimp only [isNT]
          rw [List.any_eq_true]
          exact ⟨c, hmem, hcv⟩
        simp [hnt]
  have hall : card I = (List.finRange n).countP (fun v => ((isR v || isLeaf v) || isNT v) && I v) := by
    apply countP_congr
    intro v _
    rw [hcover v, Bool.true_and]
  have h1 := countP_disjoint_or (fun v => isR v || isLeaf v) isNT I (List.finRange n) hdisj_RL_NT
  have h2 := countP_disjoint_or isR isLeaf I (List.finRange n) hdisj_RL
  have hR_cnt : (List.finRange n).countP (fun v => isR v && I v) = if I r then 1 else 0 := by
    cases hIr : I r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [countP_eq_zero_iff]
      intro v _
      by_cases hvr : v = r
      · subst hvr; simp [hIr]
      · simp [isR, hvr]
    · simp only [↓reduceIte]
      have heq : (List.finRange n).countP (fun v => isR v && I v) =
          (List.finRange n).countP (fun v => decide (v = r)) := by
        apply countP_congr
        intro v _
        by_cases hvr : v = r
        · subst hvr; simp [isR, hIr]
        · simp [isR, hvr]
      rw [heq, countP_singleton_eq_one]
  have hNT_cnt : (List.finRange n).countP (fun v => isNT v && I v) =
      sumNat ((nontrivNeighbors G r).map (fun c => (List.finRange n).countP (fun v => comp G r c v && I v))) := by
    apply countP_any_disjoint (nontrivNeighbors G r) (nodup_nontrivNeighbors G r) (comp G r)
    intro c₁ hc₁ c₂ hc₂ hne v ⟨h1v, h2v⟩
    exact hne (comp_unique hT (mem_nontrivNeighbors.mp hc₁).1 (mem_nontrivNeighbors.mp hc₂).1 h1v h2v)
  rw [hall, h1, h2, hR_cnt, hNT_cnt]

private theorem sumNat_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    sumNat (l.map f) ≤ sumNat (l.map g) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, sumNat_cons]
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem alpha_le_at_vertex_of_false {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (r : Fin n) {I : Fin n → Bool} (hI : IsIndep G I) (hIr : I r = false) :
    card I ≤ (leafNeighbors G r).length +
      sumNat ((nontrivNeighbors G r).map (fun c => alpha (induceGraph G (comp G r c)))) := by
  have hpart := vertex_partition_card hT r I
  rw [hIr] at hpart
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpart
  have hleaf : (List.finRange n).countP (fun v => decide (v ∈ leafNeighbors G r) && I v) ≤
      (leafNeighbors G r).length := by
    rw [← countP_leafList_eq (leafNeighbors G r) (nodup_leafNeighbors G r)]
    exact countP_mono (fun v _ hv => by cases h : decide (v ∈ leafNeighbors G r) <;> simp_all)
  have hnt : sumNat ((nontrivNeighbors G r).map (fun c => (List.finRange n).countP (fun v => comp G r c v && I v))) ≤
      sumNat ((nontrivNeighbors G r).map (fun c => alpha (induceGraph G (comp G r c)))) :=
    sumNat_map_le _ _ _ (fun c _ => countP_comp_le_alpha G (comp G r c) I hI)
  omega

theorem alpha_le_at_vertex_of_true_sub {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (r : Fin n) {I : Fin n → Bool} (hI : IsIndep G I) (hIr : I r = true) :
    card I ≤ 1 +
      sumNat ((nontrivNeighbors G r).map
        (fun c => alpha (induceGraph G (fun v => comp G r c v && decide (v ≠ c))))) := by
  have hpart := vertex_partition_card hT r I
  rw [hIr] at hpart
  simp only [↓reduceIte] at hpart
  have hleaf : (List.finRange n).countP (fun v => decide (v ∈ leafNeighbors G r) && I v) = 0 := by
    rw [countP_eq_zero_iff]
    intro v _
    by_cases hmem : v ∈ leafNeighbors G r
    · have hrv : G.adj r v := (mem_leafNeighbors.mp hmem).1
      cases hIv : I v
      · simp
      · exfalso; exact hI r v hrv ⟨hIr, hIv⟩
    · simp [hmem]
  have hnt : sumNat ((nontrivNeighbors G r).map (fun c => (List.finRange n).countP (fun v => comp G r c v && I v))) ≤
      sumNat ((nontrivNeighbors G r).map
        (fun c => alpha (induceGraph G (fun v => comp G r c v && decide (v ≠ c))))) := by
    apply sumNat_map_le
    intro c hc
    have hrc : G.adj r c := (mem_nontrivNeighbors.mp hc).1
    have hIc : I c = false := by
      cases hIc' : I c
      · rfl
      · exfalso; exact hI r c hrc ⟨hIr, hIc'⟩
    have heq : (List.finRange n).countP (fun v => comp G r c v && I v) =
        (List.finRange n).countP (fun v => (comp G r c v && decide (v ≠ c)) && I v) := by
      apply countP_congr
      intro v _
      by_cases hvc : v = c
      · subst hvc; simp [hIc]
      · simp [hvc]
    rw [heq]
    exact countP_comp_le_alpha G (fun v => comp G r c v && decide (v ≠ c)) I hI
  omega

theorem alpha_comp_minus_le {n : Nat} (G : SimpleGraph n) (U : Fin n → Bool) (c : Fin n) :
    alpha (induceGraph G (fun v => U v && decide (v ≠ c))) ≤ alpha (induceGraph G U) := by
  apply alpha_le_of_forall
  intro S hS
  let e1 := induceEmb G (fun v => U v && decide (v ≠ c))
  let e2 := induceEmb G U
  let T : Fin n → Bool := e1.put S (fun _ => false)
  have hT_indep : IsIndep G T := by
    apply e1.isIndep_put hS
    · intro _ _ _ _ _ ⟨hu, _⟩; exact Bool.noConfusion hu
    · intro _ _ _ hu _ _; exact Bool.noConfusion hu
  have hcT : card T = card S := by
    dsimp [T]
    rw [e1.card_put]
    have h0 : (List.finRange n).countP (fun v => !e1.inSet v && false) = 0 := by simp
    omega
  have hcPull : card (e2.pull T) = card T := by
    rw [e2.card_pull_eq]
    apply countP_congr
    intro v _
    rw [induceEmb_inSet]
    cases hUv : U v
    · simp only [Bool.false_and]
      have hv1 : e1.inSet v = false := by simp [e1, induceEmb_inSet, hUv]
      dsimp [T]
      rw [e1.put_outside S _ hv1]
    · simp
  rw [← hcT, ← hcPull]
  exact le_alpha_of_indep (e2.isIndep_pull hT_indep)

theorem alpha_le_at_vertex_of_true {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (r : Fin n) {I : Fin n → Bool} (hI : IsIndep G I) (hIr : I r = true) :
    card I ≤ 1 +
      sumNat ((nontrivNeighbors G r).map (fun c => alpha (induceGraph G (comp G r c)))) := by
  have h := alpha_le_at_vertex_of_true_sub hT r hI hIr
  have hle : sumNat ((nontrivNeighbors G r).map
      (fun c => alpha (induceGraph G (fun v => comp G r c v && decide (v ≠ c))))) ≤
      sumNat ((nontrivNeighbors G r).map (fun c => alpha (induceGraph G (comp G r c)))) :=
    sumNat_map_le _ _ _ (fun c _ => alpha_comp_minus_le G (comp G r c) c)
  omega

private theorem swap_leaf_indep_card {n : Nat} {G : SimpleGraph n}
    {I : Fin n → Bool} (hI : IsIndep G I) {r l : Fin n}
    (hrl : G.adj r l) (hdeg : G.deg l = 1) (hIr : I r = true) :
    IsIndep G (fun x => if x = r then false else if x = l then true else I x) ∧
    card (fun x => if x = r then false else if x = l then true else I x) = card I := by
  have hl_ne_r : l ≠ r := (G.ne_of_adj hrl).symm
  let I' : Fin n → Bool := fun x => if x = r then false else if x = l then true else I x
  refine ⟨?_, ?_⟩
  · intro x y hxy ⟨hx, hy⟩
    by_cases hxr : x = r
    · subst hxr; simp only [↓reduceIte] at hx; exact Bool.noConfusion hx
    · by_cases hyr : y = r
      · subst hyr; simp only [↓reduceIte] at hy; exact Bool.noConfusion hy
      · by_cases hxl : x = l
        · subst hxl
          obtain ⟨w, _, huniq⟩ := (G.deg_eq_one_iff x).mp hdeg
          exact hyr ((huniq y hxy).trans (huniq r (G.symm hrl)).symm)
        · by_cases hyl : y = l
          · subst hyl
            obtain ⟨w, _, huniq⟩ := (G.deg_eq_one_iff y).mp hdeg
            exact hxr ((huniq x (G.symm hxy)).trans (huniq r (G.symm hrl)).symm)
          · simp only [hxr, hxl, ↓reduceIte] at hx
            simp only [hyr, hyl, ↓reduceIte] at hy
            exact hI x y hxy ⟨hx, hy⟩
  · have hIl : I l = false := by
      cases hIl' : I l
      · rfl
      · exfalso; exact hI r l hrl ⟨hIr, hIl'⟩
    have hsp := card_split (fun x => decide (x = r ∨ x = l)) I
    have hsp' := card_split (fun x => decide (x = r ∨ x = l)) I'
    have hout : (List.finRange n).countP (fun x => !decide (x = r ∨ x = l) && I' x) =
        (List.finRange n).countP (fun x => !decide (x = r ∨ x = l) && I x) := by
      apply countP_congr
      intro x _
      by_cases hx : x = r ∨ x = l
      · simp [hx]
      · have hxr : x ≠ r := fun h => hx (Or.inl h)
        have hxl : x ≠ l := fun h => hx (Or.inr h)
        simp only [I', hxr, hxl, ↓reduceIte]
    have hin : (List.finRange n).countP (fun x => decide (x = r ∨ x = l) && I' x) =
        (List.finRange n).countP (fun x => decide (x = r ∨ x = l) && I x) := by
      have hdisj : ∀ x ∈ List.finRange n, ¬ (decide (x = r) = true ∧ decide (x = l) = true) := by
        intro x _ ⟨h1, h2⟩
        simp at h1 h2
        exact hl_ne_r (h2.symm.trans h1)
      have heq (f : Fin n → Bool) :
          (List.finRange n).countP (fun x => decide (x = r ∨ x = l) && f x) =
          (List.finRange n).countP (fun x => decide (x = r) && f x) +
          (List.finRange n).countP (fun x => decide (x = l) && f x) := by
        have hcon : (List.finRange n).countP (fun x => decide (x = r ∨ x = l) && f x) =
            (List.finRange n).countP (fun x => (decide (x = r) || decide (x = l)) && f x) := by
          apply countP_congr; intro x _; simp
        rw [hcon]
        exact countP_disjoint_or (fun x => decide (x = r)) (fun x => decide (x = l)) f
          (List.finRange n) hdisj
      rw [heq I', heq I]
      have hcnt_eq (v0 : Fin n) (f : Fin n → Bool) :
          (List.finRange n).countP (fun x => decide (x = v0) && f x) =
          if f v0 = true then 1 else 0 := by
        cases hfv0 : f v0
        · have h0 : (List.finRange n).countP (fun x => decide (x = v0) && f x) = 0 := by
            rw [countP_eq_zero_iff]
            intro x _; by_cases hx : x = v0 <;> simp_all
          rw [h0]; rfl
        · have h1 : (List.finRange n).countP (fun x => decide (x = v0) && f x) =
              (List.finRange n).countP (fun x => decide (x = v0)) := by
            apply countP_congr; intro x _; by_cases hx : x = v0 <;> simp_all
          rw [h1, countP_singleton_eq_one]; rfl
      rw [hcnt_eq r I', hcnt_eq l I', hcnt_eq r I, hcnt_eq l I]
      have hI'r : I' r = false := by simp [I']
      have hI'l : I' l = true := by simp [I', hl_ne_r]
      rw [hI'r, hI'l, hIr, hIl]
      rfl
    change card I' = card I
    omega

theorem alpha_le_at_vertex {n : Nat} {G : SimpleGraph n} (hT : IsTree G) (r : Fin n) :
    alpha G ≤ (leafNeighbors G r).length +
      (if (leafNeighbors G r).length = 0 then 1 else 0) +
      sumNat ((nontrivNeighbors G r).map (fun c => alpha (induceGraph G (comp G r c)))) := by
  apply alpha_le_of_forall
  intro I hI
  cases hIr : I r
  · have h := alpha_le_at_vertex_of_false hT r hI hIr
    omega
  · by_cases hs : (leafNeighbors G r).length = 0
    · have h := alpha_le_at_vertex_of_true hT r hI hIr
      simp only [hs, ↓reduceIte]
      omega
    · have hex : ∃ l, l ∈ leafNeighbors G r := by
        cases hln : leafNeighbors G r with
        | nil => rw [hln] at hs; exact absurd rfl hs
        | cons l _ => exact ⟨l, List.mem_cons_self⟩
      obtain ⟨l, hl_mem⟩ := hex
      have hrl : G.adj r l := (mem_leafNeighbors.mp hl_mem).1
      have hdeg : G.deg l = 1 := (mem_leafNeighbors.mp hl_mem).2
      let I' : Fin n → Bool := fun v => if v = r then false else if v = l then true else I v
      obtain ⟨hI'indep, hcard_eq⟩ := swap_leaf_indep_card hI hrl hdeg hIr
      have hI'r : I' r = false := by simp [I']
      have hle' := alpha_le_at_vertex_of_false hT r hI'indep hI'r
      simp only [hs, ↓reduceIte]
      omega

theorem le_alpha_at_vertex_of_leaves_and_comps {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (r : Fin n) :
    (leafNeighbors G r).length +
      sumNat ((nontrivNeighbors G r).map (fun c => alpha (induceGraph G (comp G r c)))) ≤
      alpha G := by
  have hcomp_exists : ∀ c : Fin n, ∃ S : Fin n → Bool,
      (∀ v, S v = true → comp G r c v = true) ∧
      IsIndep G S ∧
      card S = alpha (induceGraph G (comp G r c)) := by
    intro c
    obtain ⟨S₀, hS₀, hcard₀⟩ := exists_indep_of_alpha (induceGraph G (comp G r c))
    let e := induceEmb G (comp G r c)
    refine ⟨e.put S₀ (fun _ => false), ?_, ?_, ?_⟩
    · intro v hv
      cases hcv : comp G r c v
      · exfalso
        have hin : e.inSet v = false := by simp [e, induceEmb_inSet, hcv]
        rw [e.put_outside S₀ _ hin] at hv
        exact Bool.noConfusion hv
      · rfl
    · apply e.isIndep_put hS₀
      · intro _ _ _ _ _ ⟨hu, _⟩; exact Bool.noConfusion hu
      · intro _ _ _ hu _ _; exact Bool.noConfusion hu
    · rw [← hcard₀, e.card_put]
      have h0 : (List.finRange n).countP (fun v => !e.inSet v && false) = 0 := by simp
      omega
  let sel : Fin n → Fin n → Bool := fun c => Classical.choose (hcomp_exists c)
  have hsel_sub : ∀ c v, sel c v = true → comp G r c v = true :=
    fun c => (Classical.choose_spec (hcomp_exists c)).1
  have hsel_indep : ∀ c, IsIndep G (sel c) :=
    fun c => (Classical.choose_spec (hcomp_exists c)).2.1
  have hsel_card : ∀ c, card (sel c) = alpha (induceGraph G (comp G r c)) :=
    fun c => (Classical.choose_spec (hcomp_exists c)).2.2
  let I : Fin n → Bool := fun v =>
    decide (v ∈ leafNeighbors G r) || (nontrivNeighbors G r).any (fun c => sel c v)
  have hI_indep : IsIndep G I := by
    intro x y hxy ⟨hx, hy⟩
    rcases Bool.or_eq_true _ _ |>.mp hx with hxL | hxC <;>
    rcases Bool.or_eq_true _ _ |>.mp hy with hyL | hyC
    · simp only [decide_eq_true_eq, mem_leafNeighbors] at hxL hyL
      obtain ⟨w, _, huniq⟩ := (G.deg_eq_one_iff x).mp hxL.2
      have hyr : y = r := (huniq y hxy).trans (huniq r (G.symm hxL.1)).symm
      subst hyr
      exact G.loopless y hyL.1
    · simp only [decide_eq_true_eq, mem_leafNeighbors] at hxL
      simp only [List.any_eq_true] at hyC
      obtain ⟨c, _, hcy⟩ := hyC
      have hy_comp : comp G r c y = true := hsel_sub c y hcy
      obtain ⟨w, _, huniq⟩ := (G.deg_eq_one_iff x).mp hxL.2
      have hyr : y = r := (huniq y hxy).trans (huniq r (G.symm hxL.1)).symm
      subst hyr
      rw [comp_r_false] at hy_comp
      exact Bool.noConfusion hy_comp
    · simp only [decide_eq_true_eq, mem_leafNeighbors] at hyL
      simp only [List.any_eq_true] at hxC
      obtain ⟨c, _, hcx⟩ := hxC
      have hx_comp := hsel_sub c x hcx
      obtain ⟨w, _, huniq⟩ := (G.deg_eq_one_iff y).mp hyL.2
      have hxr : x = r := (huniq x (G.symm hxy)).trans (huniq r (G.symm hyL.1)).symm
      subst hxr
      rw [comp_r_false] at hx_comp
      exact Bool.noConfusion hx_comp
    · simp only [List.any_eq_true] at hxC hyC
      obtain ⟨cx, hcx_mem, hx_sel⟩ := hxC
      obtain ⟨cy, hcy_mem, hy_sel⟩ := hyC
      by_cases hcc : cx = cy
      · subst hcc
        exact hsel_indep cx x y hxy ⟨hx_sel, hy_sel⟩
      · exact comp_no_edge hT (mem_nontrivNeighbors.mp hcx_mem).1
          (mem_nontrivNeighbors.mp hcy_mem).1 hcc
          (hsel_sub cx x hx_sel) (hsel_sub cy y hy_sel) hxy
  have hI_card : card I = (leafNeighbors G r).length +
      sumNat ((nontrivNeighbors G r).map (fun c => alpha (induceGraph G (comp G r c)))) := by
    have hdisj : ∀ v ∈ List.finRange n,
        ¬ (decide (v ∈ leafNeighbors G r) = true ∧
          (nontrivNeighbors G r).any (fun c => sel c v) = true) := by
      intro v _ ⟨hL, hC⟩
      simp only [decide_eq_true_eq, mem_leafNeighbors] at hL
      simp only [List.any_eq_true] at hC
      obtain ⟨c, hc, hcv⟩ := hC
      have hv_comp := hsel_sub c v hcv
      have hvc : v = c := comp_unique_neighbor hT (mem_nontrivNeighbors.mp hc).1 hv_comp hL.1
      subst hvc
      have hc2 := (mem_nontrivNeighbors.mp hc).2
      omega
    have hsp := countP_disjoint_or (fun v => decide (v ∈ leafNeighbors G r))
      (fun v => (nontrivNeighbors G r).any (fun c => sel c v)) (fun _ => true)
      (List.finRange n) hdisj
    have hI_eq : card I = (List.finRange n).countP
        (fun v => (decide (v ∈ leafNeighbors G r) || (nontrivNeighbors G r).any (fun c => sel c v)) && true) := by
      apply countP_congr; intro v _; simp [I]
    have hL_eq : (List.finRange n).countP (fun v => decide (v ∈ leafNeighbors G r) && true) =
        (leafNeighbors G r).length := by
      simpa using countP_leafList_eq (leafNeighbors G r) (nodup_leafNeighbors G r)
    have hC_eq : (List.finRange n).countP (fun v => (nontrivNeighbors G r).any (fun c => sel c v) && true) =
        sumNat ((nontrivNeighbors G r).map (fun c => alpha (induceGraph G (comp G r c)))) := by
      rw [countP_any_disjoint (nontrivNeighbors G r) (nodup_nontrivNeighbors G r) sel]
      · apply congrArg sumNat
        clear hI_indep hI_eq hL_eq hsp hdisj
        induction nontrivNeighbors G r with
        | nil => rfl
        | cons c rest ih =>
          simp only [List.map_cons, ih]
          congr 1
          rw [← hsel_card c]
          apply countP_congr
          intro v _; simp
      · intro c₁ hc₁ c₂ hc₂ hne v ⟨h1, h2⟩
        exact hne (comp_unique hT (mem_nontrivNeighbors.mp hc₁).1
          (mem_nontrivNeighbors.mp hc₂).1 (hsel_sub c₁ v h1) (hsel_sub c₂ v h2))
    rw [hI_eq, hsp, hL_eq, hC_eq]
  rw [← hI_card]
  exact le_alpha_of_indep hI_indep

theorem alpha_eq_at_vertex_of_leaves {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (r : Fin n) (hs : 1 ≤ (leafNeighbors G r).length) :
    alpha G = (leafNeighbors G r).length +
      sumNat ((nontrivNeighbors G r).map (fun c => alpha (induceGraph G (comp G r c)))) := by
  have hle := alpha_le_at_vertex hT r
  have h0 : ¬ ((leafNeighbors G r).length = 0) := by omega
  simp only [h0, ↓reduceIte, Nat.add_zero] at hle
  exact Nat.le_antisymm hle (le_alpha_at_vertex_of_leaves_and_comps hT r)

/-! ## Edge-Removal Independence Number Bounds -/

private theorem Tu_partition_card {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v) (I : Fin n → Bool) :
    (List.finRange n).countP (fun x => comp G v u x && I x) =
      (if I u then 1 else 0) +
      (List.finRange n).countP (fun x => decide (x ∈ leafNeighborsEdge G u v) && I x) +
      sumNat ((nontrivNeighborsEdge G u v).map
        (fun c => (List.finRange n).countP (fun x => comp G u c x && I x))) := by
  let isU : Fin n → Bool := fun x => decide (x = u)
  let isLeaf : Fin n → Bool := fun x => decide (x ∈ leafNeighborsEdge G u v)
  let isNT : Fin n → Bool := fun x => (nontrivNeighborsEdge G u v).any (fun c => comp G u c x)
  have hdisj_UL : ∀ x ∈ List.finRange n, ¬ (isU x = true ∧ isLeaf x = true) := by
    intro x _ ⟨h1, h2⟩
    simp [isU, isLeaf, mem_leafNeighborsEdge] at h1 h2
    subst h1
    exact G.loopless x h2.1
  have hdisj_UL_NT : ∀ x ∈ List.finRange n,
      ¬ ((isU x || isLeaf x) = true ∧ isNT x = true) := by
    intro x _ ⟨h1, h2⟩
    simp only [isNT, List.any_eq_true] at h2
    obtain ⟨c, hc, hcx⟩ := h2
    have huc : G.adj u c := (mem_nontrivNeighborsEdge.mp hc).1
    rcases Bool.or_eq_true _ _ |>.mp h1 with hU | hL
    · simp [isU] at hU
      subst hU
      rw [comp_r_false] at hcx
      exact Bool.noConfusion hcx
    · simp only [isLeaf, decide_eq_true_eq, mem_leafNeighborsEdge] at hL
      have hxc : x = c := comp_unique_neighbor hT huc hcx hL.1
      subst hxc
      have hc2 : 2 ≤ G.deg x := (mem_nontrivNeighborsEdge.mp hc).2.1
      omega
  have heq_Tu : ∀ x, comp G v u x = ((isU x || isLeaf x) || isNT x) := by
    intro x
    cases hxTu : comp G v u x
    · symm
      rw [Bool.eq_false_iff]
      intro hor
      rcases Bool.or_eq_true _ _ |>.mp hor with hUL | hNT
      · rcases Bool.or_eq_true _ _ |>.mp hUL with hU | hL
        · simp [isU] at hU
          subst hU
          have hself := comp_self (G.symm huv)
          rw [hxTu] at hself
          exact Bool.noConfusion hself
        · simp only [isLeaf, decide_eq_true_eq, mem_leafNeighborsEdge] at hL
          have hmem : comp G v u x = true :=
            comp_walkOn_mem (comp_self (G.symm huv))
              (.cons (by simp [(G.ne_of_adj huv)]) hL.1 (.nil (by simp [hL.2.2])))
          rw [hxTu] at hmem
          exact Bool.noConfusion hmem
      · simp only [isNT, List.any_eq_true] at hNT
        obtain ⟨c, hc, hcx⟩ := hNT
        have hc_mem := mem_nontrivNeighborsEdge.mp hc
        have hmem := comp_sub_edge hT huv hc_mem.1 hc_mem.2.2 hcx
        rw [hxTu] at hmem
        exact Bool.noConfusion hmem
    · symm
      by_cases hxu : x = u
      · subst hxu; simp [isU]
      · obtain ⟨c, huc, hcx⟩ := comp_cover hT hxu
        have hcv : c ≠ v := by
          intro heq; subst heq
          exact comp_edge_disjoint hT huv x ⟨hxTu, hcx⟩
        have hdeg := deg_pos_of_adj (G.symm huc)
        by_cases hd1 : G.deg c = 1
        · have hxc := comp_eq_singleton_of_deg_one huc hd1 x hcx
          subst hxc
          have hmem : x ∈ leafNeighborsEdge G u v := mem_leafNeighborsEdge.mpr ⟨huc, hd1, hcv⟩
          simp [isLeaf, hmem]
        · have hd2 : 2 ≤ G.deg c := by omega
          have hmem : c ∈ nontrivNeighborsEdge G u v := mem_nontrivNeighborsEdge.mpr ⟨huc, hd2, hcv⟩
          simp only [isNT, Bool.or_eq_true, List.any_eq_true]
          right; exact ⟨c, hmem, hcx⟩
  have hcongr : (List.finRange n).countP (fun x => comp G v u x && I x) =
      (List.finRange n).countP (fun x => ((isU x || isLeaf x) || isNT x) && I x) := by
    apply countP_congr; intro x _; rw [heq_Tu x]
  have h1 := countP_disjoint_or (fun x => isU x || isLeaf x) isNT I (List.finRange n) hdisj_UL_NT
  have h2 := countP_disjoint_or isU isLeaf I (List.finRange n) hdisj_UL
  have hU_cnt : (List.finRange n).countP (fun x => isU x && I x) = if I u then 1 else 0 := by
    cases hIu : I u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [countP_eq_zero_iff]
      intro x _
      by_cases hxu : x = u
      · subst hxu; simp [hIu]
      · simp [isU, hxu]
    · simp only [↓reduceIte]
      have heq : (List.finRange n).countP (fun x => isU x && I x) =
          (List.finRange n).countP (fun x => decide (x = u)) := by
        apply countP_congr; intro x _
        by_cases hxu : x = u
        · subst hxu; simp [isU, hIu]
        · simp [isU, hxu]
      rw [heq, countP_singleton_eq_one]
  have hNT_cnt : (List.finRange n).countP (fun x => isNT x && I x) =
      sumNat ((nontrivNeighborsEdge G u v).map
        (fun c => (List.finRange n).countP (fun x => comp G u c x && I x))) := by
    apply countP_any_disjoint (nontrivNeighborsEdge G u v) (nodup_nontrivNeighborsEdge G u v) (comp G u)
    intro c₁ hc₁ c₂ hc₂ hne x ⟨h1x, h2x⟩
    exact hne (comp_unique hT (mem_nontrivNeighborsEdge.mp hc₁).1
      (mem_nontrivNeighborsEdge.mp hc₂).1 h1x h2x)
  rw [hcongr, h1, h2, hU_cnt, hNT_cnt]

private theorem edge_partition_card {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v) (I : Fin n → Bool) :
    card I = (List.finRange n).countP (fun x => comp G v u x && I x) +
      (List.finRange n).countP (fun x => comp G u v x && I x) := by
  have hdisj : ∀ x ∈ List.finRange n, ¬ (comp G v u x = true ∧ comp G u v x = true) :=
    fun x _ => comp_edge_disjoint hT huv x
  have heq : card I = (List.finRange n).countP (fun x => (comp G v u x || comp G u v x) && I x) := by
    apply countP_congr
    intro x _
    rcases comp_edge_cover hT huv x with h1 | h2
    · simp [h1]
    · simp [h2]
  rw [heq, countP_disjoint_or _ _ _ _ hdisj]

theorem alpha_le_at_edge_of_both_false {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v) {I : Fin n → Bool} (hI : IsIndep G I)
    (hIu : I u = false) (hIv : I v = false) :
    card I ≤ (leafNeighborsEdge G u v).length + (leafNeighborsEdge G v u).length +
      sumNat ((nontrivNeighborsEdge G u v).map (fun c => alpha (induceGraph G (comp G u c)))) +
      sumNat ((nontrivNeighborsEdge G v u).map (fun c => alpha (induceGraph G (comp G v c)))) := by
  have hpart := edge_partition_card hT huv I
  have hTu := Tu_partition_card hT huv I
  have hTv := Tu_partition_card hT (G.symm huv) I
  rw [hIu] at hTu
  rw [hIv] at hTv
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hTu hTv
  have hLu : (List.finRange n).countP (fun x => decide (x ∈ leafNeighborsEdge G u v) && I x) ≤
      (leafNeighborsEdge G u v).length := by
    rw [← countP_leafList_eq (leafNeighborsEdge G u v) (nodup_leafNeighborsEdge G u v)]
    exact countP_mono (fun x _ hx => by cases h : decide (x ∈ leafNeighborsEdge G u v) <;> simp_all)
  have hLv : (List.finRange n).countP (fun x => decide (x ∈ leafNeighborsEdge G v u) && I x) ≤
      (leafNeighborsEdge G v u).length := by
    rw [← countP_leafList_eq (leafNeighborsEdge G v u) (nodup_leafNeighborsEdge G v u)]
    exact countP_mono (fun x _ hx => by cases h : decide (x ∈ leafNeighborsEdge G v u) <;> simp_all)
  have hAu : sumNat ((nontrivNeighborsEdge G u v).map (fun c => (List.finRange n).countP (fun x => comp G u c x && I x))) ≤
      sumNat ((nontrivNeighborsEdge G u v).map (fun c => alpha (induceGraph G (comp G u c)))) :=
    sumNat_map_le _ _ _ (fun c _ => countP_comp_le_alpha G (comp G u c) I hI)
  have hBv : sumNat ((nontrivNeighborsEdge G v u).map (fun c => (List.finRange n).countP (fun x => comp G v c x && I x))) ≤
      sumNat ((nontrivNeighborsEdge G v u).map (fun c => alpha (induceGraph G (comp G v c)))) :=
    sumNat_map_le _ _ _ (fun c _ => countP_comp_le_alpha G (comp G v c) I hI)
  omega

theorem alpha_le_at_edge_of_left_true {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v) {I : Fin n → Bool} (hI : IsIndep G I) (hIu : I u = true) :
    card I ≤ min (alpha (induceGraph G (comp G v u)))
        (1 + sumNat ((nontrivNeighborsEdge G u v).map (fun c => alpha (induceGraph G (comp G u c))))) +
      (leafNeighborsEdge G v u).length +
      sumNat ((nontrivNeighborsEdge G v u).map (fun c => alpha (induceGraph G (comp G v c)))) := by
  have hIv : I v = false := by
    cases hIv' : I v
    · rfl
    · exfalso; exact hI u v huv ⟨hIu, hIv'⟩
  have hpart := edge_partition_card hT huv I
  have hTu_alpha : (List.finRange n).countP (fun x => comp G v u x && I x) ≤
      alpha (induceGraph G (comp G v u)) :=
    countP_comp_le_alpha G (comp G v u) I hI
  have hTu := Tu_partition_card hT huv I
  rw [hIu] at hTu
  simp only [↓reduceIte] at hTu
  have hLu_zero : (List.finRange n).countP (fun x => decide (x ∈ leafNeighborsEdge G u v) && I x) = 0 := by
    rw [countP_eq_zero_iff]
    intro x _
    by_cases hmem : x ∈ leafNeighborsEdge G u v
    · have hux : G.adj u x := (mem_leafNeighborsEdge.mp hmem).1
      cases hIx : I x
      · simp
      · exfalso; exact hI u x hux ⟨hIu, hIx⟩
    · simp [hmem]
  have hAu : sumNat ((nontrivNeighborsEdge G u v).map (fun c => (List.finRange n).countP (fun x => comp G u c x && I x))) ≤
      sumNat ((nontrivNeighborsEdge G u v).map (fun c => alpha (induceGraph G (comp G u c)))) :=
    sumNat_map_le _ _ _ (fun c _ => countP_comp_le_alpha G (comp G u c) I hI)
  have hTu_sum : (List.finRange n).countP (fun x => comp G v u x && I x) ≤
      1 + sumNat ((nontrivNeighborsEdge G u v).map (fun c => alpha (induceGraph G (comp G u c)))) := by
    omega
  have hTv := Tu_partition_card hT (G.symm huv) I
  rw [hIv] at hTv
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hTv
  have hLv : (List.finRange n).countP (fun x => decide (x ∈ leafNeighborsEdge G v u) && I x) ≤
      (leafNeighborsEdge G v u).length := by
    rw [← countP_leafList_eq (leafNeighborsEdge G v u) (nodup_leafNeighborsEdge G v u)]
    exact countP_mono (fun x _ hx => by cases h : decide (x ∈ leafNeighborsEdge G v u) <;> simp_all)
  have hBv : sumNat ((nontrivNeighborsEdge G v u).map (fun c => (List.finRange n).countP (fun x => comp G v c x && I x))) ≤
      sumNat ((nontrivNeighborsEdge G v u).map (fun c => alpha (induceGraph G (comp G v c)))) :=
    sumNat_map_le _ _ _ (fun c _ => countP_comp_le_alpha G (comp G v c) I hI)
  have hmin : (List.finRange n).countP (fun x => comp G v u x && I x) ≤
      min (alpha (induceGraph G (comp G v u)))
        (1 + sumNat ((nontrivNeighborsEdge G u v).map (fun c => alpha (induceGraph G (comp G u c))))) :=
    Nat.le_min.mpr ⟨hTu_alpha, hTu_sum⟩
  omega

theorem alpha_le_at_edge_of_right_true {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v) {I : Fin n → Bool} (hI : IsIndep G I) (hIv : I v = true) :
    card I ≤ (leafNeighborsEdge G u v).length +
      sumNat ((nontrivNeighborsEdge G u v).map (fun c => alpha (induceGraph G (comp G u c)))) +
      min (alpha (induceGraph G (comp G u v)))
        (1 + sumNat ((nontrivNeighborsEdge G v u).map (fun c => alpha (induceGraph G (comp G v c))))) := by
  have h := alpha_le_at_edge_of_left_true hT (G.symm huv) hI hIv
  omega

theorem alpha_le_at_edge {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v) :
    alpha G ≤ (leafNeighborsEdge G u v).length + (leafNeighborsEdge G v u).length +
      (if (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0 then 1 else 0) +
      sumNat ((nontrivNeighborsEdge G u v).map (fun c => alpha (induceGraph G (comp G u c)))) +
      sumNat ((nontrivNeighborsEdge G v u).map (fun c => alpha (induceGraph G (comp G v c)))) := by
  apply alpha_le_of_forall
  intro I hI
  cases hIu : I u <;> cases hIv : I v
  · have h := alpha_le_at_edge_of_both_false hT huv hI hIu hIv
    omega
  · have h := alpha_le_at_edge_of_right_true hT huv hI hIv
    have hmin : min (alpha (induceGraph G (comp G u v)))
        (1 + sumNat ((nontrivNeighborsEdge G v u).map (fun c => alpha (induceGraph G (comp G v c))))) ≤
        1 + sumNat ((nontrivNeighborsEdge G v u).map (fun c => alpha (induceGraph G (comp G v c)))) :=
      Nat.min_le_right _ _
    by_cases h0 : (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0
    · simp only [h0, ↓reduceIte]; omega
    · simp only [h0, ↓reduceIte]
      have hex : ∃ l, l ∈ leafNeighborsEdge G v u := by
        cases hln : leafNeighborsEdge G v u with
        | nil => exact absurd (Or.inr (by simp [hln])) h0
        | cons l _ => exact ⟨l, List.mem_cons_self⟩
      obtain ⟨l, hl_mem⟩ := hex
      have hl_info := mem_leafNeighborsEdge.mp hl_mem
      have hvl : G.adj v l := hl_info.1
      have hdeg : G.deg l = 1 := hl_info.2.1
      let I' : Fin n → Bool := fun x => if x = v then false else if x = l then true else I x
      obtain ⟨hI'indep, hcard_eq⟩ := swap_leaf_indep_card hI hvl hdeg hIv
      have hI'u : I' u = false := by
        have hul : u ≠ l := hl_info.2.2.symm
        have huv_ne : u ≠ v := G.ne_of_adj huv
        simp [I', huv_ne, hul, hIu]
      have hI'v : I' v = false := by simp [I']
      have hle' := alpha_le_at_edge_of_both_false hT huv hI'indep hI'u hI'v
      omega
  · have h := alpha_le_at_edge_of_left_true hT huv hI hIu
    have hmin : min (alpha (induceGraph G (comp G v u)))
        (1 + sumNat ((nontrivNeighborsEdge G u v).map (fun c => alpha (induceGraph G (comp G u c))))) ≤
        1 + sumNat ((nontrivNeighborsEdge G u v).map (fun c => alpha (induceGraph G (comp G u c)))) :=
      Nat.min_le_right _ _
    by_cases h0 : (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0
    · simp only [h0, ↓reduceIte]; omega
    · simp only [h0, ↓reduceIte]
      have hex : ∃ l, l ∈ leafNeighborsEdge G u v := by
        cases hln : leafNeighborsEdge G u v with
        | nil => exact absurd (Or.inl (by simp [hln])) h0
        | cons l _ => exact ⟨l, List.mem_cons_self⟩
      obtain ⟨l, hl_mem⟩ := hex
      have hl_info := mem_leafNeighborsEdge.mp hl_mem
      have hul : G.adj u l := hl_info.1
      have hdeg : G.deg l = 1 := hl_info.2.1
      let I' : Fin n → Bool := fun x => if x = u then false else if x = l then true else I x
      obtain ⟨hI'indep, hcard_eq⟩ := swap_leaf_indep_card hI hul hdeg hIu
      have hI'u : I' u = false := by simp [I']
      have hI'v : I' v = false := by
        have hvl : v ≠ l := hl_info.2.2.symm
        have hvu_ne : v ≠ u := (G.ne_of_adj huv).symm
        simp [I', hvu_ne, hvl, hIv]
      have hle' := alpha_le_at_edge_of_both_false hT huv hI'indep hI'u hI'v
      omega
  · exfalso; exact hI u v huv ⟨hIu, hIv⟩

theorem le_alpha_Tu {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v) :
    (leafNeighborsEdge G u v).length +
      sumNat ((nontrivNeighborsEdge G u v).map (fun c => alpha (induceGraph G (comp G u c)))) ≤
      alpha (induceGraph G (comp G v u)) := by
  have hcomp_exists : ∀ c : Fin n, ∃ S : Fin n → Bool,
      (∀ x, S x = true → comp G u c x = true) ∧
      IsIndep G S ∧
      card S = alpha (induceGraph G (comp G u c)) := by
    intro c
    obtain ⟨S₀, hS₀, hcard₀⟩ := exists_indep_of_alpha (induceGraph G (comp G u c))
    let e := induceEmb G (comp G u c)
    refine ⟨e.put S₀ (fun _ => false), ?_, ?_, ?_⟩
    · intro x hx
      cases hcx : comp G u c x
      · exfalso
        have hin : e.inSet x = false := by simp [e, induceEmb_inSet, hcx]
        rw [e.put_outside S₀ _ hin] at hx
        exact Bool.noConfusion hx
      · rfl
    · apply e.isIndep_put hS₀
      · intro _ _ _ _ _ ⟨hu, _⟩; exact Bool.noConfusion hu
      · intro _ _ _ hu _ _; exact Bool.noConfusion hu
    · rw [← hcard₀, e.card_put]
      have h0 : (List.finRange n).countP (fun x => !e.inSet x && false) = 0 := by simp
      omega
  let sel : Fin n → Fin n → Bool := fun c => Classical.choose (hcomp_exists c)
  have hsel_sub : ∀ c x, sel c x = true → comp G u c x = true :=
    fun c => (Classical.choose_spec (hcomp_exists c)).1
  have hsel_indep : ∀ c, IsIndep G (sel c) :=
    fun c => (Classical.choose_spec (hcomp_exists c)).2.1
  have hsel_card : ∀ c, card (sel c) = alpha (induceGraph G (comp G u c)) :=
    fun c => (Classical.choose_spec (hcomp_exists c)).2.2
  let I : Fin n → Bool := fun x =>
    decide (x ∈ leafNeighborsEdge G u v) || (nontrivNeighborsEdge G u v).any (fun c => sel c x)
  have hI_sub : ∀ x, I x = true → comp G v u x = true := by
    intro x hx
    rcases Bool.or_eq_true _ _ |>.mp hx with hL | hC
    · simp only [decide_eq_true_eq, mem_leafNeighborsEdge] at hL
      exact comp_walkOn_mem (comp_self (G.symm huv))
        (.cons (by simp [G.ne_of_adj huv]) hL.1 (.nil (by simp [hL.2.2])))
    · simp only [List.any_eq_true] at hC
      obtain ⟨c, hc, hcx⟩ := hC
      have hc_mem := mem_nontrivNeighborsEdge.mp hc
      exact comp_sub_edge hT huv hc_mem.1 hc_mem.2.2 (hsel_sub c x hcx)
  have hI_indep : IsIndep G I := by
    intro x y hxy ⟨hx, hy⟩
    rcases Bool.or_eq_true _ _ |>.mp hx with hxL | hxC <;>
    rcases Bool.or_eq_true _ _ |>.mp hy with hyL | hyC
    · simp only [decide_eq_true_eq, mem_leafNeighborsEdge] at hxL hyL
      obtain ⟨w, _, huniq⟩ := (G.deg_eq_one_iff x).mp hxL.2.1
      have hyu : y = u := (huniq y hxy).trans (huniq u (G.symm hxL.1)).symm
      subst hyu
      exact G.loopless y hyL.1
    · simp only [decide_eq_true_eq, mem_leafNeighborsEdge] at hxL
      simp only [List.any_eq_true] at hyC
      obtain ⟨c, _, hcy⟩ := hyC
      have hy_comp := hsel_sub c y hcy
      obtain ⟨w, _, huniq⟩ := (G.deg_eq_one_iff x).mp hxL.2.1
      have hyu : y = u := (huniq y hxy).trans (huniq u (G.symm hxL.1)).symm
      subst hyu
      rw [comp_r_false] at hy_comp
      exact Bool.noConfusion hy_comp
    · simp only [decide_eq_true_eq, mem_leafNeighborsEdge] at hyL
      simp only [List.any_eq_true] at hxC
      obtain ⟨c, _, hcx⟩ := hxC
      have hx_comp := hsel_sub c x hcx
      obtain ⟨w, _, huniq⟩ := (G.deg_eq_one_iff y).mp hyL.2.1
      have hxu : x = u := (huniq x (G.symm hxy)).trans (huniq u (G.symm hyL.1)).symm
      subst hxu
      rw [comp_r_false] at hx_comp
      exact Bool.noConfusion hx_comp
    · simp only [List.any_eq_true] at hxC hyC
      obtain ⟨cx, hcx_mem, hx_sel⟩ := hxC
      obtain ⟨cy, hcy_mem, hy_sel⟩ := hyC
      by_cases hcc : cx = cy
      · subst hcc
        exact hsel_indep cx x y hxy ⟨hx_sel, hy_sel⟩
      · exact comp_no_edge hT (mem_nontrivNeighborsEdge.mp hcx_mem).1
          (mem_nontrivNeighborsEdge.mp hcy_mem).1 hcc
          (hsel_sub cx x hx_sel) (hsel_sub cy y hy_sel) hxy
  have hI_card : card I = (leafNeighborsEdge G u v).length +
      sumNat ((nontrivNeighborsEdge G u v).map (fun c => alpha (induceGraph G (comp G u c)))) := by
    have hdisj : ∀ x ∈ List.finRange n,
        ¬ (decide (x ∈ leafNeighborsEdge G u v) = true ∧
          (nontrivNeighborsEdge G u v).any (fun c => sel c x) = true) := by
      intro x _ ⟨hL, hC⟩
      simp only [decide_eq_true_eq, mem_leafNeighborsEdge] at hL
      simp only [List.any_eq_true] at hC
      obtain ⟨c, hc, hcx⟩ := hC
      have hx_comp := hsel_sub c x hcx
      have hxc : x = c := comp_unique_neighbor hT (mem_nontrivNeighborsEdge.mp hc).1 hx_comp hL.1
      subst hxc
      have hc2 := (mem_nontrivNeighborsEdge.mp hc).2.1
      omega
    have hsp := countP_disjoint_or (fun x => decide (x ∈ leafNeighborsEdge G u v))
      (fun x => (nontrivNeighborsEdge G u v).any (fun c => sel c x)) (fun _ => true)
      (List.finRange n) hdisj
    have hI_eq : card I = (List.finRange n).countP
        (fun x => (decide (x ∈ leafNeighborsEdge G u v) || (nontrivNeighborsEdge G u v).any (fun c => sel c x)) && true) := by
      apply countP_congr; intro x _; simp [I]
    have hL_eq : (List.finRange n).countP (fun x => decide (x ∈ leafNeighborsEdge G u v) && true) =
        (leafNeighborsEdge G u v).length := by
      simpa using countP_leafList_eq (leafNeighborsEdge G u v) (nodup_leafNeighborsEdge G u v)
    have hC_eq : (List.finRange n).countP (fun x => (nontrivNeighborsEdge G u v).any (fun c => sel c x) && true) =
        sumNat ((nontrivNeighborsEdge G u v).map (fun c => alpha (induceGraph G (comp G u c)))) := by
      rw [countP_any_disjoint (nontrivNeighborsEdge G u v) (nodup_nontrivNeighborsEdge G u v) sel]
      · apply congrArg sumNat
        clear hI_indep hI_sub hI_eq hL_eq hsp hdisj
        induction nontrivNeighborsEdge G u v with
        | nil => rfl
        | cons c rest ih =>
          simp only [List.map_cons, ih]
          congr 1
          rw [← hsel_card c]
          apply countP_congr
          intro x _; simp
      · intro c₁ hc₁ c₂ hc₂ hne x ⟨h1, h2⟩
        exact hne (comp_unique hT (mem_nontrivNeighborsEdge.mp hc₁).1
          (mem_nontrivNeighborsEdge.mp hc₂).1 (hsel_sub c₁ x h1) (hsel_sub c₂ x h2))
    rw [hI_eq, hsp, hL_eq, hC_eq]
  let e := induceEmb G (comp G v u)
  have hpull_card : card (e.pull I) = card I := by
    rw [e.card_pull_eq]
    apply countP_congr
    intro x _
    rw [induceEmb_inSet]
    cases hIx : I x
    · simp
    · simp [hI_sub x hIx]
  rw [← hI_card, ← hpull_card]
  exact le_alpha_of_indep (e.isIndep_pull hI_indep)

theorem alpha_eq_at_edge_of_leaves {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v)
    (hsu : 1 ≤ (leafNeighborsEdge G u v).length)
    (hsv : 1 ≤ (leafNeighborsEdge G v u).length) :
    alpha G = (leafNeighborsEdge G u v).length + (leafNeighborsEdge G v u).length +
      sumNat ((nontrivNeighborsEdge G u v).map (fun c => alpha (induceGraph G (comp G u c)))) +
      sumNat ((nontrivNeighborsEdge G v u).map (fun c => alpha (induceGraph G (comp G v c)))) := by
  have hle := alpha_le_at_edge hT huv
  have h0 : ¬ ((leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0) := by
    omega
  simp only [h0, ↓reduceIte, Nat.add_zero] at hle
  have hcomp_exists : ∀ r c : Fin n, ∃ S : Fin n → Bool,
      (∀ x, S x = true → comp G r c x = true) ∧
      IsIndep G S ∧
      card S = alpha (induceGraph G (comp G r c)) := by
    intro r c
    obtain ⟨S₀, hS₀, hcard₀⟩ := exists_indep_of_alpha (induceGraph G (comp G r c))
    let e := induceEmb G (comp G r c)
    refine ⟨e.put S₀ (fun _ => false), ?_, ?_, ?_⟩
    · intro x hx
      cases hcx : comp G r c x
      · exfalso
        have hin : e.inSet x = false := by simp [e, induceEmb_inSet, hcx]
        rw [e.put_outside S₀ _ hin] at hx
        exact Bool.noConfusion hx
      · rfl
    · apply e.isIndep_put hS₀
      · intro _ _ _ _ _ ⟨hu, _⟩; exact Bool.noConfusion hu
      · intro _ _ _ hu _ _; exact Bool.noConfusion hu
    · rw [← hcard₀, e.card_put]
      have h0' : (List.finRange n).countP (fun x => !e.inSet x && false) = 0 := by simp
      omega
  let sel : Fin n → Fin n → Fin n → Bool := fun r c => Classical.choose (hcomp_exists r c)
  have hsel_sub : ∀ r c x, sel r c x = true → comp G r c x = true :=
    fun r c => (Classical.choose_spec (hcomp_exists r c)).1
  have hsel_indep : ∀ r c, IsIndep G (sel r c) :=
    fun r c => (Classical.choose_spec (hcomp_exists r c)).2.1
  have hsel_card : ∀ r c, card (sel r c) = alpha (induceGraph G (comp G r c)) :=
    fun r c => (Classical.choose_spec (hcomp_exists r c)).2.2
  let Iu : Fin n → Bool := fun x =>
    decide (x ∈ leafNeighborsEdge G u v) || (nontrivNeighborsEdge G u v).any (fun c => sel u c x)
  let Iv : Fin n → Bool := fun x =>
    decide (x ∈ leafNeighborsEdge G v u) || (nontrivNeighborsEdge G v u).any (fun c => sel v c x)
  let I : Fin n → Bool := fun x => Iu x || Iv x
  have hIu_sub : ∀ x, Iu x = true → comp G v u x = true := by
    intro x hx
    rcases Bool.or_eq_true _ _ |>.mp hx with hL | hC
    · simp only [decide_eq_true_eq, mem_leafNeighborsEdge] at hL
      exact comp_walkOn_mem (comp_self (G.symm huv))
        (.cons (by simp [G.ne_of_adj huv]) hL.1 (.nil (by simp [hL.2.2])))
    · simp only [List.any_eq_true] at hC
      obtain ⟨c, hc, hcx⟩ := hC
      have hc_mem := mem_nontrivNeighborsEdge.mp hc
      exact comp_sub_edge hT huv hc_mem.1 hc_mem.2.2 (hsel_sub u c x hcx)
  have hIv_sub : ∀ x, Iv x = true → comp G u v x = true := by
    intro x hx
    rcases Bool.or_eq_true _ _ |>.mp hx with hL | hC
    · simp only [decide_eq_true_eq, mem_leafNeighborsEdge] at hL
      exact comp_walkOn_mem (comp_self huv)
        (.cons (by simp [(G.ne_of_adj huv).symm]) hL.1 (.nil (by simp [hL.2.2])))
    · simp only [List.any_eq_true] at hC
      obtain ⟨c, hc, hcx⟩ := hC
      have hc_mem := mem_nontrivNeighborsEdge.mp hc
      exact comp_sub_edge hT (G.symm huv) hc_mem.1 hc_mem.2.2 (hsel_sub v c x hcx)
  have hI_indep : IsIndep G I := by
    have hside_indep : ∀ (a b : Fin n) (_ : G.adj a b) (Ia : Fin n → Bool),
        (Ia = fun x => decide (x ∈ leafNeighborsEdge G a b) ||
          (nontrivNeighborsEdge G a b).any (fun c => sel a c x)) →
        IsIndep G Ia := by
      intro a b _ Ia hIa x y hxy ⟨hx, hy⟩
      rw [hIa] at hx hy
      rcases Bool.or_eq_true _ _ |>.mp hx with hxL | hxC <;>
      rcases Bool.or_eq_true _ _ |>.mp hy with hyL | hyC
      · simp only [decide_eq_true_eq, mem_leafNeighborsEdge] at hxL hyL
        obtain ⟨w, _, huniq⟩ := (G.deg_eq_one_iff x).mp hxL.2.1
        have hya : y = a := (huniq y hxy).trans (huniq a (G.symm hxL.1)).symm
        subst hya
        exact G.loopless y hyL.1
      · simp only [decide_eq_true_eq, mem_leafNeighborsEdge] at hxL
        simp only [List.any_eq_true] at hyC
        obtain ⟨c, _, hcy⟩ := hyC
        have hy_comp := hsel_sub a c y hcy
        obtain ⟨w, _, huniq⟩ := (G.deg_eq_one_iff x).mp hxL.2.1
        have hya : y = a := (huniq y hxy).trans (huniq a (G.symm hxL.1)).symm
        subst hya
        rw [comp_r_false] at hy_comp
        exact Bool.noConfusion hy_comp
      · simp only [decide_eq_true_eq, mem_leafNeighborsEdge] at hyL
        simp only [List.any_eq_true] at hxC
        obtain ⟨c, _, hcx⟩ := hxC
        have hx_comp := hsel_sub a c x hcx
        obtain ⟨w, _, huniq⟩ := (G.deg_eq_one_iff y).mp hyL.2.1
        have hxa : x = a := (huniq x (G.symm hxy)).trans (huniq a (G.symm hyL.1)).symm
        subst hxa
        rw [comp_r_false] at hx_comp
        exact Bool.noConfusion hx_comp
      · simp only [List.any_eq_true] at hxC hyC
        obtain ⟨cx, hcx_mem, hx_sel⟩ := hxC
        obtain ⟨cy, hcy_mem, hy_sel⟩ := hyC
        by_cases hcc : cx = cy
        · subst hcc
          exact hsel_indep a cx x y hxy ⟨hx_sel, hy_sel⟩
        · exact comp_no_edge hT (mem_nontrivNeighborsEdge.mp hcx_mem).1
            (mem_nontrivNeighborsEdge.mp hcy_mem).1 hcc
            (hsel_sub a cx x hx_sel) (hsel_sub a cy y hy_sel) hxy
    have hIu_indep := hside_indep u v huv Iu rfl
    have hIv_indep := hside_indep v u (G.symm huv) Iv rfl
    have hIu_u : Iu u = false := by
      simp only [Iu, Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false]
      refine ⟨fun hm => G.loopless u (mem_leafNeighborsEdge.mp hm).1, fun c _ => ?_⟩
      cases hsc : sel u c u
      · simp
      · exfalso
        have h := hsel_sub u c u hsc
        rw [comp_r_false] at h
        exact Bool.noConfusion h
    have hIv_v : Iv v = false := by
      simp only [Iv, Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false]
      refine ⟨fun hm => G.loopless v (mem_leafNeighborsEdge.mp hm).1, fun c _ => ?_⟩
      cases hsc : sel v c v
      · simp
      · exfalso
        have h := hsel_sub v c v hsc
        rw [comp_r_false] at h
        exact Bool.noConfusion h
    intro x y hxy ⟨hx, hy⟩
    rcases Bool.or_eq_true _ _ |>.mp hx with hxu | hxv <;>
    rcases Bool.or_eq_true _ _ |>.mp hy with hyu | hyv
    · exact hIu_indep x y hxy ⟨hxu, hyu⟩
    · have hpair := comp_edge_only_edge hT huv (hIu_sub x hxu) (hIv_sub y hyv) hxy
      rw [hpair.1, hIu_u] at hxu
      exact Bool.noConfusion hxu
    · have hpair := comp_edge_only_edge hT huv (hIu_sub y hyu) (hIv_sub x hxv) (G.symm hxy)
      rw [hpair.1, hIu_u] at hyu
      exact Bool.noConfusion hyu
    · exact hIv_indep x y hxy ⟨hxv, hyv⟩
  have hside_card : ∀ (a b : Fin n) (_ : G.adj a b) (Ia : Fin n → Bool),
      (Ia = fun x => decide (x ∈ leafNeighborsEdge G a b) ||
        (nontrivNeighborsEdge G a b).any (fun c => sel a c x)) →
      card Ia = (leafNeighborsEdge G a b).length +
        sumNat ((nontrivNeighborsEdge G a b).map (fun c => alpha (induceGraph G (comp G a c)))) := by
    intro a b _ Ia hIa
    have hdisj : ∀ x ∈ List.finRange n,
        ¬ (decide (x ∈ leafNeighborsEdge G a b) = true ∧
          (nontrivNeighborsEdge G a b).any (fun c => sel a c x) = true) := by
      intro x _ ⟨hL, hC⟩
      simp only [decide_eq_true_eq, mem_leafNeighborsEdge] at hL
      simp only [List.any_eq_true] at hC
      obtain ⟨c, hc, hcx⟩ := hC
      have hx_comp := hsel_sub a c x hcx
      have hxc : x = c := comp_unique_neighbor hT (mem_nontrivNeighborsEdge.mp hc).1 hx_comp hL.1
      subst hxc
      have hc2 := (mem_nontrivNeighborsEdge.mp hc).2.1
      omega
    have hsp := countP_disjoint_or (fun x => decide (x ∈ leafNeighborsEdge G a b))
      (fun x => (nontrivNeighborsEdge G a b).any (fun c => sel a c x)) (fun _ => true)
      (List.finRange n) hdisj
    have hI_eq : card Ia = (List.finRange n).countP
        (fun x => (decide (x ∈ leafNeighborsEdge G a b) || (nontrivNeighborsEdge G a b).any (fun c => sel a c x)) && true) := by
      apply countP_congr; intro x _; simp [hIa]
    have hL_eq : (List.finRange n).countP (fun x => decide (x ∈ leafNeighborsEdge G a b) && true) =
        (leafNeighborsEdge G a b).length := by
      simpa using countP_leafList_eq (leafNeighborsEdge G a b) (nodup_leafNeighborsEdge G a b)
    have hC_eq : (List.finRange n).countP (fun x => (nontrivNeighborsEdge G a b).any (fun c => sel a c x) && true) =
        sumNat ((nontrivNeighborsEdge G a b).map (fun c => alpha (induceGraph G (comp G a c)))) := by
      rw [countP_any_disjoint (nontrivNeighborsEdge G a b) (nodup_nontrivNeighborsEdge G a b) (sel a)]
      · apply congrArg sumNat
        clear hI_eq hL_eq hsp hdisj hIa Ia hI_indep hIu_sub hIv_sub
        induction nontrivNeighborsEdge G a b with
        | nil => rfl
        | cons c rest ih =>
          simp only [List.map_cons, ih]
          congr 1
          rw [← hsel_card a c]
          apply countP_congr
          intro x _; simp
      · intro c₁ hc₁ c₂ hc₂ hne x ⟨h1, h2⟩
        exact hne (comp_unique hT (mem_nontrivNeighborsEdge.mp hc₁).1
          (mem_nontrivNeighborsEdge.mp hc₂).1 (hsel_sub a c₁ x h1) (hsel_sub a c₂ x h2))
    rw [hI_eq, hsp, hL_eq, hC_eq]
  have hI_card : card I = (leafNeighborsEdge G u v).length + (leafNeighborsEdge G v u).length +
      sumNat ((nontrivNeighborsEdge G u v).map (fun c => alpha (induceGraph G (comp G u c)))) +
      sumNat ((nontrivNeighborsEdge G v u).map (fun c => alpha (induceGraph G (comp G v c)))) := by
    have hdisj : ∀ x ∈ List.finRange n, ¬ (Iu x = true ∧ Iv x = true) := by
      intro x _ ⟨hx1, hx2⟩
      exact comp_edge_disjoint hT huv x ⟨hIu_sub x hx1, hIv_sub x hx2⟩
    have hsp := countP_disjoint_or Iu Iv (fun _ => true) (List.finRange n) hdisj
    have h1 : card I = (List.finRange n).countP (fun x => (Iu x || Iv x) && true) := by
      apply countP_congr; intro x _; simp [I]
    have h2 : (List.finRange n).countP (fun x => Iu x && true) = card Iu := by
      apply countP_congr; intro x _; simp
    have h3 : (List.finRange n).countP (fun x => Iv x && true) = card Iv := by
      apply countP_congr; intro x _; simp
    rw [h1, hsp, h2, h3, hside_card u v huv Iu rfl, hside_card v u (G.symm huv) Iv rfl]
    omega
  have hge := le_alpha_of_indep hI_indep
  rw [hI_card] at hge
  omega

end Problem13
