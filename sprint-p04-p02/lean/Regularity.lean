/-
Regularity.lean: Standalone Lean 4.36 formalization of Finite Automata (DFA / FinDFA),
the Myhill–Nerode Infinite Separating Family Theorem, and Regular Language Closure Lemmas.
Zero sorry, zero native_decide, standard axioms only.
-/

namespace Regularity

/-- A deterministic finite automaton over alphabet `α` with state type `Q`. -/
structure DFA (α : Type) (Q : Type) where
  init : Q
  step : Q → α → Q
  accept : Q → Bool

/-- A `Fin n`-indexed DFA, avoiding Mathlib's `Fintype`. -/
abbrev FinDFA (α : Type) (n : Nat) := DFA α (Fin n)

namespace DFA

def run {α Q : Type} (d : DFA α Q) (q : Q) (w : List α) : Q :=
  w.foldl d.step q

def eval {α Q : Type} (d : DFA α Q) (w : List α) : Q :=
  d.run d.init w

def accepts {α Q : Type} (d : DFA α Q) (w : List α) : Prop :=
  d.accept (d.eval w) = true

theorem run_nil {α Q : Type} (d : DFA α Q) (q : Q) :
    d.run q [] = q := rfl

theorem run_cons {α Q : Type} (d : DFA α Q) (q : Q) (a : α) (w : List α) :
    d.run q (a :: w) = d.run (d.step q a) w := rfl

theorem run_append {α Q : Type} (d : DFA α Q) (q : Q) (u v : List α) :
    d.run q (u ++ v) = d.run (d.run q u) v :=
  List.foldl_append

theorem eval_append {α Q : Type} (d : DFA α Q) (u v : List α) :
    d.eval (u ++ v) = d.run (d.eval u) v :=
  List.foldl_append

end DFA

/-- A language `L : List α → Prop` is regular if it is recognized by a `FinDFA α n` for some `n`. -/
def Regular {α : Type} (L : List α → Prop) : Prop :=
  ∃ n : Nat, ∃ d : FinDFA α n, ∀ w : List α, L w ↔ d.accepts w

/-- Pigeonhole principle for `Fin (n + 1) → Fin n`. -/
theorem fin_pigeonhole : ∀ {n : Nat} (f : Fin (n + 1) → Fin n),
    ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j
  | 0, f => absurd (f ⟨0, Nat.zero_lt_succ 0⟩).isLt (Nat.not_lt_zero _)
  | n + 1, f => by
    by_cases h2 : ∃ a b : Fin (n + 2), a ≠ b ∧ (f a).val = n ∧ (f b).val = n
    · obtain ⟨a, b, hab, ha, hb⟩ := h2
      exact ⟨a, b, hab, Fin.ext (ha.trans hb.symm)⟩
    · by_cases h1 : ∃ k : Fin (n + 2), (f k).val = n
      · obtain ⟨k, hk⟩ := h1
        have huniq : ∀ x : Fin (n + 2), x ≠ k → (f x).val < n := by
          intro x hxk
          have hlt := (f x).isLt
          have hne : (f x).val ≠ n := fun hxn => h2 ⟨x, k, hxk, hxn, hk⟩
          omega
        let lift (i : Fin (n + 1)) : Fin (n + 2) :=
          if i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
        have hlift_val : ∀ i : Fin (n + 1),
            (lift i).val = if i.val < k.val then i.val else i.val + 1 := by
          intro i
          dsimp [lift]
          split <;> rfl
        have hlift_ne : ∀ i : Fin (n + 1), lift i ≠ k := by
          intro i heq
          have hv := congrArg Fin.val heq
          rw [hlift_val i] at hv
          split at hv <;> omega
        have hlift_inj : ∀ i j : Fin (n + 1), lift i = lift j → i = j := by
          intro i j heq
          have hv := congrArg Fin.val heq
          rw [hlift_val i, hlift_val j] at hv
          apply Fin.ext
          split at hv <;> split at hv <;> omega
        let g : Fin (n + 1) → Fin n := fun i =>
          ⟨(f (lift i)).val, huniq (lift i) (hlift_ne i)⟩
        obtain ⟨i, j, hij, hfg⟩ := fin_pigeonhole g
        refine ⟨lift i, lift j, fun heq => hij (hlift_inj i j heq), Fin.ext ?_⟩
        have hv : (g i).val = (g j).val := congrArg Fin.val hfg
        exact hv
      · let lift (i : Fin (n + 1)) : Fin (n + 2) := ⟨i.val, by omega⟩
        have hlt : ∀ i : Fin (n + 1), (f (lift i)).val < n := by
          intro i
          have h1' := (f (lift i)).isLt
          have hne : (f (lift i)).val ≠ n := fun h => h1 ⟨lift i, h⟩
          omega
        let g : Fin (n + 1) → Fin n := fun i => ⟨(f (lift i)).val, hlt i⟩
        obtain ⟨i, j, hij, hfg⟩ := fin_pigeonhole g
        refine ⟨lift i, lift j, fun heq => hij (Fin.ext (by
          have hv := congrArg Fin.val heq
          exact hv)), Fin.ext ?_⟩
        have hv : (g i).val = (g j).val := congrArg Fin.val hfg
        exact hv

/-- Myhill–Nerode Infinite Separating Family Theorem:
if an infinite family of prefixes `u i` is pairwise separated by suffixes `w i j`,
then `L` is not regular. -/
theorem not_regular_of_separating_family {α : Type} {L : List α → Prop}
    (u : Nat → List α) (w : Nat → Nat → List α)
    (hsep : ∀ i j, i ≠ j → (L (u i ++ w i j) ↔ ¬ L (u j ++ w i j))) :
    ¬ Regular L := by
  rintro ⟨n, d, hL⟩
  let f : Fin (n + 1) → Fin n := fun i => d.eval (u i.val)
  obtain ⟨i, j, hij, heq⟩ := fin_pigeonhole f
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hev : d.eval (u i.val ++ w i.val j.val) = d.eval (u j.val ++ w i.val j.val) := by
    rw [DFA.eval_append, DFA.eval_append]
    exact congrArg (fun q => d.run q (w i.val j.val)) heq
  have hacc : d.accepts (u i.val ++ w i.val j.val) ↔ d.accepts (u j.val ++ w i.val j.val) := by
    simp only [DFA.accepts, hev]
  have hiff : L (u i.val ++ w i.val j.val) ↔ L (u j.val ++ w i.val j.val) :=
    (hL _).trans (hacc.trans (hL _).symm)
  have hnot := hsep i.val j.val hne
  have h1 : L (u j.val ++ w i.val j.val) ↔ ¬ L (u j.val ++ w i.val j.val) :=
    hiff.symm.trans hnot
  have hn : ¬ L (u j.val ++ w i.val j.val) := fun hj => h1.mp hj hj
  exact hn (h1.mpr hn)

/-- Triangular separating family corollary:
if `u i ++ w i ∈ L` for all `i` and `u j ++ w i ∉ L` for all `j < i`, then `L` is not regular. -/
theorem not_regular_of_triangular_separating_family {α : Type} {L : List α → Prop}
    (u w : Nat → List α)
    (hpos : ∀ i, L (u i ++ w i))
    (hneg : ∀ i j, j < i → ¬ L (u j ++ w i)) :
    ¬ Regular L := by
  apply not_regular_of_separating_family u (fun i j => if j < i then w i else w j)
  intro i j hij
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · have hnot : ¬ (j < i) := by omega
    simp only [hnot, ite_false]
    constructor
    · intro h1; exact absurd h1 (hneg j i hlt)
    · intro hnj; exact absurd (hpos j) hnj
  · simp only [hgt, ite_true]
    constructor
    · intro _; exact hneg i j hgt
    · intro _; exact hpos i

/-- Closure under complement. -/
theorem Regular.compl {α : Type} {L : List α → Prop} (hL : Regular L) :
    Regular (fun w => ¬ L w) := by
  obtain ⟨n, d, h⟩ := hL
  refine ⟨n, ⟨d.init, d.step, fun q => !(d.accept q)⟩, fun w => ?_⟩
  have hrun : (DFA.mk d.init d.step (fun q => !(d.accept q))).eval w = d.eval w := rfl
  simp only [DFA.accepts, hrun, Bool.not_eq_true']
  rw [h w]
  simp [DFA.accepts]

/-- Closure under `flatMap` preimage (homomorphic preimage). -/
theorem Regular.preimage_flatMap {α β : Type} {L : List β → Prop}
    (g : α → List β) (hL : Regular L) :
    Regular (fun w => L (w.flatMap g)) := by
  obtain ⟨n, d, h⟩ := hL
  let d' : FinDFA α n := ⟨d.init, fun q a => d.run q (g a), d.accept⟩
  refine ⟨n, d', fun w => ?_⟩
  have heval : ∀ (q : Fin n) (u : List α), d'.run q u = d.run q (u.flatMap g) := by
    intro q u
    induction u generalizing q with
    | nil => rfl
    | cons a u ih =>
      simp only [DFA.run, List.foldl_cons, List.flatMap_cons, List.foldl_append] at ih ⊢
      exact ih (d.run q (g a))
  have h1 : d'.eval w = d.eval (w.flatMap g) := heval d.init w
  have h2 : d'.accepts w ↔ d.accepts (w.flatMap g) := by
    simp only [DFA.accepts, h1]; rfl
  exact (h (w.flatMap g)).trans h2.symm

/-- Closure under letter-map preimage. -/
theorem Regular.preimage_map {α β : Type} {L : List β → Prop}
    (f : α → β) (hL : Regular L) :
    Regular (fun w => L (w.map f)) := by
  have h := Regular.preimage_flatMap (fun a => [f a]) hL
  have hflat : ∀ w : List α, w.flatMap (fun a => [f a]) = w.map f := by
    intro w
    induction w with
    | nil => rfl
    | cons a u ih => simp [List.flatMap_cons, ih]
  simpa only [hflat] using h

/-- Closure under left quotient (fixing a prefix `pfx`). -/
theorem Regular.leftQuotient {α : Type} {L : List α → Prop}
    (pfx : List α) (hL : Regular L) :
    Regular (fun w => L (pfx ++ w)) := by
  obtain ⟨n, d, h⟩ := hL
  let d' : FinDFA α n := ⟨d.eval pfx, d.step, d.accept⟩
  refine ⟨n, d', fun w => ?_⟩
  have h1 : d'.eval w = d.eval (pfx ++ w) := by
    change d.run (d.eval pfx) w = d.eval (pfx ++ w)
    exact (DFA.eval_append d pfx w).symm
  have h2 : d'.accepts w ↔ d.accepts (pfx ++ w) := by
    simp only [DFA.accepts, h1]; rfl
  exact (h (pfx ++ w)).trans h2.symm

/-- Closure under right quotient (fixing a suffix `sfx`). -/
theorem Regular.rightQuotient {α : Type} {L : List α → Prop}
    (sfx : List α) (hL : Regular L) :
    Regular (fun w => L (w ++ sfx)) := by
  obtain ⟨n, d, h⟩ := hL
  let d' : FinDFA α n := ⟨d.init, d.step, fun q => d.accept (d.run q sfx)⟩
  refine ⟨n, d', fun w => ?_⟩
  have h1 : d'.eval w = d.eval w := rfl
  have h2 : d'.accepts w ↔ d.accepts (w ++ sfx) := by
    simp only [DFA.accepts, h1, DFA.eval_append]; rfl
  exact (h (w ++ sfx)).trans h2.symm

/-- Closure under intersection (product construction on `Fin (n₁ * n₂)`). -/
theorem Regular.inter {α : Type} {L₁ L₂ : List α → Prop}
    (h₁ : Regular L₁) (h₂ : Regular L₂) :
    Regular (fun w => L₁ w ∧ L₂ w) := by
  obtain ⟨n₁, d₁, H₁⟩ := h₁
  obtain ⟨n₂, d₂, H₂⟩ := h₂
  have hn₁ : 0 < n₁ := Nat.lt_of_le_of_lt (Nat.zero_le _) d₁.init.isLt
  have hn₂ : 0 < n₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) d₂.init.isLt
  let enc (q₁ : Fin n₁) (q₂ : Fin n₂) : Fin (n₁ * n₂) :=
    ⟨q₁.val * n₂ + q₂.val, by
      have hq₁ : q₁.val + 1 ≤ n₁ := q₁.isLt
      have hmul : (q₁.val + 1) * n₂ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ hq₁
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega⟩
  let dec₁ (k : Fin (n₁ * n₂)) : Fin n₁ :=
    ⟨k.val / n₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm n₁ n₂))⟩
  let dec₂ (k : Fin (n₁ * n₂)) : Fin n₂ :=
    ⟨k.val % n₂, Nat.mod_lt k.val hn₂⟩
  have hdec₁ : ∀ q₁ q₂, dec₁ (enc q₁ q₂) = q₁ := by
    intro q₁ q₂
    apply Fin.ext
    dsimp [dec₁, enc]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn₂, Nat.div_eq_of_lt q₂.isLt, Nat.zero_add]
  have hdec₂ : ∀ q₁ q₂, dec₂ (enc q₁ q₂) = q₂ := by
    intro q₁ q₂
    apply Fin.ext
    dsimp [dec₂, enc]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q₂.isLt]
  let d : FinDFA α (n₁ * n₂) :=
    ⟨enc d₁.init d₂.init,
     fun k a => enc (d₁.step (dec₁ k) a) (d₂.step (dec₂ k) a),
     fun k => d₁.accept (dec₁ k) && d₂.accept (dec₂ k)⟩
  refine ⟨n₁ * n₂, d, fun w => ?_⟩
  have hrun : ∀ (q₁ : Fin n₁) (q₂ : Fin n₂) (u : List α),
      d.run (enc q₁ q₂) u = enc (d₁.run q₁ u) (d₂.run q₂ u) := by
    intro q₁ q₂ u
    induction u generalizing q₁ q₂ with
    | nil => rfl
    | cons a u ih =>
      simp only [DFA.run, List.foldl_cons] at ih ⊢
      have hstep : d.step (enc q₁ q₂) a = enc (d₁.step q₁ a) (d₂.step q₂ a) := by
        dsimp [d]
        rw [hdec₁, hdec₂]
      rw [hstep]
      exact ih (d₁.step q₁ a) (d₂.step q₂ a)
  have hev : d.eval w = enc (d₁.eval w) (d₂.eval w) := hrun d₁.init d₂.init w
  have hacc : d.accepts w ↔ d₁.accepts w ∧ d₂.accepts w := by
    simp only [DFA.accepts, hev]
    change (d₁.accept (dec₁ (enc (d₁.eval w) (d₂.eval w))) &&
      d₂.accept (dec₂ (enc (d₁.eval w) (d₂.eval w)))) = true ↔ _
    rw [hdec₁, hdec₂, Bool.and_eq_true]
  exact ⟨fun ⟨hL₁, hL₂⟩ => hacc.mpr ⟨(H₁ w).mp hL₁, (H₂ w).mp hL₂⟩,
         fun ha => let ⟨ha₁, ha₂⟩ := hacc.mp ha; ⟨(H₁ w).mpr ha₁, (H₂ w).mpr ha₂⟩⟩

/-- Closure under union. -/
theorem Regular.union {α : Type} {L₁ L₂ : List α → Prop}
    (h₁ : Regular L₁) (h₂ : Regular L₂) :
    Regular (fun w => L₁ w ∨ L₂ w) := by
  have hc := Regular.compl (Regular.inter (Regular.compl h₁) (Regular.compl h₂))
  have heq : ∀ w, (¬ (¬ L₁ w ∧ ¬ L₂ w)) ↔ (L₁ w ∨ L₂ w) := by
    intro w; by_cases hL1 : L₁ w <;> by_cases hL2 : L₂ w <;> simp [hL1, hL2]
  obtain ⟨n, d, hd⟩ := hc
  exact ⟨n, d, fun w => (heq w).symm.trans (hd w)⟩

/-- Helper: non-empty word predicate is regular (2-state DFA). -/
theorem regular_ne_nil (α : Type) : Regular (fun w : List α => w ≠ []) := by
  let d : FinDFA α 2 := ⟨⟨0, by omega⟩, fun _ _ => ⟨1, by omega⟩, fun q => q.val == 1⟩
  refine ⟨2, d, fun w => ?_⟩
  cases w with
  | nil =>
    simp [DFA.accepts, DFA.eval, DFA.run, d]
  | cons a u =>
    have hconst : ∀ (q : Fin 2) (l : List α), d.run q l = if l = [] then q else ⟨1, by omega⟩ := by
      intro q l
      induction l generalizing q with
      | nil => rfl
      | cons b l ih =>
        simp only [DFA.run_cons, ih]
        cases l <;> rfl
    simp only [ne_eq, List.cons_ne_nil, not_false_eq_true, true_iff, DFA.accepts, DFA.eval,
      DFA.run_cons]
    change (((d.run ⟨1, by omega⟩ u).val == 1) = true)
    rw [hconst ⟨1, by omega⟩ u]
    split <;> rfl

private def encodeBits : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f =>
    (f 0).toNat +
      2 * encodeBits n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private theorem encodeBits_lt : ∀ (n : Nat) (f : Fin n → Bool), encodeBits n f < 2 ^ n
  | 0, _ => by simp [encodeBits]
  | n + 1, f => by
    have ih := encodeBits_lt n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    simp only [encodeBits, Nat.pow_succ]
    cases f 0 <;> simp [Bool.toNat] <;> omega

private def decodeBits (n : Nat) (m : Nat) (i : Fin n) : Bool :=
  (m / 2 ^ i.val) % 2 == 1

private theorem decodeBits_encodeBits : ∀ (n : Nat) (f : Fin n → Bool) (i : Fin n),
    decodeBits n (encodeBits n f) i = f i
  | 0, _, i => absurd i.isLt (Nat.not_lt_zero _)
  | n + 1, f, i => by
    cases hi : i.val with
    | zero =>
      have hi0 : i = 0 := Fin.ext hi
      rw [hi0]
      dsimp [decodeBits, encodeBits]
      rw [Nat.div_one]
      cases hb : f 0 <;> simp [Bool.toNat]
    | succ k =>
      have hik : i = ⟨k + 1, hi ▸ i.isLt⟩ := Fin.ext hi
      rw [hik]
      dsimp [decodeBits, encodeBits]
      have hdiv2 : ((f 0).toNat +
          2 * encodeBits n (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) / 2 =
          encodeBits n (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
        cases f 0 <;> simp [Bool.toNat] <;> omega
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul, hdiv2]
      have ih := decodeBits_encodeBits n
        (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        ⟨k, by have := i.isLt; omega⟩
      simpa [decodeBits] using ih

/-- Explicit-state reversal DFA construction on `Fin (2 ^ n)`. -/
theorem reverse_pow2 {α : Type} {L : List α → Prop} {n : Nat}
    (d : FinDFA α n) (H : ∀ w, L w ↔ d.accepts w) :
    ∃ d' : FinDFA α (2 ^ n), ∀ w, L w.reverse ↔ d'.accepts w := by
  let stepPred (f : Fin n → Bool) (a : α) (q : Fin n) : Bool := f (d.step q a)
  let d' : FinDFA α (2 ^ n) :=
    ⟨⟨encodeBits n d.accept, encodeBits_lt n d.accept⟩,
     fun m a => ⟨encodeBits n (stepPred (decodeBits n m.val) a),
                 encodeBits_lt n _⟩,
     fun m => decodeBits n m.val d.init⟩
  refine ⟨d', fun w => ?_⟩
  have hpred : ∀ (u : List α) (f : Fin n → Bool) (q : Fin n),
      decodeBits n (d'.run ⟨encodeBits n f, encodeBits_lt n f⟩ u).val q =
        f (d.run q u.reverse) := by
    intro u
    induction u with
    | nil =>
      intro f q
      simp only [DFA.run_nil, List.reverse_nil, decodeBits_encodeBits]
    | cons a u ih =>
      intro f q
      simp only [DFA.run_cons, List.reverse_cons, DFA.run_append]
      have hstep : d'.step ⟨encodeBits n f, encodeBits_lt n f⟩ a =
          ⟨encodeBits n (stepPred f a), encodeBits_lt n (stepPred f a)⟩ := by
        dsimp [d']
        congr 1
        apply congrArg (encodeBits n)
        funext r
        dsimp [stepPred]
        rw [decodeBits_encodeBits]
      rw [hstep, ih (stepPred f a) q]
      rfl
  have hacc : d'.accepts w ↔ d.accepts w.reverse := by
    change decodeBits n (d'.eval w).val d.init = true ↔ d.accept (d.eval w.reverse) = true
    have h0 := hpred w d.accept d.init
    change decodeBits n (d'.eval w).val d.init = d.accept (d.eval w.reverse) at h0
    rw [h0]
  exact (H w.reverse).trans hacc.symm

/-- Closure under word reversal (backward-transition subset DFA on `Fin (2 ^ n)`). -/
theorem Regular.reverse {α : Type} {L : List α → Prop} (hL : Regular L) :
    Regular (fun w => L w.reverse) := by
  obtain ⟨n, d, H⟩ := hL
  obtain ⟨d', hd'⟩ := reverse_pow2 d H
  exact ⟨2 ^ n, d', hd'⟩

/-- Equivalence of regularity for extensionally equal languages. -/
theorem Regular.iff_of_ext {α : Type} {L₁ L₂ : List α → Prop}
    (h : ∀ w, L₁ w ↔ L₂ w) : Regular L₁ ↔ Regular L₂ := by
  constructor
  · rintro ⟨n, d, hd⟩
    exact ⟨n, d, fun w => (h w).symm.trans (hd w)⟩
  · rintro ⟨n, d, hd⟩
    exact ⟨n, d, fun w => (h w).trans (hd w)⟩

/-- Equivalence of regularity under an alphabet bijection. -/
theorem regular_iff_map_bij {α β : Type} {L : List β → Prop}
    (f : α → β) (g : β → α)
    (hfg : ∀ b, f (g b) = b) :
    Regular L ↔ Regular (fun w : List α => L (w.map f)) := by
  constructor
  · exact Regular.preimage_map f
  · intro h
    have h1 := Regular.preimage_map g h
    have hmap : ∀ w : List β, (w.map g).map f = w := by
      intro w
      induction w with
      | nil => rfl
      | cons b u ih => simp [hfg b, ih]
    exact (Regular.iff_of_ext (fun w => by simp [hmap w])).mp h1

#print axioms not_regular_of_separating_family
#print axioms not_regular_of_triangular_separating_family
#print axioms Regular.inter
#print axioms Regular.compl
#print axioms Regular.preimage_flatMap
#print axioms Regular.preimage_map
#print axioms Regular.reverse

end Regularity
