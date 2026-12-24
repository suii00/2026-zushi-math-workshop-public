import Mathlib

/-!
# Gale's Nim: normalized four-pile words and a residual lower bound

The general DFA argument is independent of the procedure used to compute Gale's
Nim.  Continuations range over *words*, so no premise equates prefix lengths.

The game is formalized directly from single-pile decreasing moves.  In
particular, no XOR formula for four-pile positions is used.
-/

namespace Gale

universe u v w

/-- A quadruple, used both for bit columns and for piles. -/
structure Quad (α : Type u) where
  a : α
  b : α
  c : α
  d : α
deriving DecidableEq, Repr

abbrev Column := Quad Bool
abbrev Word := List Column
abbrev Pos := Quad Nat

/-- The value of one little-endian input column. -/
def columnValue (c : Column) : Pos :=
  ⟨cond c.a 1 0, cond c.b 1 0, cond c.c 1 0, cond c.d 1 0⟩

/-- Decode a little-endian word, reading its first column as bit zero. -/
def decode : Word → Pos
  | [] => ⟨0, 0, 0, 0⟩
  | c :: cs =>
      let x := decode cs
      let y := columnValue c
      ⟨y.a + 2 * x.a, y.b + 2 * x.b, y.c + 2 * x.c, y.d + 2 * x.d⟩

/-- Concatenating words appends higher digits, regardless of either word's
length.  This is the arithmetic counterpart of sharing one suffix between
prefixes of different widths. -/
theorem decode_append (p s : Word) :
    decode (p ++ s) =
      ⟨(decode p).a + 2 ^ p.length * (decode s).a,
       (decode p).b + 2 ^ p.length * (decode s).b,
       (decode p).c + 2 ^ p.length * (decode s).c,
       (decode p).d + 2 ^ p.length * (decode s).d⟩ := by
  induction p with
  | nil => simp [decode]
  | cons c p ih =>
      cases c with
      | mk a b c d =>
          simp [decode, columnValue, ih, pow_succ] ; ring_nf ; simp

/-- Positive, nondecreasing piles.  The published construction uses a subset
with strict increase; its input language is stated for ascending piles. -/
def PositiveSorted (x : Pos) : Prop :=
  0 < x.a ∧ x.a ≤ x.b ∧ x.b ≤ x.c ∧ x.c ≤ x.d

/-- The common highest column has at least one nonzero bit. -/
def topNonzero (w : Word) : Bool :=
  match w.getLast? with
  | none => false
  | some c => c.a || c.b || c.c || c.d

/-- Exactly the normalization used for the DFA input words. -/
def NormalWord (w : Word) : Prop :=
  w ≠ [] ∧ PositiveSorted (decode w) ∧ topNonzero w = true

instance (w : Word) : Decidable (NormalWord w) := by
  unfold NormalWord PositiveSorted
  infer_instance

/-- A deterministic automaton has no length restriction on its states or on
its transition relation. -/
structure DFA (α : Type u) where
  State : Type v
  start : State
  step : State → α → State
  accept : State → Prop

namespace DFA

variable {α : Type u} (M : DFA α)

def run (w : List α) : M.State := List.foldl M.step M.start w

def Accepts (w : List α) : Prop := M.accept (M.run w)

@[simp] theorem run_append (p s : List α) :
    M.run (p ++ s) = List.foldl M.step (M.run p) s := by
  simp [run, List.foldl_append]

/-- Equal prefix states force equal answers after every common continuation.
There is deliberately no `p.length = q.length` premise. -/
theorem accepts_append_of_run_eq {p q : List α} (h : M.run p = M.run q)
    (s : List α) : M.Accepts (p ++ s) ↔ M.Accepts (q ++ s) := by
  simp [Accepts, h]

theorem state_ne_of_residual_ne {p q : List α} {S : List (List α)}
    (h : ∃ s ∈ S, ¬ (M.Accepts (p ++ s) ↔ M.Accepts (q ++ s))) :
    M.run p ≠ M.run q := by
  intro hpq
  obtain ⟨s, _, hs⟩ := h
  exact hs (M.accepts_append_of_run_eq hpq s)

/-- Residual distinguishability over a common suffix set gives an injection
into *all* states, not merely accepting states.  Prefixes may have different
lengths and `[Fintype M.State]` also counts unreachable states. -/
theorem card_le_of_residual_ne {ι : Type w} [Fintype ι] [Fintype M.State]
    (pre : ι → List α) (S : List (List α))
    (h : ∀ i j, i ≠ j → ∃ s ∈ S,
      ¬ (M.Accepts (pre i ++ s) ↔ M.Accepts (pre j ++ s))) :
    Fintype.card ι ≤ Fintype.card M.State := by
  apply Fintype.card_le_of_injective (fun i => M.run (pre i))
  intro i j hij
  by_contra hne
  exact M.state_ne_of_residual_ne (h i j hne) hij

end DFA

/-- All four piles of a position, in their labeled (not re-sorted) order. -/
def piles (x : Pos) : List Nat := [x.a, x.b, x.c, x.d]

def mass (x : Pos) : Nat := x.a + x.b + x.c + x.d

/-- The game ends when at most one pile is nonempty. -/
def Terminal (x : Pos) : Prop := (piles x).countP (fun n => 0 < n) ≤ 1

/-- Arithmetic one-pile decrease, which is also defined at terminal tuples. -/
def RawDecrease (x y : Pos) : Prop :=
  (∃ a' < x.a, y = ⟨a', x.b, x.c, x.d⟩) ∨
  (∃ b' < x.b, y = ⟨x.a, b', x.c, x.d⟩) ∨
  (∃ c' < x.c, y = ⟨x.a, x.b, c', x.d⟩) ∨
  (∃ d' < x.d, y = ⟨x.a, x.b, x.c, d'⟩)

/-- A legal move additionally requires that the game has not stopped. -/
def Move (x y : Pos) : Prop := ¬ Terminal x ∧ RawDecrease x y

/-- The executable list of raw decreases.  Away from `Terminal`, these are exactly legal moves. -/
def moves (x : Pos) : List Pos :=
  (List.range x.a).map (fun a => ⟨a, x.b, x.c, x.d⟩) ++
  (List.range x.b).map (fun b => ⟨x.a, b, x.c, x.d⟩) ++
  (List.range x.c).map (fun c => ⟨x.a, x.b, c, x.d⟩) ++
  (List.range x.d).map (fun d => ⟨x.a, x.b, x.c, d⟩)

theorem mem_moves_iff (x y : Pos) : y ∈ moves x ↔ RawDecrease x y := by
  simp [moves, RawDecrease, eq_comm]

theorem mass_lt_of_raw {x y : Pos} (h : RawDecrease x y) : mass y < mass x := by
  rcases h with ⟨a', ha, rfl⟩ | ⟨b', hb, rfl⟩ | ⟨c', hc, rfl⟩ | ⟨d', hd, rfl⟩ <;>
    simp [mass] <;> omega

theorem mass_lt_of_move {x y : Pos} (h : Move x y) : mass y < mass x :=
  mass_lt_of_raw h.2

/-- True previous-player-winning (`P`) positions, by well-founded recursion on
the total number of stones.  `Losing_unfold` below exposes the legal-move
recurrence; no four-pile XOR formula occurs. -/
noncomputable def Losing (x : Pos) : Prop :=
  (measure mass).wf.fix
    (fun x rec => Terminal x ∨ ∀ y, (hy : mass y < mass x) → Move x y → ¬ rec y hy) x

theorem Losing_unfold (x : Pos) :
    Losing x ↔ Terminal x ∨ ∀ y, mass y < mass x → Move x y → ¬ Losing y := by
  unfold Losing
  rw [WellFounded.fix_eq]

/-- A DFA decides precisely the `P` positions among normalized words. -/
def Correct (M : DFA Column) : Prop :=
  ∀ w : Word, NormalWord w → (M.Accepts w ↔ Losing (decode w))

/-- The source-to-automaton part of the lower bound.  All normalization and
all game residuals are explicit premises here; the general DFA theorem above
has neither premise. -/
theorem card_le_of_gale_residual_ne {ι : Type w} [Fintype ι]
    {M : DFA Column} [Fintype M.State]
    (hM : Correct M) (pre : ι → Word) (S : List Word)
    (hnormal : ∀ i, ∀ s ∈ S, NormalWord (pre i ++ s))
    (hresidual : ∀ i j, i ≠ j → ∃ s ∈ S,
      ¬ (Losing (decode (pre i ++ s)) ↔ Losing (decode (pre j ++ s)))) :
    Fintype.card ι ≤ Fintype.card M.State := by
  apply M.card_le_of_residual_ne pre S
  intro i j hij
  obtain ⟨s, hs, hne⟩ := hresidual i j hij
  refine ⟨s, hs, ?_⟩
  rw [hM _ (hnormal i s hs), hM _ (hnormal j s hs)]
  exact hne

/-- Boolean form of `Terminal`. -/
def terminal (x : Pos) : Bool := (piles x).countP (fun n => 0 < n) ≤ 1

theorem terminal_eq_true (x : Pos) : terminal x = true ↔ Terminal x := by
  simp [terminal, Terminal]

theorem terminal_eq_false (x : Pos) : terminal x = false ↔ ¬ Terminal x := by
  constructor
  · intro hx ht
    have htrue := (terminal_eq_true x).2 ht
    rw [hx] at htrue
    contradiction
  · intro ht
    apply Bool.eq_false_iff.2
    intro hx
    exact ht ((terminal_eq_true x).1 hx)

/-- The bounded coordinate box used by the concrete certificate. -/
def InBox (B : Nat) (x : Pos) : Prop :=
  x.a ≤ B ∧ x.b ≤ B ∧ x.c ≤ B ∧ x.d ≤ B

instance (B : Nat) (x : Pos) : Decidable (InBox B x) := by
  unfold InBox
  infer_instance

theorem InBox.of_raw {B : Nat} {x y : Pos} (hx : InBox B x) (hxy : RawDecrease x y) :
    InBox B y := by
  rcases hxy with ⟨a', ha, rfl⟩ | ⟨b', hb, rfl⟩ | ⟨c', hc, rfl⟩ | ⟨d', hd, rfl⟩ <;>
    simp_all [InBox] <;> omega

theorem InBox.of_move {B : Nat} {x y : Pos} (hx : InBox B x) (hxy : Move x y) :
    InBox B y := InBox.of_raw hx hxy.2

/-- A candidate Boolean table obeys the actual legal-move recurrence through
`B`.  This is a specification, not a claim assumed about any particular table. -/
def FollowsRecurrence (value : Pos → Bool) (B : Nat) : Prop :=
  ∀ x, InBox B x →
    value x = if terminal x then true else (moves x).all (fun y => ! value y)

/-- Soundness of any bounded table obeying the recurrence.  The proof uses
strong induction on the total number of stones, so it does not trust the
algorithm which produced the table. -/
theorem value_correct_of_follows {value : Pos → Bool} {B : Nat}
    (hrec : FollowsRecurrence value B) :
    ∀ n x, mass x = n → InBox B x → (value x = true ↔ Losing x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro x hmx hx
      rw [Losing_unfold]
      by_cases ht : Terminal x
      · have htb : terminal x = true := (terminal_eq_true x).2 ht
        simp [hrec x hx, htb, ht]
      · have htb : terminal x = false := (terminal_eq_false x).2 ht
        have hall : (value x = true) ↔ ∀ y, RawDecrease x y → value y = false := by
          rw [hrec x hx]
          simp [htb, mem_moves_iff]
        simp only [ht, false_or]
        constructor
        · intro hv y hy hxy hLy
          have hbox : InBox B y := InBox.of_move hx hxy
          have hvy : value y = true :=
            (ih (mass y) (by omega) y rfl hbox).2 hLy
          have hfalse := (hall.1 hv) y hxy.2
          rw [hfalse] at hvy
          contradiction
        · intro hv
          apply hall.2
          intro y hxy
          have hy : mass y < mass x := mass_lt_of_raw hxy
          have hbox : InBox B y := InBox.of_raw hx hxy
          apply Bool.eq_false_iff.2
          intro hvy
          have hLy := (ih (mass y) (by omega) y rfl hbox).1 hvy
          exact hv y (by omega) ⟨ht, hxy⟩ hLy

/-- Every position in the bounded box, used only for finite certificate
validation. -/
def boxPositions (B : Nat) : List Pos :=
  (List.range (B + 1)).flatMap fun a =>
  (List.range (B + 1)).flatMap fun b =>
  (List.range (B + 1)).flatMap fun c =>
  (List.range (B + 1)).map fun d => ⟨a, b, c, d⟩

theorem mem_boxPositions (B : Nat) (x : Pos) :
    x ∈ boxPositions B ↔ InBox B x := by
  rcases x with ⟨a, b, c, d⟩
  simp [boxPositions, InBox]

/-- Finite Boolean validation of `FollowsRecurrence`. -/
def validTable (value : Pos → Bool) (B : Nat) : Bool :=
  (boxPositions B).all fun x =>
    decide (value x = if terminal x then true else (moves x).all (fun y => ! value y))

theorem followsRecurrence_of_validTable {value : Pos → Bool} {B : Nat}
    (h : validTable value B = true) : FollowsRecurrence value B := by
  intro x hx
  have hxmem : x ∈ boxPositions B := (mem_boxPositions B x).2 hx
  exact of_decide_eq_true ((List.all_eq_true.1 h) x hxmem)

#check DFA.card_le_of_residual_ne
#check card_le_of_gale_residual_ne
#check value_correct_of_follows
#check followsRecurrence_of_validTable

end Gale
