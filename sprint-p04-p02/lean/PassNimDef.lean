/-
PassNimDef.lean: Standalone Lean 4.36 formalization of 3-heap Nim with a one-time Pass
(matching `PassGame.lean` and `Problem04_LMMConj3Unified.lean`) and its MSB-first / LSB-first
3-track binary word languages (`PassP04Word`, `PassP04Lang`, `PassP04LangTriple`, `PassP04LangLSB`).
Zero sorry, zero native_decide, standard axioms only.
-/

import Regularity

namespace PassNim

open Regularity

/-- Losing (P-position) predicate for 3-heap Nim with a one-time Pass.
`p = true` means the pass is still available; `p = false` means the pass has been used.
Endgame convention (matching `PassGame.Losing` and `Problem04_LMMConj3Unified`):
an unused pass is available only from non-terminal positions (`a + b + c ≠ 0`). -/
def Losing (p : Bool) (a b c : Nat) : Prop :=
  (∀ i < a, ¬ Losing p i b c) ∧
  (∀ j < b, ¬ Losing p a j c) ∧
  (∀ k < c, ¬ Losing p a b k) ∧
  (p = true → a + b + c ≠ 0 → ¬ Losing false a b c)
termination_by 2 * (a + b + c) + p.toNat
decreasing_by all_goals cases p <;> simp_all [Bool.toNat] <;> omega

private def allLtAux : (n : Nat) → ((i : Nat) → i < n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n (Nat.lt_succ_self n) && allLtAux n (fun i hi => f i (Nat.lt_succ_of_lt hi))

private theorem allLtAux_eq_true :
    ∀ (n : Nat) (f : (i : Nat) → i < n → Bool),
      allLtAux n f = true ↔ ∀ i (hi : i < n), f i hi = true
  | 0, _ => by
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | n + 1, f => by
    simp only [allLtAux, Bool.and_eq_true, allLtAux_eq_true n]
    constructor
    · rintro ⟨hn, hrest⟩ i hi
      by_cases he : i = n
      · subst he; exact hn
      · exact hrest i (by omega)
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- Computable Boolean evaluator for `Losing`. -/
def losingB (p : Bool) (a b c : Nat) : Bool :=
  allLtAux a (fun i _hi => !losingB p i b c) &&
  allLtAux b (fun j _hj => !losingB p a j c) &&
  allLtAux c (fun k _hk => !losingB p a b k) &&
  (if _hp : p = true then (a + b + c == 0) || !losingB false a b c else true)
termination_by 2 * (a + b + c) + p.toNat
decreasing_by all_goals cases p <;> simp_all [Bool.toNat] <;> omega

private theorem losingB_eq_true_iff_aux :
    ∀ (m : Nat) (p : Bool) (a b c : Nat),
      2 * (a + b + c) + p.toNat = m →
      (losingB p a b c = true ↔ Losing p a b c) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro p a b c hm
    rw [losingB, Losing]
    simp only [Bool.and_eq_true, Bool.not_eq_true', allLtAux_eq_true]
    have ha_iff : (∀ i (hi : i < a), losingB p i b c = false) ↔ (∀ i < a, ¬ Losing p i b c) := by
      constructor <;> intro h i hi
      · have heq := ih (2 * (i + b + c) + p.toNat) (by cases p <;> simp [Bool.toNat] at hm ⊢ <;> omega)
          p i b c rfl
        rw [← heq]; simp [h i hi]
      · have heq := ih (2 * (i + b + c) + p.toNat) (by cases p <;> simp [Bool.toNat] at hm ⊢ <;> omega)
          p i b c rfl
        cases hb : losingB p i b c
        · rfl
        · exact absurd (heq.mp hb) (h i hi)
    have hb_iff : (∀ j (hj : j < b), losingB p a j c = false) ↔ (∀ j < b, ¬ Losing p a j c) := by
      constructor <;> intro h j hj
      · have heq := ih (2 * (a + j + c) + p.toNat) (by cases p <;> simp [Bool.toNat] at hm ⊢ <;> omega)
          p a j c rfl
        rw [← heq]; simp [h j hj]
      · have heq := ih (2 * (a + j + c) + p.toNat) (by cases p <;> simp [Bool.toNat] at hm ⊢ <;> omega)
          p a j c rfl
        cases hb : losingB p a j c
        · rfl
        · exact absurd (heq.mp hb) (h j hj)
    have hc_iff : (∀ k (hk : k < c), losingB p a b k = false) ↔ (∀ k < c, ¬ Losing p a b k) := by
      constructor <;> intro h k hk
      · have heq := ih (2 * (a + b + k) + p.toNat) (by cases p <;> simp [Bool.toNat] at hm ⊢ <;> omega)
          p a b k rfl
        rw [← heq]; simp [h k hk]
      · have heq := ih (2 * (a + b + k) + p.toNat) (by cases p <;> simp [Bool.toNat] at hm ⊢ <;> omega)
          p a b k rfl
        cases hb : losingB p a b k
        · rfl
        · exact absurd (heq.mp hb) (h k hk)
    have hp_iff : ((if hp : p = true then (a + b + c == 0) || !losingB false a b c else true) = true) ↔
        (p = true → a + b + c ≠ 0 → ¬ Losing false a b c) := by
      cases p with
      | false => simp
      | true =>
        by_cases hz : a + b + c = 0
        · simp [hz]
        · have heq := ih (2 * (a + b + c) + Bool.toNat false)
            (by simp [Bool.toNat] at hm ⊢; omega) false a b c rfl
          simp only [↓reduceDIte, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
            hz, false_or, true_implies, ne_eq, not_false_eq_true]
          cases hb : losingB false a b c
          · simp [← heq, hb]
          · simp [← heq, hb]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hc⟩, hp⟩
      exact ⟨ha_iff.mp ha, hb_iff.mp hb, hc_iff.mp hc, hp_iff.mp hp⟩
    · rintro ⟨ha, hb, hc, hp⟩
      exact ⟨⟨⟨ha_iff.mpr ha, hb_iff.mpr hb⟩, hc_iff.mpr hc⟩, hp_iff.mpr hp⟩

/-- `losingB p a b c = true ↔ Losing p a b c`. -/
theorem losingB_eq_true_iff (p : Bool) (a b c : Nat) :
    losingB p a b c = true ↔ Losing p a b c :=
  losingB_eq_true_iff_aux (2 * (a + b + c) + p.toNat) p a b c rfl

/-- Terminal position `(0, 0, 0)` is losing regardless of pass state. -/
theorem losing_zero (p : Bool) : Losing p 0 0 0 := by
  rw [Losing]
  refine ⟨fun i hi => by omega, fun j hj => by omega, fun k hk => by omega, ?_⟩
  intro _ hne
  omega

theorem losing_iff (p : Bool) (a b c : Nat) :
    Losing p a b c ↔
      (∀ i < a, ¬ Losing p i b c) ∧
      (∀ j < b, ¬ Losing p a j c) ∧
      (∀ k < c, ¬ Losing p a b k) ∧
      (p = true → a + b + c ≠ 0 → ¬ Losing false a b c) := by
  rw [Losing]

/-- Swap symmetry between heaps 1 and 2. -/
theorem losing_swap12 : ∀ (m : Nat) (p : Bool) (a b c : Nat),
    2 * (a + b + c) + p.toNat = m → (Losing p a b c ↔ Losing p b a c) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro p a b c hm
    rw [losing_iff p a b c, losing_iff p b a c]
    have h1 : (∀ i < a, ¬ Losing p i b c) ↔ (∀ i < a, ¬ Losing p b i c) := by
      constructor <;> intro h i hi hL
      · exact h i hi ((ih (2 * (i + b + c) + p.toNat)
          (by cases p <;> simp [Bool.toNat] at hm ⊢ <;> omega) p i b c rfl).mpr hL)
      · exact h i hi ((ih (2 * (i + b + c) + p.toNat)
          (by cases p <;> simp [Bool.toNat] at hm ⊢ <;> omega) p i b c rfl).mp hL)
    have h2 : (∀ j < b, ¬ Losing p a j c) ↔ (∀ j < b, ¬ Losing p j a c) := by
      constructor <;> intro h j hj hL
      · exact h j hj ((ih (2 * (a + j + c) + p.toNat)
          (by cases p <;> simp [Bool.toNat] at hm ⊢ <;> omega) p a j c rfl).mpr hL)
      · exact h j hj ((ih (2 * (a + j + c) + p.toNat)
          (by cases p <;> simp [Bool.toNat] at hm ⊢ <;> omega) p a j c rfl).mp hL)
    have h3 : (∀ k < c, ¬ Losing p a b k) ↔ (∀ k < c, ¬ Losing p b a k) := by
      constructor <;> intro h k hk hL
      · exact h k hk ((ih (2 * (a + b + k) + p.toNat)
          (by cases p <;> simp [Bool.toNat] at hm ⊢ <;> omega) p a b k rfl).mpr hL)
      · exact h k hk ((ih (2 * (a + b + k) + p.toNat)
          (by cases p <;> simp [Bool.toNat] at hm ⊢ <;> omega) p a b k rfl).mp hL)
    have h4 : (p = true → a + b + c ≠ 0 → ¬ Losing false a b c) ↔
        (p = true → b + a + c ≠ 0 → ¬ Losing false b a c) := by
      cases p with
      | false => simp
      | true =>
        have hs := ih (2 * (a + b + c) + Bool.toNat false)
          (by simp [Bool.toNat] at hm ⊢; omega) false a b c rfl
        constructor <;> intro h _ hne hL
        · exact h rfl (by omega) (hs.mpr hL)
        · exact h rfl (by omega) (hs.mp hL)
    constructor
    · rintro ⟨ha, hb, hc, hp⟩
      exact ⟨h2.mp hb, h1.mp ha, h3.mp hc, h4.mp hp⟩
    · rintro ⟨hb, ha, hc, hp⟩
      exact ⟨h1.mpr ha, h2.mpr hb, h3.mpr hc, h4.mpr hp⟩

/-- Swap symmetry between heaps 2 and 3. -/
theorem losing_swap23 : ∀ (m : Nat) (p : Bool) (a b c : Nat),
    2 * (a + b + c) + p.toNat = m → (Losing p a b c ↔ Losing p a c b) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro p a b c hm
    rw [losing_iff p a b c, losing_iff p a c b]
    have h1 : (∀ i < a, ¬ Losing p i b c) ↔ (∀ i < a, ¬ Losing p i c b) := by
      constructor <;> intro h i hi hL
      · exact h i hi ((ih (2 * (i + b + c) + p.toNat)
          (by cases p <;> simp [Bool.toNat] at hm ⊢ <;> omega) p i b c rfl).mpr hL)
      · exact h i hi ((ih (2 * (i + b + c) + p.toNat)
          (by cases p <;> simp [Bool.toNat] at hm ⊢ <;> omega) p i b c rfl).mp hL)
    have h2 : (∀ j < b, ¬ Losing p a j c) ↔ (∀ j < b, ¬ Losing p a c j) := by
      constructor <;> intro h j hj hL
      · exact h j hj ((ih (2 * (a + j + c) + p.toNat)
          (by cases p <;> simp [Bool.toNat] at hm ⊢ <;> omega) p a j c rfl).mpr hL)
      · exact h j hj ((ih (2 * (a + j + c) + p.toNat)
          (by cases p <;> simp [Bool.toNat] at hm ⊢ <;> omega) p a j c rfl).mp hL)
    have h3 : (∀ k < c, ¬ Losing p a b k) ↔ (∀ k < c, ¬ Losing p a k b) := by
      constructor <;> intro h k hk hL
      · exact h k hk ((ih (2 * (a + b + k) + p.toNat)
          (by cases p <;> simp [Bool.toNat] at hm ⊢ <;> omega) p a b k rfl).mpr hL)
      · exact h k hk ((ih (2 * (a + b + k) + p.toNat)
          (by cases p <;> simp [Bool.toNat] at hm ⊢ <;> omega) p a b k rfl).mp hL)
    have h4 : (p = true → a + b + c ≠ 0 → ¬ Losing false a b c) ↔
        (p = true → a + c + b ≠ 0 → ¬ Losing false a c b) := by
      cases p with
      | false => simp
      | true =>
        have hs := ih (2 * (a + b + c) + Bool.toNat false)
          (by simp [Bool.toNat] at hm ⊢; omega) false a b c rfl
        constructor <;> intro h _ hne hL
        · exact h rfl (by omega) (hs.mpr hL)
        · exact h rfl (by omega) (hs.mp hL)
    constructor
    · rintro ⟨ha, hb, hc, hp⟩
      exact ⟨h1.mp ha, h3.mp hc, h2.mp hb, h4.mp hp⟩
    · rintro ⟨ha, hc, hb, hp⟩
      exact ⟨h1.mpr ha, h2.mpr hb, h3.mpr hc, h4.mpr hp⟩

private theorem xor_cancel_right (x y : Nat) : (x ^^^ y) ^^^ y = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem xor_cancel_left (x y : Nat) : x ^^^ (x ^^^ y) = y := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem xor_div2 (x y : Nat) : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two, Nat.testBit_div_two]

private theorem mod2_eq_testBit0 (x : Nat) : x % 2 = if x.testBit 0 then 1 else 0 := by
  have h := Nat.testBit_zero x
  have hp : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hp with h0 | h1
  · simp [h, h0]
  · simp [h, h1]

private theorem xor_mod2 (x y : Nat) : (x ^^^ y) % 2 = (x % 2) ^^^ (y % 2) := by
  rw [mod2_eq_testBit0, mod2_eq_testBit0, mod2_eq_testBit0, Nat.testBit_xor]
  cases x.testBit 0 <;> cases y.testBit 0 <;> decide

private theorem nim_step : ∀ (s x y w : Nat), x + y + w = s → w < x ^^^ y →
    (w ^^^ y < x) ∨ (w ^^^ x < y) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro x y w hs hlt
    have hdiv_xy := xor_div2 x y
    have hdiv_wy := xor_div2 w y
    have hdiv_wx := xor_div2 w x
    have hmod_xy := xor_mod2 x y
    have hmod_wy := xor_mod2 w y
    have hmod_wx := xor_mod2 w x
    by_cases hq : w / 2 < (x / 2) ^^^ (y / 2)
    · have hpos : x + y + w > 0 := by
        rcases Nat.eq_zero_or_pos (x + y + w) with hz | hp
        · have hx0 : x = 0 := by omega
          have hy0 : y = 0 := by omega
          have hw0 : w = 0 := by omega
          rw [hx0, hy0, hw0] at hlt
          simp at hlt
        · exact hp
      rcases ih (x / 2 + y / 2 + w / 2) (by omega) (x / 2) (y / 2) (w / 2) rfl hq with h1 | h2
      · left; omega
      · right; omega
    · have heq : w / 2 = (x / 2) ^^^ (y / 2) := by omega
      have hwy_div : (w ^^^ y) / 2 = x / 2 := by rw [hdiv_wy, heq, xor_cancel_right]
      have hwx_div : (w ^^^ x) / 2 = y / 2 := by
        rw [hdiv_wx, heq, Nat.xor_comm (x / 2) (y / 2), xor_cancel_right]
      have hmlt : w % 2 < (x ^^^ y) % 2 := by omega
      have hxp : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hyp : y % 2 = 0 ∨ y % 2 = 1 := by omega
      have hwp : w % 2 = 0 ∨ w % 2 = 1 := by omega
      rcases hxp with hx0 | hx1 <;> rcases hyp with hy0 | hy1 <;> rcases hwp with hw0 | hw1
      · simp [hx0, hy0, hw0] at hmod_xy hmlt; omega
      · simp [hx0, hy0, hw1] at hmod_xy hmlt; omega
      · right; have hm : (w ^^^ x) % 2 = 0 := by rw [hmod_wx, hw0, hx0]; rfl
        omega
      · simp [hx0, hy1, hw1] at hmod_xy hmlt; omega
      · left; have hm : (w ^^^ y) % 2 = 0 := by rw [hmod_wy, hw0, hy0]; rfl
        omega
      · simp [hx1, hy0, hw1] at hmod_xy hmlt; omega
      · simp [hx1, hy1, hw0] at hmod_xy hmlt; omega
      · simp [hx1, hy1, hw1] at hmod_xy hmlt; omega

private theorem losing_false_iff_xor_zero_aux :
    ∀ (s a b c : Nat), a + b + c = s → (Losing false a b c ↔ a ^^^ b ^^^ c = 0) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b c hs
    rw [Losing]
    constructor
    · intro ⟨h1, h2, h3, _⟩
      apply Classical.byContradiction
      intro hne
      have hne' : c ≠ a ^^^ b := by
        intro heq
        apply hne
        rw [heq, Nat.xor_self]
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
      · rcases nim_step (a + b + c) a b c rfl hlt with ha | hb
        · apply h1 (c ^^^ b) ha
          rw [ih ((c ^^^ b) + b + c) (by omega) (c ^^^ b) b c rfl]
          rw [xor_cancel_right, Nat.xor_self]
        · apply h2 (c ^^^ a) hb
          rw [ih (a + (c ^^^ a) + c) (by omega) a (c ^^^ a) c rfl]
          rw [Nat.xor_comm c a, xor_cancel_left, Nat.xor_self]
      · apply h3 (a ^^^ b) hgt
        rw [ih (a + b + (a ^^^ b)) (by omega) a b (a ^^^ b) rfl, Nat.xor_self]
    · intro hxor
      refine ⟨?_, ?_, ?_, fun h => by cases h⟩
      · intro i hi hL
        rw [ih (i + b + c) (by omega) i b c rfl] at hL
        have heq : i = b ^^^ c := by
          have := congrArg (· ^^^ (b ^^^ c)) hL
          simpa [Nat.xor_assoc, xor_cancel_right, Nat.zero_xor] using this
        have ha : a = b ^^^ c := by
          have := congrArg (· ^^^ (b ^^^ c)) hxor
          simpa [Nat.xor_assoc, xor_cancel_right, Nat.zero_xor] using this
        omega
      · intro j hj hL
        rw [ih (a + j + c) (by omega) a j c rfl] at hL
        have heq : j = a ^^^ c := by
          have := congrArg (· ^^^ c) hL
          have h1 : a ^^^ j = c := by simpa [xor_cancel_right, Nat.zero_xor] using this
          have h2 := congrArg (a ^^^ ·) h1
          simpa [xor_cancel_left] using h2
        have hb : b = a ^^^ c := by
          have := congrArg (· ^^^ c) hxor
          have h1 : a ^^^ b = c := by simpa [xor_cancel_right, Nat.zero_xor] using this
          have h2 := congrArg (a ^^^ ·) h1
          simpa [xor_cancel_left] using h2
        omega
      · intro k hk hL
        rw [ih (a + b + k) (by omega) a b k rfl] at hL
        have h1 : a ^^^ b = k := by
          have := congrArg (· ^^^ k) hL
          simpa [xor_cancel_right, Nat.zero_xor] using this
        have h2 : a ^^^ b = c := by
          have := congrArg (· ^^^ c) hxor
          simpa [xor_cancel_right, Nat.zero_xor] using this
        omega

/-- Once the pass is used (`p = false`), `Losing` reduces to standard 3-heap Nim (`a ^^^ b ^^^ c = 0`). -/
theorem losing_false_iff_xor_zero (a b c : Nat) :
    Losing false a b c ↔ a ^^^ b ^^^ c = 0 :=
  losing_false_iff_xor_zero_aux (a + b + c) a b c rfl

/-- Three-heap state. -/
structure Heaps where
  a : Nat
  b : Nat
  c : Nat
deriving DecidableEq, Repr

/-- One 3-bit column across the three heaps. -/
structure Column where
  a : Bool
  b : Bool
  c : Bool
deriving DecidableEq, Repr

def Column.zero : Column := ⟨false, false, false⟩

def shift (x : Heaps) (d : Column) : Heaps :=
  ⟨2 * x.a + d.a.toNat, 2 * x.b + d.b.toNat, 2 * x.c + d.c.toNat⟩

/-- MSB-first binary decoding of a 3-track column word (matches `PassWords.decode`). -/
def decodeMSB (w : List Column) : Heaps :=
  w.foldl shift ⟨0, 0, 0⟩

/-- LSB-first binary decoding of a 3-track column word. -/
def decodeLSB (w : List Column) : Heaps :=
  decodeMSB w.reverse

theorem decodeMSB_nil : decodeMSB [] = ⟨0, 0, 0⟩ := rfl

theorem decodeMSB_append (w : List Column) (d : Column) :
    decodeMSB (w ++ [d]) = shift (decodeMSB w) d := by
  simp [decodeMSB, List.foldl_append]

theorem decodeMSB_zero_cons (w : List Column) :
    decodeMSB (Column.zero :: w) = decodeMSB w := by
  simp [decodeMSB, List.foldl_cons, shift, Column.zero, Bool.toNat]

theorem decodeLSB_nil : decodeLSB [] = ⟨0, 0, 0⟩ := rfl

theorem decodeLSB_cons (d : Column) (w : List Column) :
    decodeLSB (d :: w) = shift (decodeLSB w) d := by
  simp [decodeLSB, List.reverse_cons, decodeMSB_append]

theorem decodeLSB_append_zero (w : List Column) :
    decodeLSB (w ++ [Column.zero]) = decodeLSB w := by
  simp [decodeLSB, List.reverse_append, decodeMSB_zero_cons]

/-- Fixed-width MSB-first encoding of a heap triple (matches `PassWords.encode`). -/
def encodeMSB : Nat → Heaps → List Column
  | 0, _ => []
  | w + 1, h => encodeMSB w ⟨h.a / 2, h.b / 2, h.c / 2⟩ ++
      [⟨h.a % 2 == 1, h.b % 2 == 1, h.c % 2 == 1⟩]

/-- Fixed-width LSB-first encoding of a heap triple. -/
def encodeLSB (w : Nat) (h : Heaps) : List Column :=
  (encodeMSB w h).reverse

def fits (w : Nat) (x : Heaps) : Prop :=
  x.a < 2 ^ w ∧ x.b < 2 ^ w ∧ x.c < 2 ^ w

def combine (x : Heaps) (w : Nat) (y : Heaps) : Heaps :=
  ⟨x.a * 2 ^ w + y.a, x.b * 2 ^ w + y.b, x.c * 2 ^ w + y.c⟩

theorem read_encodeMSB (w : Nat) (low before : Heaps) (h : fits w low) :
    (encodeMSB w low).foldl shift before = combine before w low := by
  induction w generalizing before low with
  | zero =>
    rcases low with ⟨a, b, c⟩
    simp [fits] at h
    simp [encodeMSB, combine, h]
  | succ w ih =>
    have fitsHalf : fits w ⟨low.a / 2, low.b / 2, low.c / 2⟩ := by
      simp [fits, Nat.pow_succ] at h ⊢
      omega
    simp only [encodeMSB, List.foldl_append, List.foldl_cons, List.foldl_nil, ih _ _ fitsHalf]
    cases before with | mk A B C =>
    cases low with | mk a b c =>
      simp only [shift, combine, Heaps.mk.injEq, Nat.pow_succ, ← Nat.mul_assoc]
      have dbl (x : Nat) : 2 * (x / 2) + (x % 2 == 1).toNat = x := by
        by_cases he : x % 2 = 1 <;> simp_all [Bool.toNat] <;> omega
      exact ⟨by have := dbl a; omega, by have := dbl b; omega, by have := dbl c; omega⟩

theorem decodeMSB_encodeMSB (w : Nat) (h : Heaps) (hf : fits w h) :
    decodeMSB (encodeMSB w h) = h := by
  simpa [decodeMSB, combine] using read_encodeMSB w h ⟨0, 0, 0⟩ hf

theorem decodeLSB_encodeLSB (w : Nat) (h : Heaps) (hf : fits w h) :
    decodeLSB (encodeLSB w h) = h := by
  simp [decodeLSB, encodeLSB, List.reverse_reverse, decodeMSB_encodeMSB w h hf]

/-- Encode a `Column` as `Fin 8`. -/
def Column.toFin8 (d : Column) : Fin 8 :=
  ⟨4 * d.a.toNat + 2 * d.b.toNat + d.c.toNat, by
    cases d.a <;> cases d.b <;> cases d.c <;> simp [Bool.toNat]⟩

/-- Decode `Fin 8` into a `Column`. -/
def Column.ofFin8 (x : Fin 8) : Column :=
  ⟨(x.val / 4) % 2 == 1, (x.val / 2) % 2 == 1, x.val % 2 == 1⟩

theorem Column.ofFin8_toFin8 (d : Column) : Column.ofFin8 (Column.toFin8 d) = d := by
  cases d with | mk a b c =>
  cases a <;> cases b <;> cases c <;> decide

theorem Column.toFin8_ofFin8 (x : Fin 8) : Column.toFin8 (Column.ofFin8 x) = x := by
  rcases x with ⟨v, hv⟩
  apply Fin.ext
  have hv8 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
  rcases hv8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [Column.toFin8, Column.ofFin8, Bool.toNat]; try rfl)

def Column.toTriple (d : Column) : Bool × Bool × Bool := (d.a, d.b, d.c)

def Column.ofTriple (t : Bool × Bool × Bool) : Column := ⟨t.1, t.2.1, t.2.2⟩

theorem Column.ofTriple_toTriple (d : Column) : Column.ofTriple (Column.toTriple d) = d := by
  cases d; rfl

theorem Column.toTriple_ofTriple (t : Bool × Bool × Bool) : Column.toTriple (Column.ofTriple t) = t := by
  rcases t with ⟨a, b, c⟩; rfl

/-- MSB-first 3-heap Pass Nim P-position language over `Column`. -/
def PassP04Word (w : List Column) : Prop :=
  Losing true (decodeMSB w).a (decodeMSB w).b (decodeMSB w).c

/-- MSB-first 3-heap Pass Nim P-position language over `Fin 8`. -/
def PassP04Lang (w : List (Fin 8)) : Prop :=
  PassP04Word (w.map Column.ofFin8)

/-- MSB-first 3-heap Pass Nim P-position language over `Bool × Bool × Bool`. -/
def PassP04LangTriple (w : List (Bool × Bool × Bool)) : Prop :=
  PassP04Word (w.map Column.ofTriple)

/-- LSB-first 3-heap Pass Nim P-position language over `Fin 8`. -/
def PassP04LangLSB (w : List (Fin 8)) : Prop :=
  Losing true (decodeLSB (w.map Column.ofFin8)).a
    (decodeLSB (w.map Column.ofFin8)).b
    (decodeLSB (w.map Column.ofFin8)).c

/-- Non-empty MSB-first language over `Column` (matching `PassWords.Correct`). -/
def PassP04WordNonEmpty (w : List Column) : Prop :=
  w ≠ [] ∧ PassP04Word w

/-- Non-empty MSB-first language over `Fin 8`. -/
def PassP04LangNonEmpty (w : List (Fin 8)) : Prop :=
  w ≠ [] ∧ PassP04Lang w

theorem regular_passP04Word_iff_fin8 :
    Regular PassP04Word ↔ Regular PassP04Lang :=
  regular_iff_map_bij Column.ofFin8 Column.toFin8 Column.ofFin8_toFin8

theorem regular_passP04Word_iff_triple :
    Regular PassP04Word ↔ Regular PassP04LangTriple :=
  regular_iff_map_bij Column.ofTriple Column.toTriple Column.ofTriple_toTriple

theorem regular_passP04Lang_iff_lsb :
    Regular PassP04Lang ↔ Regular PassP04LangLSB := by
  have heq : ∀ w : List (Fin 8), PassP04LangLSB w ↔ PassP04Lang w.reverse := by
    intro w
    simp [PassP04LangLSB, PassP04Lang, PassP04Word, decodeLSB, List.map_reverse]
  constructor
  · intro h
    exact (Regular.iff_of_ext heq).mpr (Regular.reverse h)
  · intro h
    have hrev := Regular.reverse ((Regular.iff_of_ext heq).mp h)
    exact (Regular.iff_of_ext (fun w => by simp [List.reverse_reverse])).mp hrev

theorem regular_passP04Word_iff_nonempty :
    Regular PassP04Word ↔ Regular PassP04WordNonEmpty := by
  constructor
  · intro h
    exact Regular.inter (regular_ne_nil Column) h
  · rintro ⟨n, d, hd⟩
    let d' : FinDFA Column (n + 1) :=
      ⟨⟨n, Nat.lt_succ_self n⟩,
       fun q a => if h : q.val = n then ⟨(d.step d.init a).val, Nat.lt_succ_of_lt (d.step d.init a).isLt⟩
                  else ⟨(d.step ⟨q.val, by omega⟩ a).val, Nat.lt_succ_of_lt (d.step ⟨q.val, by omega⟩ a).isLt⟩,
       fun q => if h : q.val = n then true else d.accept ⟨q.val, by omega⟩⟩
    refine ⟨n + 1, d', fun w => ?_⟩
    cases w with
    | nil =>
      have h0 : PassP04Word [] := by
        simpa [PassP04Word, decodeMSB_nil] using losing_zero true
      simp [h0, DFA.accepts, DFA.eval, DFA.run, d']
    | cons a u =>
      have hrun : ∀ (q : Fin n) (l : List Column),
          d'.run ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ l =
            ⟨(d.run q l).val, Nat.lt_succ_of_lt (d.run q l).isLt⟩ := by
        intro q l
        induction l generalizing q with
        | nil => rfl
        | cons b l ih =>
          simp only [DFA.run_cons]
          have hstep : d'.step ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ b =
              ⟨(d.step q b).val, Nat.lt_succ_of_lt (d.step q b).isLt⟩ := by
            dsimp [d']
            have hne : q.val ≠ n := Nat.ne_of_lt q.isLt
            simp [hne]
          rw [hstep]
          exact ih (d.step q b)
      have hfirst : d'.step d'.init a =
          ⟨(d.step d.init a).val, Nat.lt_succ_of_lt (d.step d.init a).isLt⟩ := by
        dsimp [d']
        simp
      have hev : d'.eval (a :: u) =
          ⟨(d.eval (a :: u)).val, Nat.lt_succ_of_lt (d.eval (a :: u)).isLt⟩ := by
        change d'.run (d'.step d'.init a) u = _
        rw [hfirst, hrun (d.step d.init a) u]
        rfl
      have hacc : d'.accepts (a :: u) ↔ d.accepts (a :: u) := by
        simp only [DFA.accepts, hev]
        dsimp [d']
        have hne : (d.eval (a :: u)).val ≠ n := Nat.ne_of_lt (d.eval (a :: u)).isLt
        simp [hne]
      have hne : (a :: u : List Column) ≠ [] := List.cons_ne_nil a u
      have hne_iff : PassP04Word (a :: u) ↔ PassP04WordNonEmpty (a :: u) := by
        simp [PassP04WordNonEmpty, hne]
      exact hne_iff.trans ((hd (a :: u)).trans hacc.symm)

theorem regular_passP04Lang_iff_nonempty :
    Regular PassP04Lang ↔ Regular PassP04LangNonEmpty := by
  have heq : ∀ w : List (Fin 8), PassP04LangNonEmpty w ↔ PassP04WordNonEmpty (w.map Column.ofFin8) := by
    intro w
    simp [PassP04LangNonEmpty, PassP04WordNonEmpty, PassP04Lang, List.map_eq_nil_iff]
  rw [← regular_passP04Word_iff_fin8, regular_passP04Word_iff_nonempty]
  exact (regular_iff_map_bij Column.ofFin8 Column.toFin8 Column.ofFin8_toFin8).trans
    (Regular.iff_of_ext (fun w => (heq w).symm))

#print axioms Losing
#print axioms losingB_eq_true_iff
#print axioms losing_false_iff_xor_zero
#print axioms decodeMSB_encodeMSB
#print axioms regular_passP04Word_iff_fin8
#print axioms regular_passP04Lang_iff_lsb
#print axioms regular_passP04Word_iff_nonempty
#print axioms regular_passP04Lang_iff_nonempty

end PassNim
