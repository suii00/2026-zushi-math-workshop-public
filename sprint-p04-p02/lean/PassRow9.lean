/-
PassRow9.lean: Verified exact formulas for rows `0..9` of 3-heap Pass Nim (`F a b`),
proving `F 9 b = b + δ₉ b` (period 10, odd period `u₉ = 5`) for all `b ≥ 22`, and deriving the
unconditional DFA lower bounds `5 ≤ Q_LSB` and `3 ≤ Q_MSB` via `RowPeriodLB`.
Zero sorry, zero native_decide, standard axioms only.
-/

import Regularity
import PassNimDef
import PassComplement
import PassSymmetry
import RowPeriodLB

namespace PassNim

open Regularity

/-! ## Section 1: Exact Closed-Form Table + Periodic Formula for Rows 0..9 -/

/-- Exact values of `F a b` for `0 ≤ a ≤ 9` and `0 ≤ b < 22`. -/
def tabRow : Nat → List Nat
  | 0 => [0, 2, 1, 4, 3, 6, 5, 8, 7, 10, 9, 12, 11, 14, 13, 16, 15, 18, 17, 20, 19, 22]
  | 1 => [2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
  | 2 => [1, 0, 2, 5, 7, 3, 8, 4, 6, 12, 11, 10, 9, 16, 15, 14, 13, 20, 19, 18, 17, 24]
  | 3 => [4, 3, 5, 1, 0, 2, 7, 6, 9, 8, 12, 13, 10, 11, 16, 17, 14, 15, 20, 21, 18, 19]
  | 4 => [3, 4, 7, 0, 1, 8, 9, 2, 5, 6, 13, 14, 15, 10, 11, 12, 17, 16, 21, 22, 23, 18]
  | 5 => [6, 5, 3, 2, 8, 1, 0, 9, 4, 7, 14, 15, 13, 12, 10, 11, 18, 19, 16, 17, 21, 20]
  | 6 => [5, 6, 8, 7, 9, 0, 1, 3, 2, 4, 15, 16, 14, 17, 12, 10, 11, 13, 22, 23, 24, 25]
  | 7 => [8, 7, 4, 6, 2, 9, 3, 1, 0, 5, 16, 17, 18, 15, 19, 13, 10, 11, 12, 14, 22, 23]
  | 8 => [7, 8, 6, 9, 5, 4, 2, 0, 1, 3, 17, 18, 16, 19, 20, 21, 12, 10, 11, 13, 14, 15]
  | 9 => [10, 9, 12, 8, 6, 7, 4, 5, 3, 1, 0, 19, 2, 18, 17, 20, 21, 14, 13, 11, 15, 16]
  | _ => []

def tabVal (a b : Nat) : Nat :=
  (tabRow a).getD b 0

/-- Periodic offset `δ_a(b) = F(a, b) - b` for `0 ≤ a ≤ 9` and `b ≥ 22`. -/
def deltaVal (a b : Nat) : Int :=
  match a with
  | 0 => if b % 2 == 1 then 1 else -1
  | 1 => 0
  | 2 => match b % 4 with | 0 => -3 | 1 => 3 | 2 => 1 | _ => -1
  | 3 => if b % 4 < 2 then -2 else 2
  | 4 => match b % 8 with | 0 => 1 | 1 => -1 | 2 => 3 | 3 => 3 | 4 => 3 | _ => -3
  | 5 => match b % 8 with | 4 => 1 | 5 => -1 | 6 => 3 | 7 => 3 | 0 => 3 | _ => -3
  | 6 => if 2 ≤ b % 8 && b % 8 ≤ 5 then 4 else -4
  | 7 => if b % 4 < 2 then 2 else -2
  | 8 => if 2 ≤ b % 8 && b % 8 ≤ 5 then -4 else 4
  | 9 => if 2 ≤ b % 10 && b % 10 ≤ 6 then 5 else -5
  | _ => 0

/-- Candidate exact function `gRow a b` for `0 ≤ a ≤ 9` and all `b : Nat`. -/
def gRow (a b : Nat) : Nat :=
  if b < 22 then tabVal a b else Int.toNat ((b : Int) + deltaVal a b)

private theorem deltaVal_bounds (a b : Nat) : -5 ≤ deltaVal a b ∧ deltaVal a b ≤ 5 := by
  rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [deltaVal]
  · split <;> omega
  · omega
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · omega

private theorem deltaVal_add_40 (a b : Nat) : deltaVal a (b + 40) = deltaVal a b := by
  have hm2 : (b + 40) % 2 = b % 2 := by omega
  have hm4 : (b + 40) % 4 = b % 4 := by omega
  have hm8 : (b + 40) % 8 = b % 8 := by omega
  have hm10 : (b + 40) % 10 = b % 10 := by omega
  rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [deltaVal, hm2, hm4, hm8, hm10]

private theorem deltaVal_add_mul_40 (a : Nat) :
    ∀ (q b : Nat), deltaVal a (40 * q + b) = deltaVal a b
  | 0, b => by simp
  | q + 1, b => by
    have harg : 40 * (q + 1) + b = (40 * q + b) + 40 := by omega
    rw [harg, deltaVal_add_40, deltaVal_add_mul_40 a q b]

private theorem gRow_add_mul_40 {a x : Nat} (hx : 22 ≤ x) (q : Nat) :
    gRow a (40 * q + x) = 40 * q + gRow a x := by
  have h1 : ¬ (40 * q + x < 22) := by omega
  have h2 : ¬ (x < 22) := by omega
  have hbd1 := (deltaVal_bounds a x).1
  dsimp [gRow]
  simp only [h1, h2, ↓reduceIte, deltaVal_add_mul_40]
  omega

private theorem gRow_add_mul_80 {a x : Nat} (hx : 22 ≤ x) (q : Nat) :
    gRow a (80 * q + x) = 80 * q + gRow a x := by
  have heq : 80 * q + x = 40 * (2 * q) + x := by omega
  rw [heq, gRow_add_mul_40 hx (2 * q)]
  omega

private theorem gRow_ge_22 {a b : Nat} (hb : 27 ≤ b) : 22 ≤ gRow a b := by
  have h1 : ¬ (b < 22) := by omega
  have hbd := (deltaVal_bounds a b).1
  dsimp [gRow]
  simp only [h1, ↓reduceIte]
  omega

private theorem gRow_le_add_5 {a b : Nat} (hb : 22 ≤ b) : gRow a b ≤ b + 5 := by
  have h1 : ¬ (b < 22) := by omega
  have hbd := (deltaVal_bounds a b).2
  dsimp [gRow]
  simp only [h1, ↓reduceIte]
  omega

private theorem gRow_ge_sub_5 {a b : Nat} (hb : 22 ≤ b) : b ≤ gRow a b + 5 := by
  have h1 : ¬ (b < 22) := by omega
  have hbd := (deltaVal_bounds a b).1
  dsimp [gRow]
  simp only [h1, ↓reduceIte]
  omega

private theorem gRow_lt_32_of_lt_22_ok :
    (List.range 10).all (fun a => (List.range 22).all (fun b => decide (gRow a b < 32))) = true := by
  decide

private theorem gRow_lt_32_of_lt_22 {a b : Nat} (ha : a < 10) (hb : b < 22) :
    gRow a b < 32 := by
  have h := gRow_lt_32_of_lt_22_ok
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h a ha b hb

private theorem gRow_involution_small_ok :
    (List.range 10).all (fun a => (List.range 67).all (fun b => decide (gRow a (gRow a b) = b))) = true := by
  decide

/-- Every row `0..9` of `gRow` is an involution on `Nat`. -/
theorem gRow_involution {a : Nat} (ha : a < 10) (b : Nat) : gRow a (gRow a b) = b := by
  by_cases hlt : b < 67
  · have h := gRow_involution_small_ok
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact h a ha b hlt
  · let q := (b - 27) / 40
    let r := (b - 27) % 40
    let x := 27 + r
    have hq_def : b = 40 * q + x := by
      have hdm := Nat.div_add_mod (b - 27) 40
      dsimp [q, r, x]
      omega
    have hx_ge : 27 ≤ x := by dsimp [x]; omega
    have hx_lt : x < 67 := by
      have hr : r < 40 := Nat.mod_lt _ (by omega)
      dsimp [x]
      omega
    have hgx_ge : 22 ≤ gRow a x := gRow_ge_22 hx_ge
    have hsmall : gRow a (gRow a x) = x := by
      have h := gRow_involution_small_ok
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
      exact h a ha x hx_lt
    rw [hq_def, gRow_add_mul_40 (by omega), gRow_add_mul_40 hgx_ge, hsmall]

/-! ## Section 2: XOR Shift Identity for `a < 16` -/

private theorem xor_div2' (x y : Nat) : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two, Nat.testBit_div_two]

private theorem mod2_eq_tb0 (x : Nat) : x % 2 = if x.testBit 0 then 1 else 0 := by
  have h := Nat.testBit_zero x
  have hp : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hp with h0 | h1
  · simp [h, h0]
  · simp [h, h1]

private theorem xor_mod2' (x y : Nat) : (x ^^^ y) % 2 = (x % 2) ^^^ (y % 2) := by
  rw [mod2_eq_tb0, mod2_eq_tb0, mod2_eq_tb0, Nat.testBit_xor]
  cases x.testBit 0 <;> cases y.testBit 0 <;> decide

private theorem xor_add_mul_2 (a k x : Nat) :
    (2 * k + x) ^^^ a = 2 * (k + x / 2 ^^^ a / 2) + ((x % 2) ^^^ (a % 2)) := by
  have hdiv : ((2 * k + x) ^^^ a) / 2 = (k + x / 2) ^^^ (a / 2) := by
    rw [xor_div2']
    have h2 : (2 * k + x) / 2 = k + x / 2 := by omega
    rw [h2]
  have hmod : ((2 * k + x) ^^^ a) % 2 = (x % 2) ^^^ (a % 2) := by
    rw [xor_mod2']
    have h2 : (2 * k + x) % 2 = x % 2 := by omega
    rw [h2]
  omega

private theorem xor_add_mul_pow2 :
    ∀ (m a k x : Nat), a < 2 ^ m → (2 ^ m * k + x) ^^^ a = 2 ^ m * k + (x ^^^ a)
  | 0, a, k, x, ha => by
    have ha0 : a = 0 := by simp at ha; exact ha
    subst ha0
    simp
  | m + 1, a, k, x, ha => by
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have ha' : a / 2 < 2 ^ m := by rw [hp] at ha; omega
    have hmul : 2 ^ (m + 1) * k + x = 2 * (2 ^ m * k + x / 2) + x % 2 := by
      rw [hp, Nat.mul_assoc]; omega
    have hdiv : (2 ^ (m + 1) * k + x) / 2 = 2 ^ m * k + x / 2 := by
      rw [hmul]; omega
    have hmod : (2 ^ (m + 1) * k + x) % 2 = x % 2 := by
      rw [hmul]; omega
    have h1 : (2 ^ (m + 1) * k + x) ^^^ a =
        2 * ((2 ^ m * k + x / 2) ^^^ (a / 2)) + ((x % 2) ^^^ (a % 2)) := by
      have hx_div := xor_div2' (2 ^ (m + 1) * k + x) a
      have hx_mod := xor_mod2' (2 ^ (m + 1) * k + x) a
      rw [hdiv] at hx_div
      rw [hmod] at hx_mod
      omega
    have h2 : x ^^^ a = 2 * ((x / 2) ^^^ (a / 2)) + ((x % 2) ^^^ (a % 2)) := by
      have hx_div := xor_div2' x a
      have hx_mod := xor_mod2' x a
      omega
    rw [h1, xor_add_mul_pow2 m (a / 2) k (x / 2) ha', h2, hp, Nat.mul_assoc]
    omega

private theorem xor_add_mul_80 {a : Nat} (ha : a < 10) (q x : Nat) :
    a ^^^ (80 * q + x) = 80 * q + (a ^^^ x) := by
  have h16 : (2 ^ 4 : Nat) = 16 := rfl
  have heq : 80 * q + x = 2 ^ 4 * (5 * q) + x := by rw [h16]; omega
  rw [Nat.xor_comm a (80 * q + x), Nat.xor_comm a x, heq,
    xor_add_mul_pow2 4 a (5 * q) x (by omega)]
  omega

/-! ## Section 3: Inductive Verification of `F a b = gRow a b` for `0 ≤ a ≤ 9` -/

private def smallRowOk (a : Nat) : Bool :=
  (List.range 32).all fun b =>
    if a + b == 0 then gRow a b == 0
    else
      let l := collectLt a (fun i _ => gRow i b) ++
               collectLt b (fun j _ => gRow a j) ++
               [a ^^^ b]
      mex l == gRow a b

private theorem smallRows_verified :
    (List.range 10).all smallRowOk = true := by
  decide

private def largeRowOk (a : Nat) : Bool :=
  (List.range 80).all fun r =>
    let x := 32 + r
    let c := gRow a x
    (List.range a).all (fun i => gRow i x != c) &&
    (c != (a ^^^ x)) &&
    (List.range (c - (x - 5))).all fun t =>
      let k := x - 5 + t
      !(x ≤ gRow a k) ||
        (List.range a).any (fun i => gRow i x == k) ||
        ((a ^^^ x) == k)

private theorem largeRows_verified :
    (List.range 10).all largeRowOk = true := by
  decide

private theorem smallRow_holds {a b : Nat} (ha : a < 10) (hb : b < 32) :
    (a + b = 0 → gRow a b = 0) ∧
    (a + b > 0 → mex (collectLt a (fun i _ => gRow i b) ++
                      collectLt b (fun j _ => gRow a j) ++
                      [a ^^^ b]) = gRow a b) := by
  have hall := smallRows_verified
  simp only [List.all_eq_true, List.mem_range] at hall
  have hrow := hall a ha
  dsimp [smallRowOk] at hrow
  simp only [List.all_eq_true, List.mem_range] at hrow
  have hb' := hrow b hb
  constructor
  · intro hz
    simp [hz] at hb'
    exact hb'
  · intro hpos
    have hne : (a + b == 0) = false := by
      cases h : a + b == 0
      · rfl
      · simp at h; omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hb'
    exact hb'

private theorem collectLt_congr {n : Nat} {f g : (i : Nat) → i < n → Nat}
    (h : ∀ i hi, f i hi = g i hi) :
    collectLt n f = collectLt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [collectLt]
    rw [h n (Nat.lt_succ_self n), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

private theorem row_eq_gRow_aux :
    ∀ (a : Nat), a < 10 →
      (∀ i < a, ∀ b : Nat, F i b = gRow i b) →
      ∀ (b : Nat), F a b = gRow a b := by
  intro a ha hprev b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases hsmall : b < 32
    · have hspec := smallRow_holds ha hsmall
      by_cases hz : a + b = 0
      · have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        subst ha0; subst hb0
        rw [F_zero_zero]
        exact (hspec.1 rfl).symm
      · have hpos : a + b > 0 := by omega
        rw [F_eq_mex hpos]
        have hc1 : collectLt a (fun i _ => F i b) = collectLt a (fun i _ => gRow i b) :=
          collectLt_congr (fun i hi => hprev i hi b)
        have hc2 : collectLt b (fun j _ => F a j) = collectLt b (fun j _ => gRow a j) :=
          collectLt_congr (fun j hj => ih j hj)
        rw [hc1, hc2]
        exact hspec.2 hpos
    · let q := (b - 32) / 80
      let r := (b - 32) % 80
      let x := 32 + r
      have hb_eq : b = 80 * q + x := by
        have hdm := Nat.div_add_mod (b - 32) 80
        dsimp [q, r, x]
        omega
      have hr_lt : r < 80 := Nat.mod_lt _ (by omega)
      have hx_ge : 32 ≤ x := by dsimp [x]; omega
      have hall := largeRows_verified
      simp only [List.all_eq_true, List.mem_range] at hall
      have hrow := hall a ha
      dsimp [largeRowOk] at hrow
      simp only [List.all_eq_true, List.mem_range] at hrow
      have hrx := hrow r hr_lt
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hrx
      rcases hrx with ⟨⟨h1x, h3x⟩, h4x⟩
      have hgb_eq : gRow a b = 80 * q + gRow a x := by
        rw [hb_eq, gRow_add_mul_80 (by omega)]
      have hxor_eq : a ^^^ b = 80 * q + (a ^^^ x) := by
        rw [hb_eq, xor_add_mul_80 ha q x]
      apply eq_F_of_conditions
      · intro i hi
        rw [hgb_eq, hprev i hi b, hb_eq, gRow_add_mul_80 (by omega)]
        intro heq
        have h1x' : gRow i x ≠ gRow a x := h1x i hi
        exact h1x' (by omega)
      · intro j hj
        rw [ih j hj]
        intro heq
        have hinv := congrArg (gRow a) heq
        rw [gRow_involution ha j, gRow_involution ha b] at hinv
        omega
      · intro _ heq
        rw [hgb_eq, hxor_eq] at heq
        have h3x' : gRow a x ≠ a ^^^ x := h3x
        exact h3x' (by omega)
      · intro k hk
        by_cases hgk : gRow a k < b
        · refine Or.inr (Or.inl ⟨gRow a k, hgk, ?_⟩)
          rw [ih (gRow a k) hgk, gRow_involution ha k]
        · have hk_ge22 : 22 ≤ k := by
            apply Classical.byContradiction
            intro hlt22
            have hlt22' : k < 22 := by omega
            have hlt32 := gRow_lt_32_of_lt_22 ha hlt22'
            omega
          have hk_ge_b5 : b ≤ k + 5 := by
            have := gRow_le_add_5 (a := a) hk_ge22
            omega
          have hk_ge_x5 : 80 * q + (x - 5) ≤ k := by
            rw [hb_eq] at hk_ge_b5
            omega
          let k0 := k - 80 * q
          have hk_eq : k = 80 * q + k0 := by dsimp [k0]; omega
          have hk0_ge22 : 22 ≤ k0 := by dsimp [k0]; omega
          have hk0_ge_x5 : x - 5 ≤ k0 := by dsimp [k0]; omega
          have hk0_lt_c : k0 < gRow a x := by
            rw [hgb_eq, hk_eq] at hk
            omega
          have hgk0_ge_x : x ≤ gRow a k0 := by
            rw [hk_eq, gRow_add_mul_80 hk0_ge22, hb_eq] at hgk
            omega
          let t := k0 - (x - 5)
          have ht_lt : t < gRow a x - (x - 5) := by dsimp [t]; omega
          have ht := h4x t ht_lt
          have hk0_eq : 32 + r - 5 + t = k0 := by dsimp [t, x]; omega
          rw [hk0_eq] at ht
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            List.any_eq_true, List.mem_range, beq_iff_eq] at ht
          rcases ht with (hnot | ⟨i, hi, hik⟩) | hxk
          · exact absurd hgk0_ge_x hnot
          · refine Or.inl ⟨i, hi, ?_⟩
            rw [hprev i hi b, hb_eq, gRow_add_mul_80 (by omega), hik, hk_eq]
          · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
            rw [hxor_eq, hxk, hk_eq]

/-- Verified exact formula `F a b = gRow a b` for all `a < 10` and all `b : Nat`. -/
theorem row_lt_10_eq_gRow : ∀ (a : Nat), a < 10 → ∀ (b : Nat), F a b = gRow a b
  | 0, ha => row_eq_gRow_aux 0 ha (fun i hi => by omega)
  | 1, ha => row_eq_gRow_aux 1 ha (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; exact row_lt_10_eq_gRow 0 (by omega))
  | 2, ha => row_eq_gRow_aux 2 ha (fun i hi =>
      row_lt_10_eq_gRow i (by omega))
  | 3, ha => row_eq_gRow_aux 3 ha (fun i hi =>
      row_lt_10_eq_gRow i (by omega))
  | 4, ha => row_eq_gRow_aux 4 ha (fun i hi =>
      row_lt_10_eq_gRow i (by omega))
  | 5, ha => row_eq_gRow_aux 5 ha (fun i hi =>
      row_lt_10_eq_gRow i (by omega))
  | 6, ha => row_eq_gRow_aux 6 ha (fun i hi =>
      row_lt_10_eq_gRow i (by omega))
  | 7, ha => row_eq_gRow_aux 7 ha (fun i hi =>
      row_lt_10_eq_gRow i (by omega))
  | 8, ha => row_eq_gRow_aux 8 ha (fun i hi =>
      row_lt_10_eq_gRow i (by omega))
  | 9, ha => row_eq_gRow_aux 9 ha (fun i hi =>
      row_lt_10_eq_gRow i (by omega))
  | n + 10, ha => by omega

/-- Period-10 offset for Row 9 (`u_9 = 5`, `e_9 = 1`). -/
def delta9 (b : Nat) : Int :=
  if 2 ≤ b % 10 && b % 10 ≤ 6 then 5 else -5

/-- Concrete Row 9 Theorem (`p04-proof-architect-1`):
for all `b ≥ 22`, `(F 9 b : Int) = (b : Int) + delta9 b`. -/
theorem row9_formula (b : Nat) (hb : 22 ≤ b) :
    (F 9 b : Int) = (b : Int) + delta9 b := by
  rw [row_lt_10_eq_gRow 9 (by omega) b]
  have h1 : ¬ (b < 22) := by omega
  dsimp [gRow]
  simp only [h1, ↓reduceIte]
  change (Int.toNat ((b : Int) + delta9 b) : Int) = (b : Int) + delta9 b
  dsimp [delta9]
  split <;> omega

/-! ## Section 4: Unconditional DFA State Lower Bounds (`5 ≤ Q_LSB` and `3 ≤ Q_MSB`) -/

private theorem five_is_prime : IsPrime 5 := by
  refine ⟨by omega, fun a b hab => ?_⟩
  have ha : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have hb : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  have hmod : (a * b) % 5 = 0 := Nat.mod_eq_zero_of_dvd hab
  rw [Nat.mul_mod] at hmod
  rcases ha with ha0 | ha1 | ha2 | ha3 | ha4 <;>
    rcases hb with hb0 | hb1 | hb2 | hb3 | hb4 <;>
    simp_all [Nat.dvd_iff_mod_eq_zero]

/-- Any LSB-first DFA recognizing `PassP04LangLSB` needs at least `5` states (`u_9 = 5`). -/
theorem passP04_lsb_dfa_states_ge_five :
    ∀ (Q : Nat) (d : FinDFA (Fin 8) Q),
      (∀ w : List (Fin 8), PassP04LangLSB w ↔ d.accepts w) → 5 ≤ Q := by
  intro Q d hd
  have h := row_odd_period_prime_power_lb_dfa d hd 9 1 5 5 1 1 22 5 delta9
    rfl five_is_prime (Nat.le_refl 1) (by decide) row9_formula
    (fun b => by
      dsimp [delta9]
      have hm : (b + 2 ^ 1 * 5) % 10 = b % 10 := by omega
      rw [hm])
    (fun b => by
      dsimp [delta9]
      split <;> omega)
    ⟨0, by decide⟩
  simpa using h

/-- Unconditional MSB-first DFA State Lower Bound:
any DFA over `Fin 8` recognizing `PassP04Lang` needs at least `3` states (`2^n ≥ 5`). -/
theorem passP04_dfa_states_ge_three :
    ∀ (n : Nat) (d : FinDFA (Fin 8) n),
      (∀ w : List (Fin 8), PassP04Lang w ↔ d.accepts w) → 3 ≤ n := by
  intro n d hd
  obtain ⟨d_rev, hd_rev⟩ := Regularity.reverse_pow2 d hd
  have hlsb : ∀ w : List (Fin 8), PassP04LangLSB w ↔ d_rev.accepts w := by
    intro w
    have heq : PassP04LangLSB w ↔ PassP04Lang w.reverse := by
      simp [PassP04LangLSB, PassP04Lang, PassP04Word, decodeLSB, List.map_reverse]
    exact heq.trans (hd_rev w)
  have h5 : 5 ≤ 2 ^ n := passP04_lsb_dfa_states_ge_five (2 ^ n) d_rev hlsb
  apply Classical.byContradiction
  intro hlt
  have hle : n ≤ 2 := by omega
  have hpow : 2 ^ n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle
  omega

/-! ## Section 5: Exact Closed-Form Rows 0 & 1, Diagonal `F(a, a) = 1`, and Saturation -/

private theorem gRow0_odd_small_ok :
    (List.range 11).all (fun k => decide (gRow 0 (2 * k + 1) = 2 * k + 2)) = true := by
  decide

private theorem gRow0_even_small_ok :
    (List.range 11).all (fun k => decide (gRow 0 (2 * k + 2) = 2 * k + 1)) = true := by
  decide

private theorem gRow1_small_ok :
    (List.range 22).all (fun b => decide (b < 3 || gRow 1 b = b)) = true := by
  decide

/-- Exact Row 0 formula for odd `b`: `F 0 (2k + 1) = 2k + 2`. -/
theorem F_zero_odd (k : Nat) : F 0 (2 * k + 1) = 2 * k + 2 := by
  rw [row_lt_10_eq_gRow 0 (by omega) (2 * k + 1)]
  by_cases hlt : 2 * k + 1 < 22
  · have h := gRow0_odd_small_ok
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact h k (by omega)
  · have hm : (2 * k + 1) % 2 = 1 := by omega
    dsimp [gRow, deltaVal]
    simp only [hlt, ↓reduceIte, hm, beq_self_eq_true]
    omega

/-- Exact Row 0 formula for positive even `b`: `F 0 (2k + 2) = 2k + 1`. -/
theorem F_zero_even (k : Nat) : F 0 (2 * k + 2) = 2 * k + 1 := by
  rw [row_lt_10_eq_gRow 0 (by omega) (2 * k + 2)]
  by_cases hlt : 2 * k + 2 < 22
  · have h := gRow0_even_small_ok
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact h k (by omega)
  · have hm : ((2 * k + 2) % 2 == 1) = false := by
      have : (2 * k + 2) % 2 = 0 := by omega
      simp [this]
    dsimp [gRow, deltaVal]
    simp only [hlt, ↓reduceIte, hm, Bool.false_eq_true]
    omega

/-- Exact Row 1 formula for `b ≥ 3`: `F 1 b = b`. -/
theorem F_one_ge_three {b : Nat} (hb : 3 ≤ b) : F 1 b = b := by
  rw [row_lt_10_eq_gRow 1 (by omega) b]
  by_cases hlt : b < 22
  · have h := gRow1_small_ok
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.or_eq_true] at h
    rcases h b hlt with hbad | heq
    · omega
    · exact heq
  · dsimp [gRow, deltaVal]
    simp only [hlt, ↓reduceIte]
    omega

private theorem F_one_lt_of_lt {i a : Nat} (ha : 3 ≤ a) (hi : i < a) : F 1 i < a := by
  rcases i with _ | _ | _ | i'
  · rw [row_lt_10_eq_gRow 1 (by omega) 0]; change 2 < a; omega
  · rw [row_lt_10_eq_gRow 1 (by omega) 1]; change 1 < a; omega
  · rw [row_lt_10_eq_gRow 1 (by omega) 2]; change 0 < a; omega
  · rw [F_one_ge_three (by omega)]; exact hi

/-- Exact Diagonal Theorem: `F a a = 1` for all `a ≥ 3`. -/
theorem F_diag_ge_three {a : Nat} (ha : 3 ≤ a) : F a a = 1 := by
  apply eq_F_of_conditions
  · intro i hi heq
    have h1 : F 1 i = a := (F_eq_iff_cyclic i a 1).mp heq
    have hlt := F_one_lt_of_lt ha hi
    omega
  · intro j hj heq
    rw [F_symm] at heq
    have h1 : F 1 j = a := (F_eq_iff_cyclic j a 1).mp heq
    have hlt := F_one_lt_of_lt ha hj
    omega
  · intro _ heq
    rw [Nat.xor_self] at heq
    omega
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    refine Or.inr (Or.inr ⟨by omega, ?_⟩)
    exact Nat.xor_self a

/-- Exact Odd-Successor Theorem: `F (2k + 1) (2k + 2) = 0` for all `k : Nat`. -/
theorem F_odd_succ (k : Nat) : F (2 * k + 1) (2 * k + 2) = 0 := by
  apply eq_F_of_conditions
  · intro i hi heq
    have h0 : F 0 i = 2 * k + 2 := (F_eq_iff_cyclic i (2 * k + 2) 0).mp heq
    rw [← F_zero_odd k] at h0
    have hi_eq := F_inj_right 0 h0
    omega
  · intro j hj heq
    rw [F_symm] at heq
    have h0 : F 0 j = 2 * k + 1 := (F_eq_iff_cyclic j (2 * k + 1) 0).mp heq
    rw [← F_zero_even k] at h0
    have hj_eq := F_inj_right 0 h0
    omega
  · intro _ heq
    have h1 : ((2 * k + 1) ^^^ (2 * k + 2)) ^^^ (2 * k + 2) = 0 ^^^ (2 * k + 2) :=
      congrArg (· ^^^ (2 * k + 2)) heq.symm
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h1
    omega
  · intro m hm
    omega

/-- Infinitely many pairs `(a, b)` with `b ≥ a` saturate `|F a b - b| ≤ a + 1`. -/
theorem F_odd_succ_saturates (k : Nat) :
    ((2 * k + 2 : Nat) : Int) - (F (2 * k + 1) (2 * k + 2) : Int) =
      ((2 * k + 1 : Nat) : Int) + 1 := by
  rw [F_odd_succ]
  omega

#print axioms row_lt_10_eq_gRow
#print axioms row9_formula
#print axioms passP04_lsb_dfa_states_ge_five
#print axioms passP04_dfa_states_ge_three
#print axioms F_zero_odd
#print axioms F_zero_even
#print axioms F_one_ge_three
#print axioms F_diag_ge_three
#print axioms F_odd_succ
#print axioms F_odd_succ_saturates

end PassNim
