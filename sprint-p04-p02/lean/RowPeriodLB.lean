/-
RowPeriodLB.lean: Bridge between LSB-first DFA state complexity, 2-tape row slices,
zero-carry LSB indicator bounds, and odd-period prime-power lower bounds for 3-heap
Pass Nim (`PassP04Lang`).
Zero sorry, zero native_decide, standard axioms only.
-/

import Regularity
import PassNimDef
import PassComplement

namespace PassNim

open Regularity

/-! ## Section 1: 2-Tape Binary Encoding and Slice Projection -/

/-- Step function for 2-tape MSB-first binary decoding. -/
def shift2 (x : Nat × Nat) (d : Bool × Bool) : Nat × Nat :=
  (2 * x.1 + d.1.toNat, 2 * x.2 + d.2.toNat)

/-- MSB-first binary decoding of a 2-track word. -/
def decodeMSB2 (w : List (Bool × Bool)) : Nat × Nat :=
  w.foldl shift2 (0, 0)

/-- LSB-first binary decoding of a 2-track word. -/
def decodeLSB2 (w : List (Bool × Bool)) : Nat × Nat :=
  decodeMSB2 w.reverse

/-- Fixed-width LSB-first encoding of a pair `(b, c)`. -/
def encodeLSB2 : Nat → Nat → Nat → List (Bool × Bool)
  | 0, _, _ => []
  | w + 1, b, c => (b % 2 == 1, c % 2 == 1) :: encodeLSB2 w (b / 2) (c / 2)

theorem decodeMSB2_nil : decodeMSB2 [] = (0, 0) := rfl

theorem decodeMSB2_append (w : List (Bool × Bool)) (d : Bool × Bool) :
    decodeMSB2 (w ++ [d]) = shift2 (decodeMSB2 w) d := by
  simp [decodeMSB2, List.foldl_append]

theorem decodeLSB2_nil : decodeLSB2 [] = (0, 0) := rfl

theorem decodeLSB2_cons (d : Bool × Bool) (w : List (Bool × Bool)) :
    decodeLSB2 (d :: w) = shift2 (decodeLSB2 w) d := by
  simp [decodeLSB2, List.reverse_cons, decodeMSB2_append]

private theorem two_mul_div2_add_bit (x : Nat) :
    2 * (x / 2) + (x % 2 == 1).toNat = x := by
  by_cases h : x % 2 = 1 <;> simp_all [Bool.toNat] <;> omega

theorem decodeLSB2_encodeLSB2 :
    ∀ (w b c : Nat), b < 2 ^ w → c < 2 ^ w →
      decodeLSB2 (encodeLSB2 w b c) = (b, c)
  | 0, b, c, hb, hc => by
    have hb0 : b = 0 := by simp at hb; exact hb
    have hc0 : c = 0 := by simp at hc; exact hc
    subst hb0; subst hc0
    rfl
  | w + 1, b, c, hb, hc => by
    have hb' : b / 2 < 2 ^ w := by rw [Nat.pow_succ] at hb; omega
    have hc' : c / 2 < 2 ^ w := by rw [Nat.pow_succ] at hc; omega
    dsimp [encodeLSB2]
    rw [decodeLSB2_cons, decodeLSB2_encodeLSB2 w (b / 2) (c / 2) hb' hc']
    dsimp [shift2]
    exact Prod.ext (two_mul_div2_add_bit b) (two_mul_div2_add_bit c)

/-- 2-tape LSB-first language of the `a`-th row: accepts `(b, c)` iff `c = F a b`. -/
def RowLangLSB (a : Nat) (w : List (Bool × Bool)) : Prop :=
  (decodeLSB2 w).2 = F a (decodeLSB2 w).1

theorem rowLangLSB_encodeLSB2 {a w b c : Nat} (hb : b < 2 ^ w) (hc : c < 2 ^ w) :
    RowLangLSB a (encodeLSB2 w b c) ↔ c = F a b := by
  simp [RowLangLSB, decodeLSB2_encodeLSB2 w b c hb hc]

/-- Bit-length of a natural number (`bitlen 0 = 0`). -/
def bitlen : Nat → Nat
  | 0 => 0
  | n + 1 => bitlen ((n + 1) / 2) + 1

theorem lt_two_pow_bitlen : ∀ n : Nat, n < 2 ^ bitlen n
  | 0 => by simp [bitlen]
  | n + 1 => by
    have ih := lt_two_pow_bitlen ((n + 1) / 2)
    have hpow : 2 ^ bitlen (n + 1) = 2 * 2 ^ bitlen ((n + 1) / 2) := by
      simp [bitlen, Nat.pow_succ, Nat.mul_comm]
    omega

theorem lt_two_pow_self : ∀ n : Nat, n < 2 ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := lt_two_pow_self n
    rw [Nat.pow_succ]
    omega

theorem encodeLSB_succ (w : Nat) (h : Heaps) :
    encodeLSB (w + 1) h =
      ⟨h.a % 2 == 1, h.b % 2 == 1, h.c % 2 == 1⟩ ::
        encodeLSB w ⟨h.a / 2, h.b / 2, h.c / 2⟩ := by
  simp [encodeLSB, encodeMSB, List.reverse_append]

theorem decodeLSB_encodeLSB_append :
    ∀ (k : Nat) (low : Heaps), fits k low → ∀ (high : List Column),
      decodeLSB (encodeLSB k low ++ high) = combine (decodeLSB high) k low
  | 0, low, hf, high => by
    rcases low with ⟨a, b, c⟩
    simp [fits] at hf
    rcases hf with ⟨rfl, rfl, rfl⟩
    simp [encodeLSB, encodeMSB, combine]
  | k + 1, low, hf, high => by
    have hf' : fits k ⟨low.a / 2, low.b / 2, low.c / 2⟩ := by
      simp [fits, Nat.pow_succ] at hf ⊢
      omega
    rw [encodeLSB_succ, List.cons_append, decodeLSB_cons,
      decodeLSB_encodeLSB_append k ⟨low.a / 2, low.b / 2, low.c / 2⟩ hf' high]
    rcases decodeLSB high with ⟨A, B, C⟩
    rcases low with ⟨a, b, c⟩
    simp only [shift, combine, Heaps.mk.injEq, Nat.pow_succ, ← Nat.mul_assoc]
    have ha := two_mul_div2_add_bit a
    have hb := two_mul_div2_add_bit b
    have hc := two_mul_div2_add_bit c
    exact ⟨by omega, by omega, by omega⟩

private def zipA (m a t : Nat) : List (Bool × Bool) → List Column
  | [] => encodeLSB (m - t) ⟨a / 2 ^ t, 0, 0⟩
  | (b, c) :: u => ⟨(a / 2 ^ t) % 2 == 1, b, c⟩ :: zipA m a (t + 1) u

private theorem div_pow_lt_sub {m a t : Nat} (ha : a < 2 ^ m) :
    a / 2 ^ t < 2 ^ (m - t) := by
  by_cases htm : t ≤ m
  · have hpow : 2 ^ m = 2 ^ (m - t) * 2 ^ t := by
      rw [← Nat.pow_add, Nat.sub_add_cancel htm]
    rw [hpow] at ha
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha)
  · have hm : m - t = 0 := by omega
    have hpow : 2 ^ m ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    have hdiv : a / 2 ^ t = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha hpow)
    rw [hm, hdiv]
    decide

private theorem decodeLSB_zipA (m a : Nat) (ha : a < 2 ^ m) :
    ∀ (t : Nat) (w : List (Bool × Bool)),
      decodeLSB (zipA m a t w) = ⟨a / 2 ^ t, (decodeLSB2 w).1, (decodeLSB2 w).2⟩
  | t, [] => by
    dsimp [zipA]
    have hfits : fits (m - t) ⟨a / 2 ^ t, 0, 0⟩ := by
      refine ⟨div_pow_lt_sub ha, Nat.pow_pos (by omega), Nat.pow_pos (by omega)⟩
    rw [decodeLSB_encodeLSB (m - t) ⟨a / 2 ^ t, 0, 0⟩ hfits, decodeLSB2_nil]
  | t, (b, c) :: u => by
    dsimp [zipA]
    rw [decodeLSB_cons, decodeLSB_zipA m a ha (t + 1) u, decodeLSB2_cons]
    dsimp [shift, shift2]
    have hdiv : (a / 2 ^ t) / 2 = a / 2 ^ (t + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    have hbit : 2 * (a / 2 ^ (t + 1)) + ((a / 2 ^ t) % 2 == 1).toNat = a / 2 ^ t := by
      rw [← hdiv]
      exact two_mul_div2_add_bit (a / 2 ^ t)
    exact congrArg (fun x => Heaps.mk x _ _) hbit

private theorem zipA_ge (m a : Nat) (ha : a < 2 ^ m) :
    ∀ (t : Nat) (w : List (Bool × Bool)), m ≤ t → zipA m a t w = zipA m a m w
  | t, [], hmt => by
    have h1 : m - t = 0 := by omega
    have h2 : m - m = 0 := Nat.sub_self m
    dsimp [zipA]
    rw [h1, h2]
    rfl
  | t, (b, c) :: u, hmt => by
    have hpow_t : 2 ^ m ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hmt
    have hpow_m : 2 ^ m ≤ 2 ^ m := Nat.le_refl _
    have hdt : a / 2 ^ t = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha hpow_t)
    have hdm : a / 2 ^ m = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha hpow_m)
    dsimp [zipA]
    rw [hdt, hdm, zipA_ge m a ha (t + 1) u (by omega), zipA_ge m a ha (m + 1) u (by omega)]

/-- Slice Projection Lemma: if `PassP04Lang` is regular, then for every fixed `a`,
the 2-tape LSB slice language `RowLangLSB a` is regular (with `Q * (bitlen a + 1)` states). -/
theorem regular_rowLangLSB_of_regular_passP04_bound
    (h : Regular PassP04Lang) :
    ∃ Q : Nat, 0 < Q ∧ ∀ a : Nat,
      ∃ d : FinDFA (Bool × Bool) (Q * (bitlen a + 1)),
        ∀ w : List (Bool × Bool), RowLangLSB a w ↔ d.accepts w := by
  have hlsb : Regular PassP04LangLSB := regular_passP04Lang_iff_lsb.mp h
  obtain ⟨Q, d, hd⟩ := hlsb
  have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) d.init.isLt
  refine ⟨Q, hQ, fun a => ?_⟩
  let m := bitlen a
  have ha : a < 2 ^ m := lt_two_pow_bitlen a
  let enc (q : Fin Q) (t : Fin (m + 1)) : Fin (Q * (m + 1)) :=
    ⟨q.val * (m + 1) + t.val, by
      have hq : q.val + 1 ≤ Q := q.isLt
      have hmul : (q.val + 1) * (m + 1) ≤ Q * (m + 1) := Nat.mul_le_mul_right (m + 1) hq
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega⟩
  let decQ (s : Fin (Q * (m + 1))) : Fin Q :=
    ⟨s.val / (m + 1), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq s.isLt (Nat.mul_comm Q (m + 1)))⟩
  let decT (s : Fin (Q * (m + 1))) : Fin (m + 1) :=
    ⟨s.val % (m + 1), Nat.mod_lt s.val (Nat.zero_lt_succ m)⟩
  have hdecQ : ∀ q t, decQ (enc q t) = q := by
    intro q t; apply Fin.ext; dsimp [decQ, enc]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_succ m),
      Nat.div_eq_of_lt t.isLt, Nat.zero_add]
  have hdecT : ∀ q t, decT (enc q t) = t := by
    intro q t; apply Fin.ext; dsimp [decT, enc]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]
  let d' : FinDFA (Bool × Bool) (Q * (m + 1)) :=
    ⟨enc d.init ⟨0, Nat.zero_lt_succ m⟩,
     fun s bc =>
       let q := decQ s
       let t := decT s
       let col := Column.toFin8 ⟨(a / 2 ^ t.val) % 2 == 1, bc.1, bc.2⟩
       let t' : Fin (m + 1) := if hlt : t.val < m then ⟨t.val + 1, by omega⟩ else t
       enc (d.step q col) t',
     fun s =>
       let q := decQ s
       let t := decT s
       d.accept (d.run q ((encodeLSB (m - t.val) ⟨a / 2 ^ t.val, 0, 0⟩).map Column.toFin8))⟩
  refine ⟨d', fun w => ?_⟩
  have hrun : ∀ (w : List (Bool × Bool)) (q : Fin Q) (t : Fin (m + 1)),
      d'.accept (d'.run (enc q t) w) =
        d.accept (d.run q ((zipA m a t.val w).map Column.toFin8)) := by
    intro w
    induction w with
    | nil =>
      intro q t
      simp only [DFA.run_nil, zipA]
      dsimp [d']
      rw [hdecQ, hdecT]
    | cons bc u ih =>
      intro q t
      simp only [DFA.run_cons, zipA, List.map_cons]
      have hstep : d'.step (enc q t) bc =
          enc (d.step q (Column.toFin8 ⟨(a / 2 ^ t.val) % 2 == 1, bc.1, bc.2⟩))
            (if hlt : t.val < m then ⟨t.val + 1, by omega⟩ else t) := by
        simp only [d', hdecQ, hdecT]
      rw [hstep, ih]
      by_cases hlt : t.val < m
      · simp [hlt]
      · have htm : m ≤ t.val := by omega
        have heqm : t.val = m := by have := t.isLt; omega
        simp only [hlt, ↓reduceDIte]
        rw [heqm, zipA_ge m a ha (m + 1) u (by omega)]
  have hacc : d'.accepts w ↔ d.accepts ((zipA m a 0 w).map Column.toFin8) := by
    change d'.accept (d'.run (enc d.init ⟨0, Nat.zero_lt_succ m⟩) w) = true ↔ _
    rw [hrun w d.init ⟨0, Nat.zero_lt_succ m⟩]
    rfl
  have hmap : ((zipA m a 0 w).map Column.toFin8).map Column.ofFin8 = zipA m a 0 w := by
    rw [List.map_map]
    have hcomp : Column.ofFin8 ∘ Column.toFin8 = id := funext Column.ofFin8_toFin8
    rw [hcomp, List.map_id]
  have hdec : decodeLSB (zipA m a 0 w) = ⟨a, (decodeLSB2 w).1, (decodeLSB2 w).2⟩ := by
    simpa using decodeLSB_zipA m a ha 0 w
  have hlang : PassP04LangLSB ((zipA m a 0 w).map Column.toFin8) ↔ RowLangLSB a w := by
    simp only [PassP04LangLSB, hmap, hdec, RowLangLSB, losing_true_iff_eq_F]
  exact hlang.symm.trans ((hd ((zipA m a 0 w).map Column.toFin8)).trans hacc.symm)

theorem regular_rowLangLSB_of_regular_passP04
    (h : Regular PassP04Lang) (a : Nat) :
    Regular (RowLangLSB a) := by
  obtain ⟨Q, _, hQ⟩ := regular_rowLangLSB_of_regular_passP04_bound h
  obtain ⟨d, hd⟩ := hQ a
  exact ⟨Q * (bitlen a + 1), d, hd⟩

/-! ## Section 2: LSB Zero-Carry State Factoring & Indicator Lower Bound -/

/-- State reached by LSB-first DFA `d` after feeding the `k`-bit block `⟨a, x, y⟩`. -/
def prefixState {Q : Nat} (d : FinDFA (Fin 8) Q) (k a x y : Nat) : Fin Q :=
  d.eval ((encodeLSB k ⟨a, x, y⟩).map Column.toFin8)

/-- Suffix acceptance from state `q` on the upper bits `(a_hi, n, n)`. -/
def suffixAccept {Q : Nat} (d : FinDFA (Fin 8) Q) (a_hi n : Nat) (q : Fin Q) : Bool :=
  d.accept (d.run q ((encodeLSB (a_hi + n) ⟨a_hi, n, n⟩).map Column.toFin8))

/-- Core LSB Zero-Carry State-Factoring Theorem:
for any `a, k, x, y` with `x < 2^k` and `y < 2^k`, the predicate
`n ↦ (F a (2^k * n + x) = 2^k * n + y)` depends only on `a / 2^k` and
`prefixState d k (a % 2^k) x y : Fin Q`. -/
theorem lsb_zero_carry_state_factor {Q : Nat} (d : FinDFA (Fin 8) Q)
    (hd : ∀ w : List (Fin 8), PassP04LangLSB w ↔ d.accepts w)
    {a k x y : Nat} (hx : x < 2 ^ k) (hy : y < 2 ^ k) (n : Nat) :
    F a (2 ^ k * n + x) = 2 ^ k * n + y ↔
      suffixAccept d (a / 2 ^ k) n (prefixState d k (a % 2 ^ k) x y) = true := by
  have hmod : a % 2 ^ k < 2 ^ k := Nat.mod_lt a (Nat.pow_pos (by omega))
  have hfits_low : fits k ⟨a % 2 ^ k, x, y⟩ := ⟨hmod, hx, hy⟩
  have hahi : a / 2 ^ k < 2 ^ (a / 2 ^ k + n) :=
    Nat.lt_of_lt_of_le (lt_two_pow_self (a / 2 ^ k))
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
  have hn : n < 2 ^ (a / 2 ^ k + n) :=
    Nat.lt_of_lt_of_le (lt_two_pow_self n)
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
  have hfits_hi : fits (a / 2 ^ k + n) ⟨a / 2 ^ k, n, n⟩ := ⟨hahi, hn, hn⟩
  let low := encodeLSB k ⟨a % 2 ^ k, x, y⟩
  let high := encodeLSB (a / 2 ^ k + n) ⟨a / 2 ^ k, n, n⟩
  have hdec_hi : decodeLSB high = ⟨a / 2 ^ k, n, n⟩ := decodeLSB_encodeLSB _ _ hfits_hi
  have hdec : decodeLSB (low ++ high) = ⟨a, 2 ^ k * n + x, 2 ^ k * n + y⟩ := by
    rw [decodeLSB_encodeLSB_append k ⟨a % 2 ^ k, x, y⟩ hfits_low high, hdec_hi]
    simp only [combine, Heaps.mk.injEq]
    have ha_div : a / 2 ^ k * 2 ^ k + a % 2 ^ k = a := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod a (2 ^ k)
    exact ⟨ha_div, Nat.mul_comm n (2 ^ k) ▸ rfl, Nat.mul_comm n (2 ^ k) ▸ rfl⟩
  have hmap : ((low ++ high).map Column.toFin8).map Column.ofFin8 = low ++ high := by
    rw [List.map_map]
    have hcomp : Column.ofFin8 ∘ Column.toFin8 = id := funext Column.ofFin8_toFin8
    rw [hcomp, List.map_id]
  have hlang : PassP04LangLSB ((low ++ high).map Column.toFin8) ↔
      F a (2 ^ k * n + x) = 2 ^ k * n + y := by
    simp only [PassP04LangLSB, hmap, hdec, losing_true_iff_eq_F, eq_comm]
  have heval : d.accepts ((low ++ high).map Column.toFin8) ↔
      suffixAccept d (a / 2 ^ k) n (prefixState d k (a % 2 ^ k) x y) = true := by
    simp only [DFA.accepts, List.map_append, DFA.eval_append, suffixAccept, prefixState]
    rfl
  exact hlang.symm.trans ((hd _).trans heval)

/-- Uniform version when `a < 2^k` (`a / 2^k = 0`, `a % 2^k = a`). -/
theorem lsb_zero_carry_uniform_factor {Q : Nat} (d : FinDFA (Fin 8) Q)
    (hd : ∀ w : List (Fin 8), PassP04LangLSB w ↔ d.accepts w)
    {a k x y : Nat} (ha : a < 2 ^ k) (hx : x < 2 ^ k) (hy : y < 2 ^ k) (n : Nat) :
    F a (2 ^ k * n + x) = 2 ^ k * n + y ↔
      suffixAccept d 0 n (prefixState d k a x y) = true := by
  have hdiv : a / 2 ^ k = 0 := Nat.div_eq_of_lt ha
  have hmod : a % 2 ^ k = a := Nat.mod_eq_of_lt ha
  simpa [hdiv, hmod] using lsb_zero_carry_state_factor (a := a) d hd hx hy n

/-- LSB Indicator Lower Bound Theorem (uniform across `(a, x, y) ∈ [0, 2^k)^3`):
if `PassP04Lang` is regular, there exists `Q > 0` bounding the number of distinct predicates
`n ↦ (F a (2^k * n + x) = 2^k * n + y)` over all `a, x, y < 2^k`. -/
theorem lsb_indicator_card_bound (h : Regular PassP04Lang) :
    ∃ Q : Nat, 0 < Q ∧ ∀ (k M : Nat) (f : Fin M → Nat × Nat × Nat),
      (∀ i, (f i).1 < 2 ^ k ∧ (f i).2.1 < 2 ^ k ∧ (f i).2.2 < 2 ^ k) →
      (∀ i j, i ≠ j → ∃ n : Nat,
        ¬ (F (f i).1 (2 ^ k * n + (f i).2.1) = 2 ^ k * n + (f i).2.2 ↔
           F (f j).1 (2 ^ k * n + (f j).2.1) = 2 ^ k * n + (f j).2.2)) →
      M ≤ Q := by
  obtain ⟨Q, d, hd⟩ := regular_passP04Lang_iff_lsb.mp h
  have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) d.init.isLt
  refine ⟨Q, hQ, fun k M f hf hdist => ?_⟩
  by_cases hle : M ≤ Q
  · exact hle
  · have hgt : Q + 1 ≤ M := by omega
    let g : Fin (Q + 1) → Fin Q := fun i =>
      let idx : Fin M := ⟨i.val, by omega⟩
      prefixState d k (f idx).1 (f idx).2.1 (f idx).2.2
    obtain ⟨i, j, hij, heq⟩ := fin_pigeonhole g
    let idx1 : Fin M := ⟨i.val, by omega⟩
    let idx2 : Fin M := ⟨j.val, by omega⟩
    have hne : idx1 ≠ idx2 := by
      intro he
      exact hij (Fin.ext (congrArg (Fin.val : Fin M → Nat) he))
    obtain ⟨n, hn⟩ := hdist idx1 idx2 hne
    have h1 := lsb_zero_carry_uniform_factor d hd (hf idx1).1 (hf idx1).2.1 (hf idx1).2.2 n
    have h2 := lsb_zero_carry_uniform_factor d hd (hf idx2).1 (hf idx2).2.1 (hf idx2).2.2 n
    have hst : prefixState d k (f idx1).1 (f idx1).2.1 (f idx1).2.2 =
        prefixState d k (f idx2).1 (f idx2).2.1 (f idx2).2.2 := heq
    rw [hst] at h1
    exact absurd (h1.trans h2.symm) hn

/-- Fixed-`a` arbitrary-`k` LSB Indicator Lower Bound for an explicit LSB-first DFA `d`. -/
theorem lsb_row_indicator_card_bound_dfa {Q : Nat} (d : FinDFA (Fin 8) Q)
    (hd : ∀ w : List (Fin 8), PassP04LangLSB w ↔ d.accepts w) :
    ∀ (a k M : Nat) (x : Fin M → Nat) (δ : Fin M → Int),
      (∀ i, x i < 2 ^ k ∧ (0 : Int) ≤ (x i : Int) + δ i ∧
        (x i : Int) + δ i < ((2 ^ k : Nat) : Int)) →
      (∀ i j, i ≠ j → ∃ n : Nat,
        ¬ ((F a (2 ^ k * n + x i) : Int) = ((2 ^ k * n + x i : Nat) : Int) + δ i ↔
           (F a (2 ^ k * n + x j) : Int) = ((2 ^ k * n + x j : Nat) : Int) + δ j)) →
      M ≤ Q := by
  intro a k M x δ hbound hdist
  by_cases hle : M ≤ Q
  · exact hle
  · have hgt : Q + 1 ≤ M := by omega
    let y : Fin M → Nat := fun i => Int.toNat ((x i : Int) + δ i)
    have hy_eq : ∀ i, (y i : Int) = (x i : Int) + δ i := fun i => by
      have h0 := (hbound i).2.1
      dsimp [y]
      omega
    have hy_lt : ∀ i, y i < 2 ^ k := fun i => by
      have hlt := (hbound i).2.2
      have := hy_eq i
      omega
    let g : Fin (Q + 1) → Fin Q := fun i =>
      let idx : Fin M := ⟨i.val, by omega⟩
      prefixState d k (a % 2 ^ k) (x idx) (y idx)
    obtain ⟨i, j, hij, heq⟩ := fin_pigeonhole g
    let idx1 : Fin M := ⟨i.val, by omega⟩
    let idx2 : Fin M := ⟨j.val, by omega⟩
    have hne : idx1 ≠ idx2 := by
      intro he
      exact hij (Fin.ext (congrArg (Fin.val : Fin M → Nat) he))
    obtain ⟨n, hn⟩ := hdist idx1 idx2 hne
    have h1 := lsb_zero_carry_state_factor (a := a) d hd (hbound idx1).1 (hy_lt idx1) n
    have h2 := lsb_zero_carry_state_factor (a := a) d hd (hbound idx2).1 (hy_lt idx2) n
    have hst : prefixState d k (a % 2 ^ k) (x idx1) (y idx1) =
        prefixState d k (a % 2 ^ k) (x idx2) (y idx2) := heq
    rw [hst] at h1
    have hnat : F a (2 ^ k * n + x idx1) = 2 ^ k * n + y idx1 ↔
        F a (2 ^ k * n + x idx2) = 2 ^ k * n + y idx2 := h1.trans h2.symm
    have hint1 : (F a (2 ^ k * n + x idx1) : Int) =
        ((2 ^ k * n + x idx1 : Nat) : Int) + δ idx1 ↔
        F a (2 ^ k * n + x idx1) = 2 ^ k * n + y idx1 := by
      have := hy_eq idx1; omega
    have hint2 : (F a (2 ^ k * n + x idx2) : Int) =
        ((2 ^ k * n + x idx2 : Nat) : Int) + δ idx2 ↔
        F a (2 ^ k * n + x idx2) = 2 ^ k * n + y idx2 := by
      have := hy_eq idx2; omega
    exact absurd (hint1.trans (hnat.trans hint2.symm)) hn

/-- Fixed-`a` arbitrary-`k` LSB Indicator Lower Bound Theorem with integer offsets `d`:
for any fixed `a : Nat` and ANY `k : Nat` (even `k < bitlen a`), at most `Q` distinct
predicates `n ↦ ((F a (2^k * n + x) : Int) = (2^k * n + x : Int) + d)` can exist
among pairs `(x, d)` satisfying `x < 2^k` and `0 ≤ x + d < 2^k`. -/
theorem lsb_row_indicator_card_bound (h : Regular PassP04Lang) :
    ∃ Q : Nat, 0 < Q ∧ ∀ (a k M : Nat) (x : Fin M → Nat) (δ : Fin M → Int),
      (∀ i, x i < 2 ^ k ∧ (0 : Int) ≤ (x i : Int) + δ i ∧
        (x i : Int) + δ i < ((2 ^ k : Nat) : Int)) →
      (∀ i j, i ≠ j → ∃ n : Nat,
        ¬ ((F a (2 ^ k * n + x i) : Int) = ((2 ^ k * n + x i : Nat) : Int) + δ i ↔
           (F a (2 ^ k * n + x j) : Int) = ((2 ^ k * n + x j : Nat) : Int) + δ j)) →
      M ≤ Q := by
  obtain ⟨Q, d, hd⟩ := regular_passP04Lang_iff_lsb.mp h
  have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) d.init.isLt
  exact ⟨Q, hQ, lsb_row_indicator_card_bound_dfa d hd⟩

/-! ## Section 3: Row Odd-Period Prime-Power Lower Bound -/

/-- Elementary primality predicate (standalone, without Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

private theorem dvd_prime_pow_eq {p : Nat} (hp : IsPrime p) :
    ∀ (α d : Nat), d ∣ p ^ α → ∃ β ≤ α, d = p ^ β
  | 0, d, hd => ⟨0, Nat.le_refl 0, Nat.dvd_one.mp (by simpa using hd)⟩
  | α + 1, d, hd => by
    rw [Nat.pow_succ] at hd
    by_cases hpd : p ∣ d
    · obtain ⟨d', rfl⟩ := hpd
      have hp0 : 0 < p := by have := hp.1; omega
      have hd' : d' ∣ p ^ α := by
        obtain ⟨k, hk⟩ := hd
        refine ⟨k, ?_⟩
        have hmul : p * p ^ α = p * (d' * k) := by
          rw [Nat.mul_comm p (p ^ α), hk, Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left hp0 hmul
      obtain ⟨β, hβα, rfl⟩ := dvd_prime_pow_eq hp α d' hd'
      exact ⟨β + 1, Nat.succ_le_succ hβα, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    · obtain ⟨k, hk⟩ := hd
      have hpk : p ∣ d * k := ⟨p ^ α, by rw [← hk, Nat.mul_comm]⟩
      rcases hp.2 d k hpk with hpd' | ⟨k', rfl⟩
      · exact absurd hpd' hpd
      · have hp0 : 0 < p := by have := hp.1; omega
        have hd' : d ∣ p ^ α := ⟨k', by
          have hmul : p * p ^ α = p * (d * k') := by
            rw [Nat.mul_comm p (p ^ α), hk, Nat.mul_left_comm]
          exact Nat.eq_of_mul_eq_mul_left hp0 hmul⟩
        obtain ⟨β, hβα, rfl⟩ := dvd_prime_pow_eq hp α d hd'
        exact ⟨β, Nat.le_succ_of_le hβα, rfl⟩

private theorem pow_strict_mono {p : Nat} (hp : 2 ≤ p) :
    ∀ {a b : Nat}, a < b → p ^ a < p ^ b := by
  intro a b hab
  induction b with
  | zero => omega
  | succ b ih =>
    rw [Nat.pow_succ]
    have hpos : 0 < p ^ b := Nat.pow_pos (by omega)
    have hmul : p ^ b * 1 < p ^ b * p := Nat.mul_lt_mul_of_pos_left (by omega) hpos
    by_cases he : a = b
    · subst he; omega
    · have h1 := ih (by omega); omega

private theorem pow_dvd_pow_of_le (p : Nat) {a b : Nat} (hab : a ≤ b) :
    p ^ a ∣ p ^ b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact ⟨p ^ k, by rw [Nat.pow_add]⟩

private theorem periodic_mul (A : Nat → Bool) {a : Nat} (ha : ∀ j, A (j + a) = A j) :
    ∀ (q j : Nat), A (j + a * q) = A j
  | 0, j => by simp
  | q + 1, j => by
    rw [Nat.mul_succ, ← Nat.add_assoc, ha, periodic_mul A ha q j]

private theorem periodic_gcd :
    ∀ (s a b : Nat) (A : Nat → Bool), a + b = s →
      (∀ j, A (j + a) = A j) → (∀ j, A (j + b) = A j) →
      ∀ j, A (j + Nat.gcd a b) = A j := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b A hs ha hb j
    cases a with
    | zero => simpa using hb j
    | succ a' =>
      cases b with
      | zero => simpa using ha j
      | succ b' =>
        by_cases hle : a' + 1 ≤ b' + 1
        · have ha_pos : 0 < a' + 1 := Nat.zero_lt_succ a'
          have hmod : ∀ x, A (x + (b' + 1) % (a' + 1)) = A x := by
            intro x
            have hdiv : (b' + 1) % (a' + 1) + (a' + 1) * ((b' + 1) / (a' + 1)) = b' + 1 := by
              have := Nat.div_add_mod (b' + 1) (a' + 1)
              omega
            have h1 : A (x + (b' + 1) % (a' + 1)) =
                A (x + (b' + 1) % (a' + 1) + (a' + 1) * ((b' + 1) / (a' + 1))) :=
              (periodic_mul A ha ((b' + 1) / (a' + 1)) (x + (b' + 1) % (a' + 1))).symm
            rw [h1, Nat.add_assoc, hdiv]
            exact hb x
          have hlt : (b' + 1) % (a' + 1) < a' + 1 := Nat.mod_lt (b' + 1) ha_pos
          have hstep := ih ((b' + 1) % (a' + 1) + (a' + 1)) (by subst hs; omega)
            ((b' + 1) % (a' + 1)) (a' + 1) A rfl hmod ha j
          rw [Nat.gcd_rec (a' + 1) (b' + 1)]
          exact hstep
        · have hb_pos : 0 < b' + 1 := Nat.zero_lt_succ b'
          have hmod : ∀ x, A (x + (a' + 1) % (b' + 1)) = A x := by
            intro x
            have hdiv : (a' + 1) % (b' + 1) + (b' + 1) * ((a' + 1) / (b' + 1)) = a' + 1 := by
              have := Nat.div_add_mod (a' + 1) (b' + 1)
              omega
            have h1 : A (x + (a' + 1) % (b' + 1)) =
                A (x + (a' + 1) % (b' + 1) + (b' + 1) * ((a' + 1) / (b' + 1))) :=
              (periodic_mul A hb ((a' + 1) / (b' + 1)) (x + (a' + 1) % (b' + 1))).symm
            rw [h1, Nat.add_assoc, hdiv]
            exact ha x
          have hlt : (a' + 1) % (b' + 1) < b' + 1 := Nat.mod_lt (a' + 1) hb_pos
          have hstep := ih ((a' + 1) % (b' + 1) + (b' + 1)) (by subst hs; omega)
            ((a' + 1) % (b' + 1)) (b' + 1) A rfl hmod hb j
          rw [Nat.gcd_comm, Nat.gcd_rec (b' + 1) (a' + 1)]
          exact hstep

private theorem gcd_mul_right_aux :
    ∀ (s a b m : Nat), a + b = s → Nat.gcd (a * m) (b * m) = Nat.gcd a b * m := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b m hs
    cases m with
    | zero => simp
    | succ m' =>
      cases a with
      | zero => simp
      | succ a' =>
        cases b with
        | zero => simp
        | succ b' =>
          by_cases hle : a' + 1 ≤ b' + 1
          · have ha_pos : 0 < a' + 1 := Nat.zero_lt_succ a'
            have hlt : (b' + 1) % (a' + 1) < a' + 1 := Nat.mod_lt (b' + 1) ha_pos
            have hmod : ((b' + 1) * (m' + 1)) % ((a' + 1) * (m' + 1)) =
                ((b' + 1) % (a' + 1)) * (m' + 1) :=
              Nat.mul_mod_mul_right (m' + 1) (b' + 1) (a' + 1)
            rw [Nat.gcd_rec ((a' + 1) * (m' + 1)) ((b' + 1) * (m' + 1)), hmod,
              ih ((b' + 1) % (a' + 1) + (a' + 1)) (by subst hs; omega)
                ((b' + 1) % (a' + 1)) (a' + 1) (m' + 1) rfl,
              ← Nat.gcd_rec (a' + 1) (b' + 1)]
          · have hb_pos : 0 < b' + 1 := Nat.zero_lt_succ b'
            have hlt : (a' + 1) % (b' + 1) < b' + 1 := Nat.mod_lt (a' + 1) hb_pos
            have hmod : ((a' + 1) * (m' + 1)) % ((b' + 1) * (m' + 1)) =
                ((a' + 1) % (b' + 1)) * (m' + 1) :=
              Nat.mul_mod_mul_right (m' + 1) (a' + 1) (b' + 1)
            rw [Nat.gcd_comm ((a' + 1) * (m' + 1)) ((b' + 1) * (m' + 1)),
              Nat.gcd_rec ((b' + 1) * (m' + 1)) ((a' + 1) * (m' + 1)), hmod,
              ih ((a' + 1) % (b' + 1) + (b' + 1)) (by subst hs; omega)
                ((a' + 1) % (b' + 1)) (b' + 1) (m' + 1) rfl,
              ← Nat.gcd_rec (b' + 1) (a' + 1), Nat.gcd_comm]

private theorem periodic_of_dvd (A : Nat → Bool) {d K : Nat}
    (hd : ∀ j, A (j + d) = A j) (hdvd : d ∣ K) :
    ∀ j, A (j + K) = A j := by
  obtain ⟨q, rfl⟩ := hdvd
  exact periodic_mul A hd q

private theorem prime_power_translates_distinct
    {p α m : Nat} (hp : IsPrime p) (hα : 1 ≤ α)
    (A : Nat → Bool)
    (hper : ∀ j, A (j + p ^ α * m) = A j)
    (hnot : ¬ (∀ j, A (j + (p ^ α * m) / p) = A j)) :
    ∀ r₁ r₂ : Fin (p ^ α), r₁ ≠ r₂ →
      ∃ j : Nat, A (j + r₁.val * m) ≠ A (j + r₂.val * m) := by
  have shift_diff_period :
      ∀ {r₁ r₂ : Fin (p ^ α)}, r₁.val < r₂.val →
        (∀ j, A (j + r₁.val * m) = A (j + r₂.val * m)) →
        ∀ j, A (j + (r₂.val - r₁.val) * m) = A j := by
    intro r₁ r₂ hlt hall j
    let c := p ^ α - r₁.val
    have hc_eq : c + r₁.val = p ^ α := by have := r₁.isLt; omega
    have hc_eq2 : c + r₂.val = (r₂.val - r₁.val) + p ^ α := by have := r₁.isLt; omega
    have h1 : A (j + c * m + r₁.val * m) = A j := by
      rw [Nat.add_assoc, ← Nat.add_mul, hc_eq]
      exact hper j
    have h2 : A (j + c * m + r₂.val * m) = A (j + (r₂.val - r₁.val) * m) := by
      rw [Nat.add_assoc, ← Nat.add_mul, hc_eq2, Nat.add_mul, ← Nat.add_assoc]
      exact hper (j + (r₂.val - r₁.val) * m)
    exact (h2.symm.trans ((hall (j + c * m)).symm.trans h1))
  have contra_of_lt :
      ∀ {r₁ r₂ : Fin (p ^ α)}, r₁.val < r₂.val →
        (∀ j, A (j + r₁.val * m) = A (j + r₂.val * m)) → False := by
    intro r₁ r₂ hlt hall
    let Δ := r₂.val - r₁.val
    have hΔ_pos : 0 < Δ := by omega
    have hΔ_lt : Δ < p ^ α := by have := r₂.isLt; omega
    have hperΔ : ∀ j, A (j + Δ * m) = A j := shift_diff_period hlt hall
    have hperg : ∀ j, A (j + Nat.gcd (Δ * m) (p ^ α * m)) = A j :=
      periodic_gcd (Δ * m + p ^ α * m) (Δ * m) (p ^ α * m) A rfl hperΔ hper
    have hgcd_eq : Nat.gcd (Δ * m) (p ^ α * m) = Nat.gcd Δ (p ^ α) * m :=
      gcd_mul_right_aux (Δ + p ^ α) Δ (p ^ α) m rfl
    rw [hgcd_eq] at hperg
    let g := Nat.gcd Δ (p ^ α)
    have hg_dvd_Δ : g ∣ Δ := Nat.gcd_dvd_left Δ (p ^ α)
    have hg_dvd_p : g ∣ p ^ α := Nat.gcd_dvd_right Δ (p ^ α)
    have hg_le : g ≤ Δ := Nat.le_of_dvd hΔ_pos hg_dvd_Δ
    have hg_lt : g < p ^ α := Nat.lt_of_le_of_lt hg_le hΔ_lt
    obtain ⟨β, hβα, hg_pow⟩ := dvd_prime_pow_eq hp α g hg_dvd_p
    have hβ_lt : β < α := by
      by_cases he : β = α
      · subst he; rw [hg_pow] at hg_lt; exact absurd hg_lt (Nat.lt_irrefl _)
      · omega
    have hβ_le : β ≤ α - 1 := by omega
    have hg_dvd_pred : g ∣ p ^ (α - 1) := by
      rw [hg_pow]
      exact pow_dvd_pow_of_le p hβ_le
    have hdiv_p : (p ^ α * m) / p = p ^ (α - 1) * m := by
      have hp0 : 0 < p := by have := hp.1; omega
      cases α with
      | zero => omega
      | succ α' =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.pow_succ, Nat.mul_right_comm (p ^ α') p m]
        exact Nat.mul_div_cancel _ hp0
    have hdvd_target : g * m ∣ (p ^ α * m) / p := by
      rw [hdiv_p]
      exact Nat.mul_dvd_mul_right hg_dvd_pred m
    exact hnot (periodic_of_dvd A hperg hdvd_target)
  intro r₁ r₂ hne
  apply Classical.byContradiction
  intro hcontra
  have hall : ∀ j, A (j + r₁.val * m) = A (j + r₂.val * m) := by
    intro j
    apply Classical.byContradiction
    intro hdiff
    exact hcontra ⟨j, hdiff⟩
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · exact contra_of_lt hlt hall
  · exact contra_of_lt hgt (fun j => (hall j).symm)

private theorem pow_two_invertible_mod_odd (u : Nat) (hu : u % 2 = 1) :
    ∀ (s j : Nat), ∃ n : Nat, (2 ^ s * n) % u = j % u
  | 0, j => ⟨j, by simp⟩
  | s + 1, j => by
    obtain ⟨n', hn'⟩ := pow_two_invertible_mod_odd u hu s j
    by_cases hev : n' % 2 = 0
    · refine ⟨n' / 2, ?_⟩
      have h2 : 2 * (n' / 2) = n' := by omega
      rw [Nat.pow_succ, Nat.mul_assoc, h2]
      exact hn'
    · refine ⟨(n' + u) / 2, ?_⟩
      have h2 : 2 * ((n' + u) / 2) = n' + u := by omega
      rw [Nat.pow_succ, Nat.mul_assoc, h2, Nat.mul_add, Nat.add_mod,
        Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]
      exact hn'

private theorem periodic_int_mul (δ : Nat → Int) {P : Nat} (hper : ∀ b, δ (b + P) = δ b) :
    ∀ (q b : Nat), δ (b + q * P) = δ b
  | 0, b => by simp
  | q + 1, b => by
    rw [Nat.succ_mul, ← Nat.add_assoc, hper, periodic_int_mul δ hper q b]

private theorem periodic_int_of_mod_eq (δ : Nat → Int) {P : Nat}
    (hper : ∀ b, δ (b + P) = δ b) {b₁ b₂ : Nat} (hmod : b₁ % P = b₂ % P) :
    δ b₁ = δ b₂ := by
  have h1 : b₁ = b₁ % P + (b₁ / P) * P := by
    have := Nat.div_add_mod b₁ P
    rw [Nat.mul_comm] at this
    omega
  have h2 : b₂ = b₂ % P + (b₂ / P) * P := by
    have := Nat.div_add_mod b₂ P
    rw [Nat.mul_comm] at this
    omega
  rw [h1, periodic_int_mul δ hper, hmod, ← periodic_int_mul δ hper (b₂ / P), ← h2]

/-- Explicit LSB-first DFA version of `row_odd_period_prime_power_lb`. -/
theorem row_odd_period_prime_power_lb_dfa {Q : Nat} (d : FinDFA (Fin 8) Q)
    (hd : ∀ w : List (Fin 8), PassP04LangLSB w ↔ d.accepts w) :
    ∀ (a e u p α m B D : Nat) (δ : Nat → Int),
      u % 2 = 1 → IsPrime p → 1 ≤ α → u = p ^ α * m →
      (∀ b ≥ B, (F a b : Int) = (b : Int) + δ b) →
      (∀ b, δ (b + 2 ^ e * u) = δ b) →
      (∀ b, -(D : Int) ≤ δ b ∧ δ b ≤ (D : Int)) →
      (∃ b₀ : Nat, δ (b₀ + 2 ^ e * (u / p)) ≠ δ b₀) →
      p ^ α ≤ Q := by
  intro a e u p α m B D δ hu_odd hp hα hu_eq hF hper hD ⟨b₀, hb0⟩
  let hbound := lsb_row_indicator_card_bound_dfa d hd
  let d₀ : Int := δ b₀
  let A : Nat → Bool := fun j => decide (δ (b₀ + 2 ^ e * j) = d₀)
  have hA_per : ∀ j, A (j + p ^ α * m) = A j := by
    intro j
    dsimp [A]
    have harg : b₀ + 2 ^ e * (j + p ^ α * m) = b₀ + 2 ^ e * j + 2 ^ e * u := by
      rw [hu_eq, Nat.mul_add, Nat.add_assoc]
    rw [harg, hper]
  have hA_not : ¬ (∀ j, A (j + (p ^ α * m) / p) = A j) := by
    intro hall
    have h0 := hall 0
    dsimp [A] at h0
    rw [Nat.zero_add, ← hu_eq] at h0
    have htrue : decide (δ (b₀ + 2 ^ e * 0) = d₀) = true := by simp [d₀]
    have h0' : decide (δ (b₀ + 2 ^ e * (u / p)) = d₀) = true := by
      simpa using h0.trans htrue
    exact hb0 (of_decide_eq_true h0')
  have htrans := prime_power_translates_distinct hp hα A hA_per hA_not
  let P : Nat := 2 ^ e * u
  have hP_pos : 0 < P := by
    have hu_pos : 0 < u := by omega
    exact Nat.mul_pos (Nat.pow_pos (by omega)) hu_pos
  let k : Nat := e + B + 2 * D + P
  have hek : e ≤ k := by omega
  have hpow_gt : B + 2 * D + P < 2 ^ k :=
    Nat.lt_of_lt_of_le (lt_two_pow_self (B + 2 * D + P))
      (Nat.pow_le_pow_right (by omega) (by omega))
  let base : Nat := B + D
  let x : Fin (p ^ α) → Nat := fun r =>
    base + ((b₀ + 2 ^ e * (r.val * m)) % P + P - base % P) % P
  have hx_ge : ∀ r, base ≤ x r := fun r => Nat.le_add_right _ _
  have hx_lt_baseP : ∀ r, x r < base + P := fun r => by
    have hmod_lt : ((b₀ + 2 ^ e * (r.val * m)) % P + P - base % P) % P < P :=
      Nat.mod_lt _ hP_pos
    dsimp [x]
    omega
  have hx_mod : ∀ r, x r % P = (b₀ + 2 ^ e * (r.val * m)) % P := fun r => by
    dsimp [x]
    have hbm : base % P < P := Nat.mod_lt base hP_pos
    have htm : (b₀ + 2 ^ e * (r.val * m)) % P < P := Nat.mod_lt _ hP_pos
    rw [Nat.add_mod, Nat.mod_mod]
    by_cases hle : base % P ≤ (b₀ + 2 ^ e * (r.val * m)) % P
    · have heq : (b₀ + 2 ^ e * (r.val * m)) % P + P - base % P =
          ((b₀ + 2 ^ e * (r.val * m)) % P - base % P) + P := by omega
      have hmod1 : ((b₀ + 2 ^ e * (r.val * m)) % P + P - base % P) % P =
          (b₀ + 2 ^ e * (r.val * m)) % P - base % P := by
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod1]
      have hsum : base % P + ((b₀ + 2 ^ e * (r.val * m)) % P - base % P) =
          (b₀ + 2 ^ e * (r.val * m)) % P := by omega
      rw [hsum, Nat.mod_mod]
    · have hmod1 : ((b₀ + 2 ^ e * (r.val * m)) % P + P - base % P) % P =
          (b₀ + 2 ^ e * (r.val * m)) % P + P - base % P :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod1]
      have hsum : base % P + ((b₀ + 2 ^ e * (r.val * m)) % P + P - base % P) =
          (b₀ + 2 ^ e * (r.val * m)) % P + P := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_mod]
  have hbound_x : ∀ r : Fin (p ^ α),
      x r < 2 ^ k ∧ (0 : Int) ≤ (x r : Int) + d₀ ∧
        (x r : Int) + d₀ < ((2 ^ k : Nat) : Int) := by
    intro r
    have hltP := hx_lt_baseP r
    have hge := hx_ge r
    have hd_lo := (hD b₀).1
    have hd_hi := (hD b₀).2
    refine ⟨by omega, by omega, by omega⟩
  have hdist : ∀ r₁ r₂ : Fin (p ^ α), r₁ ≠ r₂ → ∃ n : Nat,
      ¬ ((F a (2 ^ k * n + x r₁) : Int) = ((2 ^ k * n + x r₁ : Nat) : Int) + d₀ ↔
         (F a (2 ^ k * n + x r₂) : Int) = ((2 ^ k * n + x r₂ : Nat) : Int) + d₀) := by
    intro r₁ r₂ hne
    obtain ⟨j₀, hj₀⟩ := htrans r₁ r₂ hne
    obtain ⟨n, hn⟩ := pow_two_invertible_mod_odd u hu_odd (k - e) j₀
    refine ⟨n, ?_⟩
    have eval_iff : ∀ r : Fin (p ^ α),
        ((F a (2 ^ k * n + x r) : Int) = ((2 ^ k * n + x r : Nat) : Int) + d₀) ↔
          A (j₀ + r.val * m) = true := by
      intro r
      have hgeB : B ≤ 2 ^ k * n + x r := by
        have := hx_ge r
        omega
      rw [hF (2 ^ k * n + x r) hgeB]
      have hpow_k : 2 ^ k = 2 ^ e * 2 ^ (k - e) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' hek]
      have hmod_mul : (2 ^ e * (2 ^ (k - e) * n)) % P = (2 ^ e * j₀) % P := by
        dsimp [P]
        rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hn]
      have hmod_eq : (2 ^ k * n + x r) % P = (b₀ + 2 ^ e * (j₀ + r.val * m)) % P := by
        rw [Nat.add_mod, hpow_k, Nat.mul_assoc, hmod_mul, hx_mod r, ← Nat.add_mod]
        have harg : 2 ^ e * j₀ + (b₀ + 2 ^ e * (r.val * m)) =
            b₀ + 2 ^ e * (j₀ + r.val * m) := by
          rw [Nat.mul_add]
          omega
        rw [harg]
      have hδ : δ (2 ^ k * n + x r) = δ (b₀ + 2 ^ e * (j₀ + r.val * m)) :=
        periodic_int_of_mod_eq δ hper hmod_eq
      dsimp [A]
      rw [hδ, decide_eq_true_eq]
      constructor <;> intro he <;> omega
    have h1 := eval_iff r₁
    have h2 := eval_iff r₂
    intro heff
    have hbool : A (j₀ + r₁.val * m) = true ↔ A (j₀ + r₂.val * m) = true :=
      h1.symm.trans (heff.trans h2)
    cases ha1 : A (j₀ + r₁.val * m) <;> cases ha2 : A (j₀ + r₂.val * m)
    · rw [ha1, ha2] at hj₀; exact hj₀ rfl
    · rw [ha1, ha2] at hbool; exact Bool.false_ne_true (hbool.mpr rfl)
    · rw [ha1, ha2] at hbool; exact Bool.false_ne_true (hbool.mp rfl)
    · rw [ha1, ha2] at hj₀; exact hj₀ rfl
  exact hbound a k (p ^ α) x (fun _ => d₀) hbound_x hdist

/-- Row Odd-Period Prime-Power Lower Bound Theorem:
if `PassP04Lang` is regular, there exists `Q > 0` such that for any row `a` whose values
`F a b` (for `b ≥ B`) equal `b + δ b` with a `2^e * u`-periodic bounded offset `δ`
(`u` odd, `|δ| ≤ D`) that does not collapse to period `2^e * (u / p)` for a prime power
`p^α ∣ u`, we must have `p^α ≤ Q`. -/
theorem row_odd_period_prime_power_lb (h : Regular PassP04Lang) :
    ∃ Q : Nat, 0 < Q ∧
      ∀ (a e u p α m B D : Nat) (δ : Nat → Int),
        u % 2 = 1 → IsPrime p → 1 ≤ α → u = p ^ α * m →
        (∀ b ≥ B, (F a b : Int) = (b : Int) + δ b) →
        (∀ b, δ (b + 2 ^ e * u) = δ b) →
        (∀ b, -(D : Int) ≤ δ b ∧ δ b ≤ (D : Int)) →
        (∃ b₀ : Nat, δ (b₀ + 2 ^ e * (u / p)) ≠ δ b₀) →
        p ^ α ≤ Q := by
  obtain ⟨Q, d, hd⟩ := regular_passP04Lang_iff_lsb.mp h
  have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) d.init.isLt
  exact ⟨Q, hQ, row_odd_period_prime_power_lb_dfa d hd⟩

#print axioms regular_rowLangLSB_of_regular_passP04
#print axioms regular_rowLangLSB_of_regular_passP04_bound
#print axioms lsb_zero_carry_state_factor
#print axioms lsb_indicator_card_bound
#print axioms lsb_row_indicator_card_bound
#print axioms row_odd_period_prime_power_lb

end PassNim
