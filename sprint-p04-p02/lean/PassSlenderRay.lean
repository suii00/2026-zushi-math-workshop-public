/-
PassSlenderRay.lean: Binary Ray Quasi-Periodicity and Rational Limit Obstruction
for 3-heap Pass Nim (`PassP04Lang`), proving that if `PassP04Lang` is regular (with
an `n`-state MSB-first DFA), then along every ray `f k := F (u * 2^k) (v * 2^k)`,
`f` satisfies exact affine recurrences `f (k + d) = 2^d * f k + c` along arithmetic
progressions (and globally for all `k ≥ n` modulo `P = lcm(1..n)`), forcing exponential
convergence of `f k / 2^k` to rational limits.
Zero sorry, zero native_decide, standard axioms only.
-/

import Regularity
import PassNimDef
import PassComplement
import PassSymmetry
import RowPeriodLB

namespace PassNim

open Regularity

/-! ## Section 1: MSB-First Word Concatenation and Zero-Track Suffixes -/

theorem encodeMSB_length (w : Nat) (h : Heaps) :
    (encodeMSB w h).length = w := by
  induction w generalizing h with
  | zero => rfl
  | succ w ih =>
    simp [encodeMSB, List.length_append, ih]

theorem foldl_shift_eq_combine :
    ∀ (w : List Column) (h : Heaps),
      w.foldl shift h = combine h w.length (decodeMSB w)
  | [], h => by
    simp [decodeMSB_nil, combine]
  | d :: w, h => by
    change w.foldl shift (shift h d) = _
    rw [foldl_shift_eq_combine w (shift h d)]
    have h0 : decodeMSB (d :: w) = w.foldl shift (shift ⟨0, 0, 0⟩ d) := rfl
    rw [h0, foldl_shift_eq_combine w (shift ⟨0, 0, 0⟩ d)]
    rcases h with ⟨A, B, C⟩
    rcases d with ⟨da, db, dc⟩
    simp only [combine, shift, List.length_cons, Heaps.mk.injEq]
    have hpow : 2 ^ (w.length + 1) = 2 ^ w.length * 2 := Nat.pow_succ 2 w.length
    rw [hpow]
    have h1 (X b C : Nat) :
        (2 * X + b) * 2 ^ w.length + C =
          X * (2 ^ w.length * 2) + ((2 * 0 + b) * 2 ^ w.length + C) := by
      simp only [Nat.add_mul, Nat.mul_zero, Nat.zero_add, Nat.add_assoc]
      rw [Nat.mul_comm 2 X, Nat.mul_assoc X 2 (2 ^ w.length), Nat.mul_comm 2 (2 ^ w.length)]
    exact ⟨h1 A da.toNat (decodeMSB w).a, h1 B db.toNat (decodeMSB w).b, h1 C dc.toNat (decodeMSB w).c⟩

theorem decodeMSB_append_combine (w₁ w₂ : List Column) :
    decodeMSB (w₁ ++ w₂) = combine (decodeMSB w₁) w₂.length (decodeMSB w₂) := by
  change (w₁ ++ w₂).foldl shift ⟨0, 0, 0⟩ = _
  rw [List.foldl_append]
  exact foldl_shift_eq_combine w₂ (decodeMSB w₁)

theorem encodeMSB_add_pow2 :
    ∀ (k m u v z : Nat),
      encodeMSB (m + k) ⟨u * 2 ^ k, v * 2 ^ k, z⟩ =
        encodeMSB m ⟨u, v, z / 2 ^ k⟩ ++ encodeMSB k ⟨0, 0, z % 2 ^ k⟩
  | 0, m, u, v, z => by
    simp [encodeMSB]
  | k + 1, m, u, v, z => by
    have hadd : m + (k + 1) = (m + k) + 1 := by omega
    rw [hadd]
    dsimp [encodeMSB]
    have hu_div : u * 2 ^ (k + 1) / 2 = u * 2 ^ k := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_div_cancel _ (by omega)
    have hv_div : v * 2 ^ (k + 1) / 2 = v * 2 ^ k := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_div_cancel _ (by omega)
    have hu_mod : u * 2 ^ (k + 1) % 2 = 0 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
    have hv_mod : v * 2 ^ (k + 1) % 2 = 0 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
    have hz_div : (z / 2) / 2 ^ k = z / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
    have hz_mod : (z / 2) % 2 ^ k = (z % 2 ^ (k + 1)) / 2 := by
      have hdm := Nat.div_add_mod (z / 2) (2 ^ k)
      have hz2 : z = 2 * (z / 2) + z % 2 := by omega
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hlt : 2 * ((z / 2) % 2 ^ k) + z % 2 < 2 ^ (k + 1) := by
        have hm : (z / 2) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by omega))
        omega
      have heq : z = 2 ^ (k + 1) * ((z / 2) / 2 ^ k) + (2 * ((z / 2) % 2 ^ k) + z % 2) := by
        calc z = 2 * (z / 2) + z % 2 := hz2
          _ = 2 * (2 ^ k * ((z / 2) / 2 ^ k) + (z / 2) % 2 ^ k) + z % 2 := by rw [hdm]
          _ = (2 * 2 ^ k) * ((z / 2) / 2 ^ k) + (2 * ((z / 2) % 2 ^ k) + z % 2) := by
              rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
          _ = 2 ^ (k + 1) * ((z / 2) / 2 ^ k) + (2 * ((z / 2) % 2 ^ k) + z % 2) := by
              rw [← hpow]
      have hmod_step : (2 ^ (k + 1) * ((z / 2) / 2 ^ k) + (2 * ((z / 2) % 2 ^ k) + z % 2)) % 2 ^ (k + 1) =
          2 * ((z / 2) % 2 ^ k) + z % 2 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hzmod : z % 2 ^ (k + 1) = 2 * ((z / 2) % 2 ^ k) + z % 2 := by
        calc z % 2 ^ (k + 1)
            = (2 ^ (k + 1) * ((z / 2) / 2 ^ k) + (2 * ((z / 2) % 2 ^ k) + z % 2)) % 2 ^ (k + 1) :=
              congrArg (· % 2 ^ (k + 1)) heq
          _ = 2 * ((z / 2) % 2 ^ k) + z % 2 := hmod_step
      omega
    have hz_mod2 : (z % 2 ^ (k + 1)) % 2 = z % 2 := by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdvd : 2 ∣ 2 ^ (k + 1) := ⟨2 ^ k, hpow⟩
      exact Nat.mod_mod_of_dvd z hdvd
    rw [hu_div, hv_div, hu_mod, hv_mod, encodeMSB_add_pow2 k m u v (z / 2), hz_div, hz_mod]
    simp only [List.append_assoc, hz_mod2]
    rfl

private theorem encodeMSB_zero_ab_false :
    ∀ (k z : Nat) (col : Column),
      col ∈ encodeMSB k ⟨0, 0, z⟩ → col.a = false ∧ col.b = false
  | 0, _, _, h => by simp [encodeMSB] at h
  | k + 1, z, col, h => by
    simp only [encodeMSB, Nat.zero_div, Nat.zero_mod, List.mem_append, List.mem_singleton] at h
    rcases h with hmem | rfl
    · exact encodeMSB_zero_ab_false k (z / 2) col hmem
    · simp

private theorem decodeMSB_ab_zero_of_all_false :
    ∀ (w : List Column),
      (∀ col ∈ w, col.a = false ∧ col.b = false) →
      (decodeMSB w).a = 0 ∧ (decodeMSB w).b = 0 := by
  intro w hw
  have haux : ∀ (u : List Column) (h : Heaps),
      h.a = 0 → h.b = 0 →
      (∀ col ∈ u, col.a = false ∧ col.b = false) →
      (u.foldl shift h).a = 0 ∧ (u.foldl shift h).b = 0 := by
    intro u
    induction u with
    | nil =>
      intro h ha hb _
      exact ⟨ha, hb⟩
    | cons col rest ih =>
      intro h ha hb hcol
      have hthis := hcol col (by simp)
      have hrest : ∀ c ∈ rest, c.a = false ∧ c.b = false := fun c hc => hcol c (by simp [hc])
      simp only [List.foldl_cons]
      apply ih (shift h col)
      · simp [shift, ha, hthis.1, Bool.toNat]
      · simp [shift, hb, hthis.2, Bool.toNat]
      · exact hrest
  exact haux w ⟨0, 0, 0⟩ rfl rfl hw

/-! ## Section 2: Cycle Extraction & Replication in a `FinDFA` -/

private def repeatList {α : Type} (xs : List α) : Nat → List α
  | 0 => []
  | t + 1 => xs ++ repeatList xs t

private theorem repeatList_length {α : Type} (xs : List α) :
    ∀ t : Nat, (repeatList xs t).length = t * xs.length
  | 0 => by simp [repeatList]
  | t + 1 => by
    simp [repeatList, List.length_append, repeatList_length xs t, Nat.succ_mul]
    omega

private theorem run_repeatList {α Q : Type} (d : DFA α Q) (q : Q) (xs : List α)
    (hcyc : d.run q xs = q) :
    ∀ t : Nat, d.run q (repeatList xs t) = q
  | 0 => rfl
  | t + 1 => by
    simp only [repeatList, DFA.run_append, hcyc]
    exact run_repeatList d q xs hcyc t

private theorem dfa_cycle_of_ge {α : Type} {n : Nat}
    (d : FinDFA α n) (q0 : Fin n) (w : List α) (hw : n ≤ w.length) :
    ∃ (αs βs γs : List α),
      w = αs ++ βs ++ γs ∧
      1 ≤ βs.length ∧
      βs.length ≤ n ∧
      d.run (d.run q0 αs) βs = d.run q0 αs := by
  let st : Fin (n + 1) → Fin n := fun i => d.run q0 (w.take i.val)
  obtain ⟨i, j, hij, heq⟩ := fin_pigeonhole st
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hordered : ∃ a b : Nat, a < b ∧ b ≤ n ∧ d.run q0 (w.take a) = d.run q0 (w.take b) := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i.val, j.val, hlt, Nat.le_of_lt_succ j.isLt, heq⟩
    · exact ⟨j.val, i.val, hgt, Nat.le_of_lt_succ i.isLt, heq.symm⟩
  obtain ⟨a, b, hab, hbn, hst⟩ := hordered
  let αs := w.take a
  let rest := w.drop a
  let βs := rest.take (b - a)
  let γs := rest.drop (b - a)
  have hα_len : αs.length = a := List.length_take_of_le (by omega)
  have hrest_len : rest.length = w.length - a := List.length_drop
  have hβ_len : βs.length = b - a := List.length_take_of_le (by omega)
  have hw_split : w = αs ++ βs ++ γs := by
    have h1 : w = αs ++ rest := (List.take_append_drop a w).symm
    have h2 : rest = βs ++ γs := (List.take_append_drop (b - a) rest).symm
    rw [h1, h2, List.append_assoc]
  have htake_b : w.take b = αs ++ βs := by
    have h1 : w.take b = (αs ++ rest).take b := by rw [← List.take_append_drop a w]
    rw [h1, List.take_append, hα_len, List.take_of_length_le (by omega)]
  refine ⟨αs, βs, γs, hw_split, by omega, by omega, ?_⟩
  have hev : d.run q0 (αs ++ βs) = d.run q0 αs := by
    rw [← htake_b]
    exact hst.symm
  rw [← DFA.run_append]
  exact hev

/-! ## Section 3: LCM over `1..n` and Linear Recurrence Arithmetic -/

def lcmUpTo : Nat → Nat
  | 0 => 1
  | m + 1 => Nat.lcm (lcmUpTo m) (m + 1)

theorem lcmUpTo_pos : ∀ m : Nat, 0 < lcmUpTo m
  | 0 => by simp [lcmUpTo]
  | m + 1 => by
    dsimp [lcmUpTo]
    exact Nat.lcm_pos (lcmUpTo_pos m) (Nat.zero_lt_succ m)

theorem dvd_lcmUpTo : ∀ {m d : Nat}, 1 ≤ d → d ≤ m → d ∣ lcmUpTo m
  | 0, _, hd1, hd0 => by omega
  | m + 1, d, hd1, hdm => by
    dsimp [lcmUpTo]
    by_cases he : d = m + 1
    · subst he
      exact Nat.dvd_lcm_right (lcmUpTo m) (m + 1)
    · exact Nat.dvd_trans (dvd_lcmUpTo hd1 (by omega)) (Nat.dvd_lcm_left (lcmUpTo m) (m + 1))

private theorem iterate_affine_int (d : Nat) (c : Int) (g : Nat → Int)
    (hstep : ∀ s : Nat, g (s + 1) = (2 ^ d : Int) * g s + c) :
    ∀ (m : Nat), ∃ C : Int, ∀ s : Nat,
      g (s + m) = (2 ^ (m * d) : Int) * g s + C
  | 0 => ⟨0, fun s => by simp⟩
  | m + 1 => by
    obtain ⟨Cm, hCm⟩ := iterate_affine_int d c g hstep m
    refine ⟨(2 ^ d : Int) * Cm + c, fun s => ?_⟩
    have h1 : g (s + (m + 1)) = g ((s + m) + 1) := by rw [Nat.add_assoc]
    rw [h1, hstep (s + m), hCm s]
    have hpow : (2 : Int) ^ ((m + 1) * d) = (2 : Int) ^ d * (2 : Int) ^ (m * d) := by
      rw [Nat.succ_mul, Nat.add_comm, Int.pow_add]
    rw [hpow, Int.mul_add, Int.mul_assoc, Int.add_assoc]

private theorem affine_recurrence_closed_form (P : Nat) (C : Int) (h : Nat → Int)
    (hstep : ∀ t : Nat, h (t + 1) = (2 ^ P : Int) * h t + C) :
    ∀ t : Nat,
      h t * ((2 ^ P : Int) - 1) + C =
        (2 ^ (t * P) : Int) * (h 0 * ((2 ^ P : Int) - 1) + C)
  | 0 => by simp
  | t + 1 => by
    have ih := affine_recurrence_closed_form P C h hstep t
    rw [hstep t]
    have hpow : (2 : Int) ^ ((t + 1) * P) = (2 : Int) ^ P * (2 : Int) ^ (t * P) := by
      rw [Nat.succ_mul, Nat.add_comm, Int.pow_add]
    rw [hpow]
    calc ((2 : Int) ^ P * h t + C) * ((2 : Int) ^ P - 1) + C
        = (2 : Int) ^ P * h t * ((2 : Int) ^ P - 1) + C * ((2 : Int) ^ P - 1) + C := by
          rw [Int.add_mul]
      _ = (2 : Int) ^ P * (h t * ((2 : Int) ^ P - 1)) + (C * (2 : Int) ^ P - C + C) := by
          rw [Int.mul_assoc ((2 : Int) ^ P) (h t) ((2 : Int) ^ P - 1),
            Int.mul_sub C ((2 : Int) ^ P) 1, Int.mul_one, Int.add_assoc]
      _ = (2 : Int) ^ P * (h t * ((2 : Int) ^ P - 1)) + (2 : Int) ^ P * C := by
          rw [Int.sub_add_cancel, Int.mul_comm C ((2 : Int) ^ P)]
      _ = (2 : Int) ^ P * (h t * ((2 : Int) ^ P - 1) + C) := by
          rw [← Int.mul_add]
      _ = (2 ^ P : Int) * ((2 ^ (t * P) : Int) * (h 0 * ((2 ^ P : Int) - 1) + C)) := by
          rw [ih]
      _ = ((2 ^ P : Int) * (2 ^ (t * P) : Int)) * (h 0 * ((2 ^ P : Int) - 1) + C) := by
          rw [Int.mul_assoc]

/-! ## Section 4: Binary Ray Quasi-Periodicity & Rational Limit Theorem -/

/-- Cycle-pumping lemma along a fixed ray `f k := F (u * 2^k) (v * 2^k)`:
for any `n`-state MSB-first DFA recognizing `PassP04Lang` and any `k₀ ≥ n`,
there exist a cycle length `1 ≤ d ≤ n` and constant `c : Int` such that
`(f (k₀ + (t + 1) * d) : Int) = 2^d * (f (k₀ + t * d) : Int) + c` for all `t`. -/
theorem ray_pumping_progression
    {n : Nat} (hd_dfa : FinDFA (Fin 8) n)
    (hd : ∀ w : List (Fin 8), PassP04Lang w ↔ hd_dfa.accepts w)
    (u v k₀ : Nat) (hk₀ : n ≤ k₀) :
    ∃ d : Nat, 1 ≤ d ∧ d ≤ n ∧ ∃ c : Int,
      ∀ t : Nat,
        (F (u * 2 ^ (k₀ + (t + 1) * d)) (v * 2 ^ (k₀ + (t + 1) * d)) : Int) =
          (2 ^ d : Int) * (F (u * 2 ^ (k₀ + t * d)) (v * 2 ^ (k₀ + t * d)) : Int) + c := by
  let f : Nat → Nat := fun k => F (u * 2 ^ k) (v * 2 ^ k)
  let m : Nat := bitlen (u + v + 1)
  have hm_bound : u + v + 1 < 2 ^ m := lt_two_pow_bitlen (u + v + 1)
  have hfits : ∀ k : Nat, fits (m + k) ⟨u * 2 ^ k, v * 2 ^ k, f k⟩ := by
    intro k
    have hpk : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have hf : f k ≤ u * 2 ^ k + v * 2 ^ k + 1 := F_le_add_succ _ _
    have hsum : u * 2 ^ k + v * 2 ^ k + 1 ≤ (u + v + 1) * 2 ^ k := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    have hlt_prod : (u + v + 1) * 2 ^ k < 2 ^ (m + k) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hm_bound hpk
    have hu_lt : u * 2 ^ k < 2 ^ (m + k) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hlt_prod
    have hv_lt : v * 2 ^ k < 2 ^ (m + k) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hlt_prod
    have hf_lt : f k < 2 ^ (m + k) := Nat.lt_of_le_of_lt (Nat.le_trans hf hsum) hlt_prod
    exact ⟨hu_lt, hv_lt, hf_lt⟩
  let q₀ := f k₀ / 2 ^ k₀
  let w_pref := encodeMSB m ⟨u, v, q₀⟩
  let w_suf := encodeMSB k₀ ⟨0, 0, f k₀ % 2 ^ k₀⟩
  have hw_eq : encodeMSB (m + k₀) ⟨u * 2 ^ k₀, v * 2 ^ k₀, f k₀⟩ = w_pref ++ w_suf :=
    encodeMSB_add_pow2 k₀ m u v (f k₀)
  have hw_dec : decodeMSB (w_pref ++ w_suf) = ⟨u * 2 ^ k₀, v * 2 ^ k₀, f k₀⟩ := by
    rw [← hw_eq]
    exact decodeMSB_encodeMSB (m + k₀) ⟨u * 2 ^ k₀, v * 2 ^ k₀, f k₀⟩ (hfits k₀)
  have hsuf_len : w_suf.length = k₀ := encodeMSB_length k₀ ⟨0, 0, f k₀ % 2 ^ k₀⟩
  let q_pref := hd_dfa.eval (w_pref.map Column.toFin8)
  obtain ⟨α_f, β_f, γ_f, hw_split_f, hβ1, hβn, hcyc_f⟩ :=
    dfa_cycle_of_ge hd_dfa q_pref (w_suf.map Column.toFin8) (by rw [List.length_map, hsuf_len]; exact hk₀)
  let i := α_f.length
  let d := β_f.length
  let α := w_suf.take i
  let β := (w_suf.drop i).take d
  let γ := (w_suf.drop i).drop d
  have hi_le : i ≤ w_suf.length := by
    have hlen : α_f.length + β_f.length + γ_f.length = w_suf.length := by
      have := congrArg List.length hw_split_f
      simp [List.length_append, List.length_map] at this
      omega
    omega
  have hid_le : i + d ≤ w_suf.length := by
    have hlen : α_f.length + β_f.length + γ_f.length = w_suf.length := by
      have := congrArg List.length hw_split_f
      simp [List.length_append, List.length_map] at this
      omega
    omega
  have hα_len : α.length = i := List.length_take_of_le hi_le
  have hβ_len : β.length = d := List.length_take_of_le (by rw [List.length_drop]; omega)
  have hγ_len : γ.length = k₀ - (i + d) := by
    rw [List.length_drop, List.length_drop, hsuf_len]
    omega
  have hsuf_split : w_suf = α ++ β ++ γ := by
    have h1 : w_suf = α ++ w_suf.drop i := (List.take_append_drop i w_suf).symm
    have h2 : w_suf.drop i = β ++ γ := (List.take_append_drop d (w_suf.drop i)).symm
    rw [h1, h2, List.append_assoc]
  have hα_map : α.map Column.toFin8 = α_f := by
    have htake := congrArg (List.take i) hw_split_f
    rw [← List.map_take, List.append_assoc, List.take_left' rfl] at htake
    exact htake
  have hβ_map : β.map Column.toFin8 = β_f := by
    have hdrop := congrArg (List.drop i) hw_split_f
    rw [← List.map_drop, List.append_assoc, List.drop_left' rfl] at hdrop
    have htake := congrArg (List.take d) hdrop
    rw [← List.map_take, List.take_left' rfl] at htake
    exact htake
  have hγ_map : γ.map Column.toFin8 = γ_f := by
    have hdrop := congrArg (List.drop i) hw_split_f
    rw [← List.map_drop, List.append_assoc, List.drop_left' rfl] at hdrop
    have hdrop2 := congrArg (List.drop d) hdrop
    rw [← List.map_drop, List.drop_left' rfl] at hdrop2
    exact hdrop2
  have hacc0 : hd_dfa.accepts ((w_pref ++ w_suf).map Column.toFin8) := by
    rw [← hd]
    have hmap : ((w_pref ++ w_suf).map Column.toFin8).map Column.ofFin8 = w_pref ++ w_suf := by
      rw [List.map_map]
      have hc : Column.ofFin8 ∘ Column.toFin8 = id := funext Column.ofFin8_toFin8
      rw [hc, List.map_id]
    simp only [PassP04Lang, PassP04Word, hmap, hw_dec, losing_true_iff_eq_F]
    rfl
  have hacc_pump : ∀ t : Nat,
      hd_dfa.accepts ((w_pref ++ α ++ repeatList β (t + 1) ++ γ).map Column.toFin8) := by
    intro t
    simp only [DFA.accepts, List.map_append, DFA.eval_append]
    change hd_dfa.accept
      (hd_dfa.run (hd_dfa.run (hd_dfa.run q_pref (α.map Column.toFin8))
        ((repeatList β (t + 1)).map Column.toFin8)) (γ.map Column.toFin8)) = true
    have hmap_rep : ∀ s : Nat, (repeatList β s).map Column.toFin8 = repeatList β_f s := by
      intro s
      induction s with
      | zero => simp [repeatList]
      | succ s ih => simp [repeatList, List.map_append, hβ_map, ih]
    rw [hα_map, hγ_map, hmap_rep (t + 1)]
    have hrun_rep : hd_dfa.run (hd_dfa.run q_pref α_f) (repeatList β_f (t + 1)) =
        hd_dfa.run q_pref α_f := run_repeatList hd_dfa _ β_f hcyc_f (t + 1)
    rw [hrun_rep]
    have hacc0' := hacc0
    simp only [DFA.accepts, hsuf_split, List.map_append, DFA.eval_append, DFA.run_append,
      hα_map, hβ_map, hγ_map] at hacc0'
    change hd_dfa.accept (hd_dfa.run (hd_dfa.run (hd_dfa.run q_pref α_f) β_f) γ_f) = true at hacc0'
    rwa [hcyc_f] at hacc0'
  have hsuf_false : ∀ col ∈ w_suf, col.a = false ∧ col.b = false :=
    encodeMSB_zero_ab_false k₀ (f k₀ % 2 ^ k₀)
  have hα_false : ∀ col ∈ α, col.a = false ∧ col.b = false := fun col hc =>
    hsuf_false col (by rw [hsuf_split]; simp [hc])
  have hβ_false : ∀ col ∈ β, col.a = false ∧ col.b = false := fun col hc =>
    hsuf_false col (by rw [hsuf_split]; simp [hc])
  have hγ_false : ∀ col ∈ γ, col.a = false ∧ col.b = false := fun col hc =>
    hsuf_false col (by rw [hsuf_split]; simp [hc])
  have hrep_false : ∀ t col, col ∈ repeatList β t → col.a = false ∧ col.b = false := by
    intro t col hcol
    induction t with
    | zero => simp [repeatList] at hcol
    | succ t ih =>
      simp [repeatList] at hcol
      rcases hcol with h1 | h2
      · exact hβ_false col h1
      · exact ih h2
  have hdec_pref_ab : (decodeMSB w_pref).a = u ∧ (decodeMSB w_pref).b = v := by
    have hm_fits : fits m ⟨u, v, q₀⟩ := by
      have hq0_lt : q₀ < 2 ^ m := by
        have hf := (hfits k₀).2.2
        rw [Nat.pow_add, Nat.mul_comm (2 ^ m) (2 ^ k₀)] at hf
        exact Nat.div_lt_of_lt_mul hf
      have hu_m : u ≤ u + v + 1 := by omega
      have hv_m : v ≤ u + v + 1 := by omega
      exact ⟨Nat.lt_of_le_of_lt hu_m hm_bound,
             Nat.lt_of_le_of_lt hv_m hm_bound,
             hq0_lt⟩
    have hdec := decodeMSB_encodeMSB m ⟨u, v, q₀⟩ hm_fits
    exact ⟨by simp [w_pref, hdec], by simp [w_pref, hdec]⟩
  let A : Nat → Nat := fun t => (decodeMSB (w_pref ++ α ++ repeatList β t)).c
  have hA_step : ∀ t : Nat, A (t + 1) = 2 ^ d * A t + (decodeMSB β).c := by
    intro t
    dsimp [A]
    have hrep : repeatList β (t + 1) = repeatList β t ++ β := by
      induction t with
      | zero => simp [repeatList]
      | succ t ih =>
        change β ++ repeatList β (t + 1) = (β ++ repeatList β t) ++ β
        rw [ih, List.append_assoc]
    have heq : w_pref ++ α ++ repeatList β (t + 1) =
        (w_pref ++ α ++ repeatList β t) ++ β := by
      simp only [hrep, List.append_assoc]
    rw [heq, decodeMSB_append_combine]
    simp only [combine, hβ_len]
    rw [Nat.mul_comm (2 ^ d)]
  let L := γ.length
  let g := (decodeMSB γ).c
  let b := (decodeMSB β).c
  let z : Nat → Nat := fun t => 2 ^ L * A (t + 1) + g
  have hz_eq : ∀ t : Nat,
      decodeMSB (w_pref ++ α ++ repeatList β (t + 1) ++ γ) =
        ⟨u * 2 ^ (k₀ + t * d), v * 2 ^ (k₀ + t * d), z t⟩ := by
    intro t
    rw [decodeMSB_append_combine]
    have hlen_suf : (α ++ repeatList β (t + 1)).length = i + (t + 1) * d := by
      simp [List.length_append, hα_len, repeatList_length, hβ_len]
    have hdec_pre_ab :
        (decodeMSB (w_pref ++ α ++ repeatList β (t + 1))).a = u * 2 ^ (i + (t + 1) * d) ∧
        (decodeMSB (w_pref ++ α ++ repeatList β (t + 1))).b = v * 2 ^ (i + (t + 1) * d) := by
      rw [List.append_assoc, decodeMSB_append_combine]
      have hzeros := decodeMSB_ab_zero_of_all_false (α ++ repeatList β (t + 1)) (fun col hc => by
        simp only [List.mem_append] at hc
        rcases hc with h1 | h2
        · exact hα_false col h1
        · exact hrep_false (t + 1) col h2)
      simp only [combine, hlen_suf, hdec_pref_ab.1, hdec_pref_ab.2, hzeros.1, hzeros.2,
        Nat.add_zero, and_self]
    have hγ_zeros := decodeMSB_ab_zero_of_all_false γ hγ_false
    have hk_eq : i + (t + 1) * d + L = k₀ + t * d := by
      dsimp [L]
      rw [hγ_len, Nat.succ_mul]
      omega
    simp only [combine, hdec_pre_ab.1, hdec_pre_ab.2, hγ_zeros.1, hγ_zeros.2, Nat.add_zero,
      Heaps.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.mul_assoc, ← Nat.pow_add, hk_eq]
    · rw [Nat.mul_assoc, ← Nat.pow_add, hk_eq]
    · dsimp [z, A, L, g]; rw [Nat.mul_comm (2 ^ γ.length)]
  have hf_eq : ∀ t : Nat, f (k₀ + t * d) = z t := by
    intro t
    have hacc := hacc_pump t
    have hlang : PassP04Lang ((w_pref ++ α ++ repeatList β (t + 1) ++ γ).map Column.toFin8) :=
      (hd _).mpr hacc
    have hmap : ((w_pref ++ α ++ repeatList β (t + 1) ++ γ).map Column.toFin8).map Column.ofFin8 =
        w_pref ++ α ++ repeatList β (t + 1) ++ γ := by
      rw [List.map_map]
      have hc : Column.ofFin8 ∘ Column.toFin8 = id := funext Column.ofFin8_toFin8
      rw [hc, List.map_id]
    simp only [PassP04Lang, PassP04Word, hmap, hz_eq t, losing_true_iff_eq_F] at hlang
    exact hlang.symm
  let c : Int := (2 ^ L : Int) * (b : Int) - ((2 ^ d : Int) - 1) * (g : Int)
  refine ⟨d, hβ1, hβn, c, fun t => ?_⟩
  have h1 : k₀ + (t + 1) * d = k₀ + t * d + d := by rw [Nat.succ_mul]; omega
  rw [show F (u * 2 ^ (k₀ + (t + 1) * d)) (v * 2 ^ (k₀ + (t + 1) * d)) = f (k₀ + (t + 1) * d) from rfl,
      show F (u * 2 ^ (k₀ + t * d)) (v * 2 ^ (k₀ + t * d)) = f (k₀ + t * d) from rfl,
      hf_eq (t + 1), hf_eq t]
  dsimp [z]
  rw [hA_step (t + 1)]
  have hpow : ((2 ^ L * (2 ^ d * A (t + 1) + b) + g : Nat) : Int) =
      (2 ^ d : Int) * ((2 ^ L * A (t + 1) + g : Nat) : Int) + c := by
    dsimp [c]
    let pL : Int := (2 : Int) ^ L
    let pD : Int := (2 : Int) ^ d
    change pL * (pD * (A (t + 1) : Int) + (b : Int)) + (g : Int) =
      pD * (pL * (A (t + 1) : Int) + (g : Int)) + (pL * (b : Int) - (pD - 1) * (g : Int))
    rw [Int.mul_add pL, Int.mul_add pD, Int.sub_mul, Int.one_mul,
      ← Int.mul_assoc pL pD, Int.mul_comm pL pD, Int.mul_assoc pD]
    omega
  exact hpow

/-- Global Binary Ray Quasi-Periodicity & Rational Limit Theorem (`p04-proof-architect-2` Thm 2):
if `PassP04Lang` is regular (recognized by an `n`-state DFA), then there exists a uniform
period `P ≥ 1` (specifically `P = lcm(1..n)`) such that for EVERY `(u, v : Nat)` and EVERY
residue class `r < P`, along `k_t = n + r + t * P`:
1. `f (k_{t+1}) = 2^P * f (k_t) + C` for a constant `C : Int`;
2. `f (k_t) * (2^P - 1) + C = 2^(t * P) * (f (n + r) * (2^P - 1) + C)`,
   i.e. `f (k_t) / 2^{k_t}` converges exponentially to a rational limit. -/
theorem binary_ray_quasi_periodic_of_regular
    (h : Regular PassP04Lang) :
    ∃ n P : Nat, 1 ≤ P ∧
      ∀ (u v : Nat) (r : Fin P),
        ∃ C : Int,
          (∀ t : Nat,
            (F (u * 2 ^ (n + r.val + (t + 1) * P)) (v * 2 ^ (n + r.val + (t + 1) * P)) : Int) =
              (2 ^ P : Int) *
                (F (u * 2 ^ (n + r.val + t * P)) (v * 2 ^ (n + r.val + t * P)) : Int) + C) ∧
          (∀ t : Nat,
            (F (u * 2 ^ (n + r.val + t * P)) (v * 2 ^ (n + r.val + t * P)) : Int) *
                ((2 ^ P : Int) - 1) + C =
              (2 ^ (t * P) : Int) *
                ((F (u * 2 ^ (n + r.val)) (v * 2 ^ (n + r.val)) : Int) *
                  ((2 ^ P : Int) - 1) + C)) := by
  obtain ⟨n, d_dfa, hd⟩ := h
  let P := lcmUpTo n
  have hP : 1 ≤ P := lcmUpTo_pos n
  refine ⟨n, P, hP, fun u v r => ?_⟩
  obtain ⟨d, hd1, hdn, c, hstep⟩ :=
    ray_pumping_progression d_dfa hd u v (n + r.val) (Nat.le_add_right n r.val)
  have hdvd : d ∣ P := dvd_lcmUpTo hd1 hdn
  obtain ⟨m_P, hm_P⟩ := hdvd
  let g : Nat → Int := fun s =>
    (F (u * 2 ^ (n + r.val + s * d)) (v * 2 ^ (n + r.val + s * d)) : Int)
  have hg_step : ∀ s : Nat, g (s + 1) = (2 ^ d : Int) * g s + c := hstep
  obtain ⟨C, hC⟩ := iterate_affine_int d c g hg_step m_P
  have hm_eq : m_P * d = P := by rw [hm_P, Nat.mul_comm]
  have hstep_P : ∀ t : Nat,
      (F (u * 2 ^ (n + r.val + (t + 1) * P)) (v * 2 ^ (n + r.val + (t + 1) * P)) : Int) =
        (2 ^ P : Int) *
          (F (u * 2 ^ (n + r.val + t * P)) (v * 2 ^ (n + r.val + t * P)) : Int) + C := by
    intro t
    have h1 : t * P = (t * m_P) * d := by rw [← hm_eq, Nat.mul_assoc]
    have h2 : (t + 1) * P = (t * m_P + m_P) * d := by
      rw [Nat.add_mul, Nat.one_mul, ← hm_eq, Nat.add_mul, Nat.mul_assoc]
    have hC_inst := hC (t * m_P)
    dsimp [g] at hC_inst
    rw [hm_eq] at hC_inst
    rw [h2, h1]
    exact hC_inst
  refine ⟨C, hstep_P, ?_⟩
  let hfun : Nat → Int := fun t =>
    (F (u * 2 ^ (n + r.val + t * P)) (v * 2 ^ (n + r.val + t * P)) : Int)
  have hclosed := affine_recurrence_closed_form P C hfun hstep_P
  intro t
  simpa [hfun] using hclosed t

#print axioms ray_pumping_progression
#print axioms binary_ray_quasi_periodic_of_regular

end PassNim
