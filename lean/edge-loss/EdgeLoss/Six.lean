module

public import Mathlib

@[expose] public section

/-!
# A local certificate for the six-vertices-per-loss construction

The interface represents five actual vertices. The hub and its short arms are
recorded by an integer score and one bit of history. The exterior is recorded
by the number of complete units of missing weight. A step uses only the
local restrictions from the move table. No global potential estimate is
assumed in the definition of a play.
-/

namespace EdgeLoss.Six

open Relation

abbrev Mask := Fin 32

def bit (s : Mask) (j : ℕ) : ℕ := s.val / 2^j % 2

def count (s : Mask) : ℕ := bit s 0 + bit s 1 + bit s 2 + bit s 3 + bit s 4

def independent (s : Mask) : Bool := s.val &&& (s.val / 2) == 0

def armCost : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | 5 => 3
  | 6 => 1
  | _ => 2

def offset (s : Mask) : ℤ :=
  5 - 2*(bit s 0 : ℤ) - bit s 1 - armCost (s.val / 4)

def exception (s : Mask) (h : ℕ) : Bool :=
  (h == 0 && (s == 19 || s == 21 || s == 22 || s == 23 || s == 29)) ||
    (h == 1 && (s == 21 || s == 23))

def limit (s : Mask) (h : ℕ) : ℤ :=
  ((h : ℤ) + offset s) / 2 - (exception s h).toNat

/-- In order, the fields are applicability, mask of the bits to flip, whether
the hub part is used, upper bound on score gain, lower bound on stock gain,
and minimum stock immediately after the move. -/
structure Rule where
  ok : Bool
  flip : ℕ
  touch : Bool
  gain : ℤ
  cost : ℤ
  floor : ℕ

/-- A move wholly in the hub part or the exterior uses rule zero, which
also allows doing nothing. The three internal jump types cover both
directions. The remaining rules follow the rows in the proof. -/
def rule (s : Mask) (fresh : Bool) (j : Fin 14) : Rule :=
  let x := bit s 0 == 1
  let d := bit s 1 == 1
  let a := bit s 2 == 1
  let jump (v : ℕ) := v % 8 == 3 || v % 8 == 6
  match j.val with
  | 0 => ⟨true, 0, false, 0, 0, 0⟩
  | 1 => ⟨jump s.val, 7, false, 0, 0, 0⟩
  | 2 => ⟨jump (s.val/2), 14, false, 0, 0, 0⟩
  | 3 => ⟨jump (s.val/4), 28, false, 0, 0, 0⟩
  | 4 => ⟨x && !fresh, 1, true, 1, 0, 0⟩
  | 5 => ⟨!x, 1, true, -2, 0, 0⟩
  | 6 => ⟨d && x && !fresh, 3, true, 1, 0, 0⟩
  | 7 => ⟨!d && x, 3, true, -1, 0, 0⟩
  | 8 => ⟨d && x, 3, false, 0, -1, 0⟩
  | 9 => ⟨d && a, 6, false, 0, -1, 0⟩
  | 10 => ⟨d && !x, 3, false, 0, 1, 0⟩
  | 11 => ⟨d && !a, 6, false, 0, 1, 0⟩
  | 12 => ⟨!d, 2, false, 0, 1, 0⟩
  | _ => ⟨d, 2, false, 0, 0, 1⟩

def Rule.next (r : Rule) (s : Mask) : Mask := Fin.ofNat 32 (s.val ^^^ r.flip)

def Rule.required (r : Rule) (h : ℕ) : ℕ := max r.floor ((h : ℤ) + r.cost).toNat

def valid (s : Mask) (fresh : Bool) (h : ℕ) : Bool :=
  !fresh || h != 0 || (s != 21 && s != 22)

def cap (s : Mask) (fresh : Bool) (h : ℕ) : ℤ :=
  if fresh then 1 else limit s h

private def test (s : Mask) (fresh : Bool) (h : ℕ) (r : Rule) : Bool :=
  let t := r.next s
  let g := fresh && !r.touch
  let k := r.required h
  !(valid s fresh h && r.ok && decide (0 ≤ (h : ℤ) + r.cost)) ||
    (valid t g k && decide (cap s fresh h + r.gain ≤ cap t g k))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem small :
    ∀ (s : Mask) (fresh : Bool) (h : Fin 5) (j : Fin 14),
      test s fresh h.val (rule s fresh j) = true := by
  decide +kernel

private theorem rules : ∀ (s : Mask) (f : Bool) (j : Fin 14),
    -1 ≤ (rule s f j).cost ∧ (rule s f j).floor ≤ 1 := by decide +kernel

private theorem high_valid (s : Mask) (f : Bool) {h : ℕ} (hh : 0 < h) :
    valid s f h = true := by
  simp [valid, Nat.ne_of_gt hh]

private theorem high_limit (s : Mask) {h : ℕ} (hh : 2 ≤ h) :
    limit s h = ((h : ℤ) + offset s)/2 := by
  have a : h ≠ 0 := by omega
  have b : h ≠ 1 := by omega
  simp [limit, exception, a, b]

private theorem cap_add (s : Mask) (f : Bool) {h : ℕ} (hh : 2 ≤ h) :
    cap s f (h+2) = cap s f h + if f then 0 else 1 := by
  cases f
  · simp [cap, high_limit s hh, high_limit s (show 2 ≤ h+2 by omega)]
    omega
  simp [cap]

private theorem cap_mono (s : Mask) (f : Bool) {h k : ℕ} (hk : h ≤ k) :
    cap s f h ≤ cap s f k := by
  cases f
  · simp only [cap, Bool.false_eq_true, ↓reduceIte, limit]
    have he : (exception s k).toNat ≤ (exception s h).toNat := by
      by_cases e : h = k
      · simp [e]
      by_cases a : k ≥ 2
      · simp [exception, beq_eq_false_iff_ne.mpr (show k ≠ 0 by omega),
          beq_eq_false_iff_ne.mpr (show k ≠ 1 by omega)]
      have hh : h = 0 := by omega
      have h1 : k = 1 := by omega
      rw [hh,h1]
      exact (by decide +kernel : ∀ u : Mask,
        (exception u 1).toNat ≤ (exception u 0).toNat) s
    omega
  simp [cap]

private theorem local_bound (s : Mask) (f : Bool) (j : Fin 14) (h : ℕ)
    (hv : valid s f h = true) (ho : (rule s f j).ok = true)
    (hc : 0 ≤ (h : ℤ) + (rule s f j).cost) :
    let r := rule s f j
    let g := f && !r.touch
    valid (r.next s) g (r.required h) = true ∧
      cap s f h + r.gain ≤ cap (r.next s) g (r.required h) := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases low : h < 5
    · have hs := small s f ⟨h,low⟩ j
      simpa [test,hv,ho,hc] using hs
    let r := rule s f j
    let g := f && !r.touch
    obtain ⟨h₁,h₂⟩ : -1 ≤ r.cost ∧ r.floor ≤ 1 := rules s f j
    have a : 2 ≤ r.required (h-2) := by unfold Rule.required; omega
    have b : r.required h = r.required (h-2) + 2 := by unfold Rule.required; omega
    have hi : cap s f (h-2) + r.gain ≤ cap (r.next s) g (r.required (h-2)) :=
      (ih (h-2) (by omega) (high_valid s f (by omega))
        (show 0 ≤ ((h-2 : ℕ) : ℤ) + r.cost by omega)).2
    change valid (r.next s) g (r.required h) = true ∧
      cap s f h + r.gain ≤ cap (r.next s) g (r.required h)
    have ce : cap s f h = cap s f (h-2) + if f then 0 else 1 := by
      simpa [Nat.sub_add_cancel (show 2 ≤ h by omega)] using
        cap_add s f (show 2 ≤ h-2 by omega)
    refine ⟨high_valid _ _ (by omega),?_⟩
    rw [ce,b,cap_add _ _ a]
    have hg : (if f then (0:ℤ) else 1) ≤ (if g then 0 else 1) := by
      unfold g
      cases f <;> simp
      split <;> omega
    omega

structure State where
  mask : Mask
  fresh : Bool
  score : ℤ
  stock : ℕ

/-- A score contribution from each short arm is normalized by subtracting
three. Initial holes at the second and third arm vertex are considered
after their unique compulsory jump. -/
def Start (s : State) : Prop :=
  (s.fresh = true ∧ s.score = 1 ∧ 4 ≤ count s.mask) ∨
  (s.fresh = false ∧ s.score ≤ 0 ∧ s.mask = 31)

def Step (s t : State) : Prop :=
  ∃ j : Fin 14,
    let r := rule s.mask s.fresh j
    r.ok = true ∧ 0 ≤ (s.stock : ℤ) + r.cost ∧
      t.mask = r.next s.mask ∧ t.fresh = (s.fresh && !r.touch) ∧
      t.score ≤ s.score + r.gain ∧ r.required s.stock ≤ t.stock

def Safe (s : State) : Prop :=
  valid s.mask s.fresh s.stock = true ∧ s.score ≤ cap s.mask s.fresh s.stock

variable {s t : State}

private theorem start_safe (hs : Start s) : Safe s := by
  rcases hs with ⟨hf,hr,hn⟩|⟨hf,hr,hm⟩
  · have ha := (by decide +kernel : ∀ a : Mask, 4 ≤ count a → a ≠ 21 ∧ a ≠ 22) s.mask hn
    simp [Safe,valid,cap,hf,hr,ha.1,ha.2]
  refine ⟨by simp [valid,hf],?_⟩
  rw [hf,hm]
  exact hr.trans (le_trans (show 0 ≤ cap 31 false 0 by decide +kernel)
    (cap_mono _ _ (Nat.zero_le _)))

private theorem step_safe (hs : Safe s) (st : Step s t) : Safe t := by
  obtain ⟨j,ho,hc,hm,hf,hr,hk⟩ := st
  obtain ⟨hv,ha⟩ := local_bound s.mask s.fresh j s.stock hs.1 ho hc
  unfold Safe
  rw [hm,hf]
  constructor
  · rcases hk.eq_or_lt with h|h
    · exact h ▸ hv
    exact high_valid _ _ (by omega)
  exact hr.trans ((add_le_add_left hs.2 _).trans (ha.trans (cap_mono _ _ hk)))

theorem invariant (hs : Start s) (play : ReflTransGen Step s t) : Safe t := by
  induction play with
  | refl => exact start_safe hs
  | tail _ st ih => exact step_safe ih st

private theorem terminal_offset : ∀ a : Mask, independent a = true →
    offset a + 4 * (count a : ℤ) ≤ 12 := by decide +kernel

private theorem cheap_terminal : ∀ a : Mask, independent a = true →
    bit a 1 = 0 → limit a 1 + 2 * (count a : ℤ) ≤ 5 := by decide +kernel

/-- At an independent position with the hub empty, the score is twice the
number of surviving short-arm pegs minus three per arm. -/
structure Finish (k g : ℤ) (s : State) : Prop where
  opened : s.fresh = false
  indep : independent s.mask = true
  score : s.score = 2 * (g - count s.mask) - 3 * (2*k - 2)

/-- The terminal stock is at least four per extra head peg above 3k.
Even at exactly 3k it is at least two if d is empty. -/
theorem stock_bound {k g : ℤ} (hs : Start s) (play : ReflTransGen Step s t)
    (ht : Finish k g t) (hg : 3*k ≤ g) :
    4 * (g - 3*k) ≤ (t.stock : ℤ) ∧ (bit t.mask 1 = 0 → 2 ≤ t.stock) := by
  have h := (invariant hs play).2
  rw [ht.opened] at h
  have ht' := ht.score
  constructor
  · have := terminal_offset t.mask ht.indep
    change t.score ≤ limit t.mask t.stock at h
    unfold limit at h
    omega
  intro hd
  by_contra! hlow
  have h1 : t.score ≤ limit t.mask 1 := h.trans (cap_mono _ _ (by omega))
  have := cheap_terminal t.mask ht.indep hd
  omega

/-- Combining this play estimate with a full path/core of weight at least
J+bonus+α gives the same two-unit test also for incomplete terminals.
Here i and j count missing path and core pegs, respectively. -/
theorem supply_bound {k g i j Z J bonus α U Q : ℤ} (hs : Start s)
    (play : ReflTransGen Step s t) (ht : Finish k g t)
    (hin : 0 ≤ i) (hjn : 0 ≤ j)
    (target : 3*k+i+j ≤ g) (hz : 0 < Z) (small : J+bonus < 2*Z)
    (full : i+j = 0 → bit t.mask 1 = 0)
    (budget : (t.stock : ℤ)*Z + α-j +
      (if i+j = 0 then J+bonus else 0) ≤ U+Q) :
    2*Z + J+bonus + α ≤ U+Q := by
  obtain ⟨h,hd⟩ := stock_bound hs play ht (by omega)
  split at budget
  · rename_i he
    have h₂ : (2:ℤ) ≤ t.stock := by exact_mod_cast hd (full he)
    have := mul_le_mul_of_nonneg_right h₂ hz.le
    omega
  have h₂ : 4 + (j-1) ≤ (t.stock : ℤ) := by omega
  have h₃ : j-1 ≤ ((t.stock : ℤ) - 4)*Z := by
    by_cases h₄ : j = 0
    · have hp : 0 ≤ ((t.stock : ℤ) - 4)*Z := mul_nonneg (by omega) hz.le
      omega
    exact le_trans (by omega : j-1 ≤ (t.stock : ℤ) - 4)
      (le_mul_of_one_le_right (by omega) (by omega))
  linarith

#print axioms invariant
#print axioms stock_bound
#print axioms supply_bound

end EdgeLoss.Six
