import Game

namespace CircularNim

/-- Bitset of all values f(0), ..., f(n-1). -/
def used (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => used f n ||| 2 ^ f n

theorem used_spec {f : Nat → Nat} (n v : Nat) :
    (used f n).testBit v = true ↔ ∃ j < n, f j = v := by
  induction n with
  | zero => simp [used]
  | succ n ih =>
    simp only [used, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨j,hj,hv⟩ | hv)
      · exact ⟨j, by omega, hv⟩
      · exact ⟨n, by omega, hv⟩
    · rintro ⟨j,hj,hv⟩
      by_cases h : j = n
      · exact Or.inr (h ▸ hv)
      · exact Or.inl ⟨j, by omega, hv⟩

def options (s i c past zeroPast : Nat) : Nat :=
  let left := used (fun j => value s j c) i
  let center := if s = 1 then
      used (fun j => value 0 j c) (i+1) ||| zeroPast ||| 2 ^ (value 0 i c)
    else 0
  left ||| past ||| center

theorem options_spec (s i c v : Nat) :
    (options s i c (used (value s i) c) (used (value 0 i) c)).testBit v = true ↔
    Reach value s i c v := by
  by_cases h : s = 1
  · subst s
    simp [options, Reach, used_spec, Nat.testBit_two_pow]
    grind only
  · simp [options, Reach, h, used_spec]

def cellOK (v m : Nat) : Bool :=
  !(m.testBit v) && (m &&& (2^v-1) == 2^v-1)

theorem cell_sound {v m : Nat} (h : cellOK v m = true) :
    m.testBit v = false ∧ ∀ w < v, m.testBit w = true := by
  simp only [cellOK, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  intro w hw
  have e := congrArg (fun n : Nat => n.testBit w) h.2
  simpa [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hw] using e

/-- Walk along one row, keeping bitsets for all earlier right-end moves. -/
def auditRow (s i : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | n+1, c, past, zeroPast =>
    let v := value s i c
    cellOK v (options s i c past zeroPast) &&
      auditRow s i n (c+1) (past ||| 2^v) (zeroPast ||| 2^(value 0 i c))

theorem audit_sound (s i n c : Nat)
    (h : auditRow s i n c (used (value s i) c) (used (value 0 i) c) = true) :
    ∀ x, c ≤ x → x < c+n → MexAt value s i x := by
  induction n generalizing c with
  | zero => intro x hl hr; omega
  | succ n ih =>
    simp only [auditRow, Bool.and_eq_true] at h
    intro x hl hr
    by_cases eq : x = c
    · subst x
      obtain ⟨miss,covers⟩ := cell_sound h.1
      refine ⟨fun bad => ?_, fun w hw => (options_spec s i c w).mp (covers w hw)⟩
      have t := (options_spec s i c _).mpr bad
      simp [miss] at t
    · exact ih (c+1) h.2 x (by omega) (by omega)

/-- Verify all base mex cells, both layers and all 25 left endpoint sizes. -/
def finiteCheck : Bool :=
  allBelow (fun s => allBelow (fun i => auditRow s i 768 0 0 0) 25) 2

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem finite_checked : finiteCheck = true := by decide +kernel

theorem finite_mex {s i c : Nat} (hs : s < 2) (hi : i < 25) (hc : c < 768) :
    MexAt value s i c := by
  have row := allBelow_spec.mp (allBelow_spec.mp finite_checked s hs) i hi
  exact audit_sound s i 768 0 row c (Nat.zero_le _) hc

end CircularNim
