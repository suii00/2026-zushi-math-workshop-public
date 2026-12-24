import QuotientPeriod

/-!
An integer version of the weighted bound described in README.md.
A gain of 8 accounts for q = 1 and 3 for q = 2. Each q ≥ 5 costs
one unit. The units are powers of 15/13. No logarithms are required.
-/

namespace GPFTribonacci.QuotientPeriod

def weight (s : State) (n : Nat) : Nat :=
  term s n + 2 * term s (n+1) + 3 * term s (n+2)

theorem balance {s : State} (hp : s.Prime) (n : Nat) :
    weight s (n+1) + quotient s n * term s (n+3) =
    weight s n + 3 * term s (n+3) := by
  rw [quotient_mul hp, state_eq_terms]
  unfold weight State.sum
  dsimp
  rw [show n+1+1 = n+2 by omega, show n+1+2 = n+3 by omega]
  omega

def gain (q : Nat) := if q = 1 then 8 else if q = 2 then 3 else 0
def loss (q : Nat) := if 5 ≤ q then 1 else 0

def gains (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => gains s n + gain (quotient s n)

def losses (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => losses s n + loss (quotient s n)

theorem one_step {s : State} (hp : s.Prime) (n : Nat) :
    let q := quotient s n
    weight s (n+1) * 13^gain q * 15^loss q ≤ weight s n * 15^gain q * 13^loss q := by
  have eq := quotient_mul hp n
  rw [state_eq_terms] at eq
  simp only [State.sum] at eq
  have h0 := ((term_isGPFSequence hp).1 n).1
  have pos : 0 < quotient s n := by
    rcases Nat.eq_zero_or_pos (quotient s n) with e | h
    · rw [e,Nat.zero_mul] at eq
      omega
    · exact h
  have acc := balance hp n
  dsimp only [gain, loss]
  unfold weight at acc ⊢
  by_cases h : quotient s n = 1
  · simp [h] at eq acc ⊢
    omega
  by_cases k : quotient s n = 2
  · simp [k] at eq acc ⊢
    omega
  by_cases b : 5 ≤ quotient s n
  · have t := Nat.mul_le_mul_right (term s (n+3)) b
    simp [h,k,b]
    omega
  · have t := Nat.mul_le_mul_right (term s (n+3)) (show 3 ≤ quotient s n by omega)
    simp [h,k,b]
    omega

private theorem le_frac {a b c d e f g : Nat}
    (h : a * b ≤ c * d) (h' : c * e ≤ f * g) :
    a * (e*b) ≤ f * (g*d) := by
  calc
    _ = a * b * e := by ac_rfl
    _ ≤ c * d * e := Nat.mul_le_mul_right _ h
    _ = c * e * d := by ac_rfl
    _ ≤ f * g * d := Nat.mul_le_mul_right _ h'
    _ = _ := by ac_rfl

theorem weight_bound {s : State} (hp : s.Prime) (n : Nat) :
    weight s n * (13^gains s n * 15^losses s n) ≤
      weight s 0 * (15^gains s n * 13^losses s n) := by
  induction n with
  | zero => simp [gains,losses]
  | succ n ih =>
    have next := one_step hp n
    dsimp only at next
    rw [Nat.mul_assoc, Nat.mul_assoc (weight s n)] at next
    simp only [gains, losses, Nat.pow_add]
    rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm (15^gains s n)]
    exact le_frac next ih

theorem periodic_of_count_bound {s : State} (hp : s.Prime) (B : Nat)
    (h : ∀ n, gains s n ≤ losses s n + B) :
    FiniteOrbit.EventuallyPeriodic (term s) := by
  apply (eventuallyPeriodic_iff_bounded s).mpr
  refine ⟨weight s 0 * 15^B, fun n => ?_⟩
  have ratio : 15^gains s n * 13^losses s n ≤ 15^B * (13^gains s n * 15^losses s n) := by
    let r := losses s n + B - gains s n
    have e : gains s n + r = losses s n + B := by have := h n; omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 13^B from Nat.pow_pos (by decide))
    calc
      _ = 15^gains s n * 13^(losses s n + B) := by rw [Nat.pow_add]; ac_rfl
      _ = 15^gains s n * (13^gains s n * 13^r) := by rw [← e, Nat.pow_add]
      _ ≤ 15^gains s n * (13^gains s n * 15^r) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) r))
      _ = 15^(gains s n + r) * 13^gains s n := by rw [Nat.pow_add]; ac_rfl
      _ = 15^B * (13^gains s n * 15^losses s n) := by rw [e,Nat.pow_add]; ac_rfl
      _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have p : 0 < 13^gains s n * 15^losses s n :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  apply Nat.le_trans (show term s n ≤ weight s n by unfold weight; omega)
  apply Nat.le_of_mul_le_mul_right _ p
  rw [Nat.mul_assoc]
  exact Nat.le_trans (weight_bound hp n) (Nat.mul_le_mul_left _ ratio)

#print axioms balance
#print axioms one_step
#print axioms weight_bound
#print axioms periodic_of_count_bound
end GPFTribonacci.QuotientPeriod
