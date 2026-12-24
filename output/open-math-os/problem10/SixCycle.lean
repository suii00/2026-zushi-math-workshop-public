import ExactPeriod

/-!
Test the weighted bound in README.md against the cycle starting at
(37, 139, 73). The product of its upper bounds grows
without bound even though the orbit itself has period six.
-/
namespace GPFTribonacci.SixCycle
open QuotientPeriod

def seed : State := ⟨37,139,73⟩

theorem prime_seed : seed.Prime ∧ seed.Odd := by
  unfold State.Prime State.Odd seed
  decide +kernel

set_option maxRecDepth 4096 in
theorem period : PeriodFrom seed 0 6 := by
  apply (periodFrom_iff_repeat ..).mpr
  decide +kernel

set_option maxRecDepth 4096 in
theorem quotients : [quotient seed 0,quotient seed 1,quotient seed 2,
    quotient seed 3,quotient seed 4,quotient seed 5] = [3,5,5,5,1,3] := by
  decide +kernel

/-- A and C count q=1 and q≥5 in the first n quotients. -/
def A : Nat → Nat
  | 0 => 0
  | n+1 => A n + if quotient seed n = 1 then 1 else 0

def C : Nat → Nat
  | 0 => 0
  | n+1 => C n + if 5 ≤ quotient seed n then 1 else 0

private theorem count_periods (f : Nat → Nat) (w : Nat → Nat) (a : Nat)
    (hz : f 0 = 0) (hf : ∀ i, f (i+1) = f i + w (quotient seed i))
    (ha : w 3 + w 5 + w 5 + w 5 + w 1 + w 3 = a) (k : Nat) :
    f (6*k) = a*k := by
  have shift (j i : Nat) : quotient seed (6*j+i) = quotient seed i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have per := ((periodFrom_iff_exact_quotient prime_seed.1 0 6).mp period).2
      rw [Nat.mul_succ, show 6*j+6+i = 0+6+(6*j+i) by omega, per, Nat.zero_add, ih]
  have q := quotients
  simp only [List.cons.injEq, and_true] at q
  obtain ⟨q0,q1,q2,q3,q4,q5⟩ := q
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ a]
    have eq (i : Nat) : f (6*k+i+1) = f (6*k+i) + w (quotient seed i) := by
      rw [hf, shift]
    have e0 := eq 0
    have e1 := eq 1
    have e2 := eq 2
    have e3 := eq 3
    have e4 := eq 4
    have e5 := eq 5
    simp only [q0,q1,q2,q3,q4,q5,Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] at e0 e1 e2 e3 e4 e5
    omega

theorem counts (k : Nat) : A (6*k) = k ∧ C (6*k) = 3*k := by
  have a := count_periods A (fun q => if q = 1 then 1 else 0) 1 rfl
    (fun i => by rw [A]) (by decide) k
  have c := count_periods C (fun q => if 5 ≤ q then 1 else 0) 3 rfl
    (fun i => by rw [C]) (by decide) k
  exact ⟨by simpa using a,c⟩

/-- This is the negation of boundedness of 3^A (13/15)^C,
with denominators cleared. The orbit is nevertheless periodic. -/
theorem no_uniform_estimate : ¬ ∃ B : Nat, ∀ n,
    3^A n * 13^C n ≤ B * 15^C n := by
  have lower (k : Nat) : (k+2) * 3375^k ≤ 2 * 6591^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (k+1+2)]
      rw [Nat.mul_assoc, ← Nat.mul_assoc 2]
      have g := Nat.mul_le_mul_right 6591 ih
      rw [Nat.mul_comm (k+2), Nat.mul_assoc] at g
      exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) g
  rintro ⟨B,h⟩
  have u := h (6*(2*B))
  rw [(counts (2*B)).1, (counts (2*B)).2, Nat.pow_mul 13 3, Nat.pow_mul 15 3, ← Nat.mul_pow] at u
  have g := Nat.mul_le_mul_left 2 u
  rw [← Nat.mul_assoc 2 B] at g
  have t : (2*B+2)*3375^(2*B) ≤ (2*B)*3375^(2*B) := Nat.le_trans (lower (2*B)) g
  have := Nat.le_of_mul_le_mul_right t (Nat.pow_pos (by decide))
  omega

#print axioms prime_seed
#print axioms period
#print axioms quotients
#print axioms counts
#print axioms no_uniform_estimate
end GPFTribonacci.SixCycle
