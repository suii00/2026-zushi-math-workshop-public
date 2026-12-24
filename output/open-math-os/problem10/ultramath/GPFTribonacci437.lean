/-
GPF-Tribonacci: general lemmas used in the investigation of Problem 10.
Complete proofs with no project-specific axioms and kernel-checked computations only.
-/
import Mathlib

namespace GPFTribonacci

/-- The greatest prime factor, with Mathlib's default values at 0 and 1. -/
def gpf (n : ℕ) : ℕ := n.maxPrimeFac

/-- The integer quotient in one GPF-Tribonacci step. -/
def quotient (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  (a n + a (n + 1) + a (n + 2)) / a (n + 3)

/-- The recurrence from the source problem, expressed directly using `gpf`. -/
def FollowsGPF (a : ℕ → ℕ) : Prop :=
  ∀ n, a (n + 3) = gpf (a n + a (n + 1) + a (n + 2))

/-- The full source setup: three prime initial values and the GPF recurrence. -/
def IsGPFTribonacci (a : ℕ → ℕ) : Prop :=
  (a 0).Prime ∧ (a 1).Prime ∧ (a 2).Prime ∧ FollowsGPF a

lemma next_prime {a : ℕ → ℕ} (ha : FollowsGPF a) (n : ℕ)
    (h : 1 < a n + a (n + 1) + a (n + 2)) : (a (n + 3)).Prime := by
  rw [ha n, gpf]
  exact Nat.prime_maxPrimeFac_of_one_lt h

lemma prime_of_isGPFTribonacci {a : ℕ → ℕ} (ha : IsGPFTribonacci a) (n : ℕ) :
    (a n).Prime := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n < 3
      · interval_cases n
        · exact ha.1
        · exact ha.2.1
        · exact ha.2.2.1
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
        subst n
        rw [show 3 + k = k + 3 by omega]
        apply next_prime ha.2.2.2
        have h0 := (ih k (by omega)).two_le
        have h1 := (ih (k + 1) (by omega)).two_le
        have h2 := (ih (k + 2) (by omega)).two_le
        omega

lemma sum_eq_quotient_mul {a : ℕ → ℕ} (ha : FollowsGPF a) (n : ℕ) :
    a n + a (n + 1) + a (n + 2) = quotient a n * a (n + 3) := by
  symm
  apply Nat.div_mul_cancel
  rw [ha n, gpf]
  exact Nat.maxPrimeFac_dvd

/-- Two primes are equal as soon as one divides the other. -/
lemma prime_eq_of_prime_dvd {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (h : p ∣ r) : p = r := by
  rcases hr.eq_one_or_self_of_dvd p h with h1 | hpr
  · exact (hp.ne_one h1).elim
  · exact hpr

/-- A finite-type sequence pulled back by one fixed map must return to its initial value. -/
theorem backchain_recurs {α : Type*} [Finite α] (x : ℕ → α) (R : α → α)
    (h : ∀ n, x n = R (x (n + 1))) : ∃ k : ℕ, 0 < k ∧ x k = x 0 := by
  have pull : ∀ i k : ℕ, x i = x (i + 1 + k) → x 0 = x (k + 1) := by
    intro i
    induction i with
    | zero =>
        intro k hk
        simpa [Nat.add_comm] using hk
    | succ i ih =>
        intro k hk
        apply ih k
        have hki : i + 1 + 1 + k = i + 1 + k + 1 := by omega
        rw [hki] at hk
        calc
          x i = R (x (i + 1)) := h i
          _ = R (x (i + 1 + k + 1)) := congrArg R hk
          _ = x (i + 1 + k) := (h (i + 1 + k)).symm
  obtain ⟨i, j, hij, hx⟩ := Finite.exists_ne_map_eq_of_infinite x
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hidx : i + k + 1 = i + 1 + k := by omega
    rw [hidx] at hx
    refine ⟨k + 1, Nat.zero_lt_succ k, ?_⟩
    exact (pull i k hx).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    have hidx : j + k + 1 = j + 1 + k := by omega
    rw [hidx] at hx
    refine ⟨k + 1, Nat.zero_lt_succ k, ?_⟩
    exact (pull j k hx.symm).symm

/-- One three-step block with quotients 1, 3, 5, expressed without division. -/
def Block135 (a : ℕ → ℤ) (n : ℕ) : Prop :=
  a n + a (n + 1) + a (n + 2) = a (n + 3) ∧
  a (n + 1) + a (n + 2) + a (n + 3) = 3 * a (n + 4) ∧
  a (n + 2) + a (n + 3) + a (n + 4) = 5 * a (n + 5)

/-- The linear functional whose reciprocal 5-adic scaling controls repeated 1,3,5 blocks. -/
def defect (a : ℕ → ℤ) (n : ℕ) : ℤ := a n - 3 * a (n + 2)

lemma defect_three_step {a : ℕ → ℤ} {n : ℕ} (h : Block135 a n) :
    defect a n = 5 * defect a (n + 3) := by
  rcases h with ⟨h0, h1, h2⟩
  unfold defect
  linear_combination h0 - h1 - 3 * h2

/-- The defect is nonzero at two prime-valued coordinates. -/
lemma defect_ne_zero_of_prime {a : ℕ → ℕ} {n : ℕ}
    (hn : (a n).Prime) (hn2 : (a (n + 2)).Prime) :
    defect (fun k => (a k : ℤ)) n ≠ 0 := by
  intro hzero
  have hxy : a n = 3 * a (n + 2) := by
    have hz : (a n : ℤ) - 3 * a (n + 2) = 0 := hzero
    exact_mod_cast sub_eq_zero.mp hz
  have hdvd : 3 ∣ a n := ⟨a (n + 2), hxy⟩
  rcases hn.eq_one_or_self_of_dvd 3 hdvd with hfalse | hthree
  · norm_num at hfalse
  · have hy := hn2.two_le
    omega

/-- General shifted form of the (1,3,5)^r identity, for arbitrary integer sequences. -/
theorem defect_pow135 {a : ℕ → ℤ} {n r : ℕ}
    (h : ∀ j < r, Block135 a (n + 3 * j)) :
    defect a n = 5 ^ r * defect a (n + 3 * r) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
      have hfirst : Block135 a n := by
        simpa using h 0 (Nat.zero_lt_succ r)
      have hrest : ∀ j < r, Block135 a (n + 3 + 3 * j) := by
        intro j hj
        have hj' : n + 3 + 3 * j = n + 3 * (j + 1) := by ring
        rw [hj']
        exact h (j + 1) (Nat.succ_lt_succ hj)
      have hi := defect_three_step hfirst
      have hr := ih hrest
      have hindex : n + 3 + 3 * r = n + 3 * (r + 1) := by ring
      rw [hindex] at hr
      calc
        defect a n = 5 * defect a (n + 3) := hi
        _ = 5 * (5 ^ r * defect a (n + 3 * (r + 1))) := by rw [hr]
        _ = 5 ^ (r + 1) * defect a (n + 3 * (r + 1)) := by ring

/-- A nonzero defect bounds the number of consecutive 1,3,5 blocks. -/
theorem pow_le_natAbs_defect {a : ℕ → ℤ} {n r : ℕ}
    (h : ∀ j < r, Block135 a (n + 3 * j)) (hne : defect a n ≠ 0) :
    5 ^ r ≤ (defect a n).natAbs := by
  have hid := defect_pow135 h
  have hne' : defect a (n + 3 * r) ≠ 0 := by
    intro hz
    apply hne
    rw [hid, hz, mul_zero]
  have hpos : 0 < (defect a (n + 3 * r)).natAbs := Int.natAbs_pos.mpr hne'
  rw [hid, Int.natAbs_mul, Int.natAbs_pow]
  norm_num
  exact hpos

/-- Turn three quotient values for the source recurrence into a division-free block. -/
lemma block135_of_gpf {a : ℕ → ℕ} (ha : FollowsGPF a) {n : ℕ}
    (h1 : quotient a n = 1) (h3 : quotient a (n + 1) = 3)
    (h5 : quotient a (n + 2) = 5) :
    Block135 (fun k => (a k : ℤ)) n := by
  have e0 := sum_eq_quotient_mul ha n
  have e1 := sum_eq_quotient_mul ha (n + 1)
  have e2 := sum_eq_quotient_mul ha (n + 2)
  have e0' : a n + a (n + 1) + a (n + 2) = a (n + 3) := by
    simpa [h1] using e0
  have e1' : a (n + 1) + a (n + 2) + a (n + 3) = 3 * a (n + 4) := by
    simpa [h3] using e1
  have e2' : a (n + 2) + a (n + 3) + a (n + 4) = 5 * a (n + 5) := by
    simpa [h5] using e2
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    exact_mod_cast e0'
  · dsimp only
    exact_mod_cast e1'
  · dsimp only
    exact_mod_cast e2'

/-- The same elementary lower bound for prime-valued source terms. -/
theorem pow_le_natAbs_defect_of_gpf {a : ℕ → ℕ} (ha : FollowsGPF a) {n r : ℕ}
    (hn : (a n).Prime) (hn2 : (a (n + 2)).Prime)
    (hq : ∀ j < r, quotient a (n + 3 * j) = 1 ∧
      quotient a (n + 3 * j + 1) = 3 ∧ quotient a (n + 3 * j + 2) = 5) :
    5 ^ r ≤ ((a n : ℤ) - 3 * a (n + 2)).natAbs := by
  apply pow_le_natAbs_defect (a := fun k => (a k : ℤ)) (n := n) (r := r) ?_
    (defect_ne_zero_of_prime hn hn2)
  intro j hj
  obtain ⟨h1, h3, h5⟩ := hq j hj
  exact block135_of_gpf ha h1 h3 h5

/-- The shifted identity specialised to the natural-valued, prime-factor source recurrence. -/
theorem defect_pow135_of_gpf {a : ℕ → ℕ} (ha : FollowsGPF a) {n r : ℕ}
    (hq : ∀ j < r, quotient a (n + 3 * j) = 1 ∧
      quotient a (n + 3 * j + 1) = 3 ∧ quotient a (n + 3 * j + 2) = 5) :
    (a n : ℤ) - 3 * a (n + 2) =
      5 ^ r * ((a (n + 3 * r) : ℤ) - 3 * a (n + 3 * r + 2)) := by
  change defect (fun k => (a k : ℤ)) n =
    5 ^ r * defect (fun k => (a k : ℤ)) (n + 3 * r)
  apply defect_pow135
  intro j hj
  obtain ⟨h1, h3, h5⟩ := hq j hj
  exact block135_of_gpf ha h1 h3 h5

#print axioms GPFTribonacci.prime_of_isGPFTribonacci
#print axioms GPFTribonacci.backchain_recurs
#print axioms GPFTribonacci.defect_pow135
#print axioms GPFTribonacci.pow_le_natAbs_defect
#print axioms GPFTribonacci.pow_le_natAbs_defect_of_gpf
#print axioms GPFTribonacci.defect_pow135_of_gpf

end GPFTribonacci
