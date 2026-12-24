import ExactPeriod
import ProjectivePeriod

/-!
A finite equality test for a genuine period. Unlike the modular result,
the requested period d itself works, even if the first collision is later.
-/

namespace GPFTribonacci.QuotientPeriod

private theorem extend_word (q : Nat → Nat) {p d L : Nat}
    (hp : 0 < p) (hL : p ≤ L) (hm : d ∣ p)
    (hper : ∀ i, q (i+p) = q i) (hf : ∀ i, d+i < L → q (d+i) = q i) :
    ∀ i, q (d+i) = q i := by
  have small (i : Nat) (hi : i < L) : q i = q (i % d) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have hdpos := Nat.pos_of_dvd_of_pos hm hp
      by_cases h : i < d
      · rw [Nat.mod_eq_of_lt h]
      have step := hf (i-d) (by omega)
      rw [show d+(i-d) = i by omega] at step
      rw [step, ih (i-d) (by omega) (by omega), ← Nat.mod_eq_sub_mod (by omega : d ≤ i)]
  have all (i : Nat) : q i = q (i % d) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases h : i < p
      · exact small i (by omega)
      have e := hper (i-p)
      rw [Nat.sub_add_cancel (by omega : p ≤ i)] at e
      rw [e, ih (i-p) (by omega)]
      conv => rhs; rw [← Nat.sub_add_cancel (by omega : p ≤ i)]
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hm, Nat.add_zero, Nat.mod_mod]
  intro i
  rw [all (d+i), Nat.add_mod_left, ← all i]

/-- A finite word of exact quotients certifies period d from N for all time. -/
theorem periodFrom_iff_finite_quotient {s : State} (hp : s.Prime) (N d : Nat) :
    PeriodFrom s N d ↔ 0 < d ∧ ∀ n, d+n < modulus s N ^ 3 * d →
      quotient s (N+d+n) = quotient s (N+n) := by
  rw [periodFrom_iff_exact_quotient hp]
  constructor
  · exact fun ⟨hd,h⟩ => ⟨hd, fun n _ => h n⟩
  rintro ⟨hd,h⟩
  obtain ⟨k,hk,bound,per⟩ := periodFrom_of_finite_quotient_product hp (N := N) hd
    (fun n hn => congrArg (fun a => a % modulus s N) (h n hn))
  have ret := ((periodFrom_iff_exact_quotient hp N _).mp per).2
  refine ⟨hd, fun n => ?_⟩
  have g := extend_word (fun i => quotient s (N+i)) (Nat.mul_pos hk hd)
    (Nat.mul_le_mul_right d bound) (Nat.dvd_mul_left d k)
    (fun i => by rw [Nat.add_comm i, ← Nat.add_assoc, ret])
    (fun i hi => by rw [← Nat.add_assoc, h i hi]) n
  simpa only [← Nat.add_assoc] using g

/-- Fewer exact blocks suffice when the return is certified projectively. -/
theorem periodFrom_iff_projective_test {s : State} (hp : s.Prime) (N d : Nat)
    (ps : List Nat) (ha : (orbit s N).a ∈ ps) (hb : (orbit s N).b ∈ ps)
    (hc : (orbit s N).c ∈ ps) :
    PeriodFrom s N d ↔ 0 < d ∧ ∀ n, d+n < budget ps * d →
      quotient s (N+d+n) = quotient s (N+n) := by
  rw [periodFrom_iff_exact_quotient hp]
  constructor
  · exact fun ⟨hd,h⟩ => ⟨hd, fun n _ => h n⟩
  rintro ⟨hd,h⟩
  obtain ⟨k,hk,bound,per⟩ := periodFrom_of_projective hp (N := N) hd ps ha hb hc
    (fun p _ n hn => congrArg (fun a => a % p) (h n hn))
  have ret := ((periodFrom_iff_exact_quotient hp N _).mp per).2
  refine ⟨hd, fun n => ?_⟩
  have g := extend_word (fun i => quotient s (N+i)) (Nat.mul_pos hk hd)
    (Nat.mul_le_mul_right d bound) (Nat.dvd_mul_left d k)
    (fun i => by rw [Nat.add_comm i, ← Nat.add_assoc, ret])
    (fun i hi => by rw [← Nat.add_assoc, h i hi]) n
  simpa only [← Nat.add_assoc] using g

#print axioms periodFrom_iff_projective_test
#print axioms periodFrom_iff_finite_quotient
end GPFTribonacci.QuotientPeriod
