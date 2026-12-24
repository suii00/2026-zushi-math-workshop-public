import GPFTribonacci

namespace GPFTribonacci.UnaryFour

/-- The odd output when the other two terms are both 2. -/
def advance (p : Nat) : Nat := gpf (p + 4)

abbrev trajectory (p : Nat) : Nat → Nat := FiniteOrbit.orbit advance p

theorem four_cycle : advance 3 = 7 ∧ advance 7 = 11 ∧ advance 11 = 5 ∧ advance 5 = 3 := by
  decide

private theorem gpf_eq_input_of_size {n : Nat} (hn : 2 ≤ n)
    (hodd : n % 2 = 1) (hlarge : n < 3 * gpf n) : gpf n = n := by
  obtain ⟨q, hq⟩ := (gpf_spec hn).2.1
  have nonzero : q ≠ 0 := by
    intro h
    simp [h] at hq
    omega
  have notTwo : q ≠ 2 := by
    intro h
    rw [h, Nat.mul_comm] at hq
    omega
  by_cases one : q = 1
  · simpa [one] using hq.symm
  have hqge : 3 ≤ q := by omega
  have lower := Nat.mul_le_mul_left (gpf n) hqge
  rw [← hq, Nat.mul_comm (gpf n) 3] at lower
  omega

private theorem gpf_eq_input_of_ge {p n : Nat} (hp : 11 < p) (hn : 2 ≤ n)
    (hupper : n ≤ p + 12) (hodd : n % 2 = 1) (hlarge : p ≤ gpf n) : gpf n = n :=
  gpf_eq_input_of_size hn hodd (by omega)

private theorem not_prime_of_multiple_of_three {n : Nat} (large : 3 < n)
    (multiple : n % 3 = 0) : ¬ Prime n := by
  intro prime
  rcases prime.2 3 (Nat.dvd_of_mod_eq_zero multiple) with h | h <;> omega

/-- A large odd input drops below itself in at most three iterations. -/
theorem drops_within_three {p : Nat} (hlarge : 11 < p) (hodd : p % 2 = 1) :
    ∃ j, 0 < j ∧ j ≤ 3 ∧ trajectory p j < p := by
  by_cases drop1 : trajectory p 1 < p
  · exact ⟨1, by decide, by decide, drop1⟩
  by_cases drop2 : trajectory p 2 < p
  · exact ⟨2, by decide, by decide, drop2⟩
  by_cases drop3 : trajectory p 3 < p
  · exact ⟨3, by decide, by decide, drop3⟩
  change ¬ gpf (p + 4) < p at drop1
  have first : gpf (p + 4) = p + 4 :=
    gpf_eq_input_of_ge hlarge (by omega) (by omega) (by omega) (by omega)
  change ¬ gpf (gpf (p + 4) + 4) < p at drop2
  rw [first] at drop2
  simp only [Nat.add_assoc] at drop2
  change ¬ gpf (p + 8) < p at drop2
  have second : gpf (p + 8) = p + 8 :=
    gpf_eq_input_of_ge hlarge (by omega) (by omega) (by omega) (by omega)
  change ¬ gpf (gpf (gpf (p + 4) + 4) + 4) < p at drop3
  rw [first] at drop3
  simp only [Nat.add_assoc] at drop3
  rw [second] at drop3
  simp only [Nat.add_assoc] at drop3
  change ¬ gpf (p + 12) < p at drop3
  have third : gpf (p + 12) = p + 12 :=
    gpf_eq_input_of_ge hlarge (by omega) (by omega) (by omega) (by omega)
  have multiple : (p + 4) % 3 = 0 ∨ (p + 8) % 3 = 0 ∨ (p + 12) % 3 = 0 := by
    have residue : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases residue with h | h | h
    · right; right; rw [Nat.add_mod, h]
    · right; left; rw [Nat.add_mod, h]
    · left; rw [Nat.add_mod, h]
  rcases multiple with dividesFirst | dividesSecond | dividesThird
  · exact False.elim (not_prime_of_multiple_of_three (by omega) dividesFirst
      (first ▸ (gpf_spec (by omega : 2 ≤ p + 4)).1))
  · exact False.elim (not_prime_of_multiple_of_three (by omega) dividesSecond
      (second ▸ (gpf_spec (by omega : 2 ≤ p + 8)).1))
  · exact False.elim (not_prime_of_multiple_of_three (by omega) dividesThird
      (third ▸ (gpf_spec (by omega : 2 ≤ p + 12)).1))

private theorem below_cutoff_within_two {p cutoff : Nat} (hp : Prime p) (hlarge : 3 < p)
    (hcutoff : p + 8 < 3 * (cutoff + 1)) :
    ∃ j, 0 < j ∧ j ≤ 2 ∧ trajectory p j ≤ cutoff := by
  by_cases h1 : trajectory p 1 ≤ cutoff
  · exact ⟨1, by decide, by decide, h1⟩
  by_cases h2 : trajectory p 2 ≤ cutoff
  · exact ⟨2, by decide, by decide, h2⟩
  have hodd : p % 2 = 1 := by
    rcases prime_two_or_odd hp with he | ho
    · omega
    · exact ho
  change ¬ gpf (p + 4) ≤ cutoff at h1
  have first : gpf (p + 4) = p + 4 :=
    gpf_eq_input_of_size (by omega) (by omega) (by omega)
  change ¬ gpf (gpf (p + 4) + 4) ≤ cutoff at h2
  rw [first] at h2
  change ¬ gpf (p + 8) ≤ cutoff at h2
  have second : gpf (p + 8) = p + 8 :=
    gpf_eq_input_of_size (by omega) (by omega) (by omega)
  have hmod : p % 3 ≠ 0 := by
    intro h
    rcases hp.2 3 (Nat.dvd_of_mod_eq_zero h) with he | he <;> omega
  have hmultiple : (p + 4) % 3 = 0 ∨ (p + 8) % 3 = 0 := by
    have residue : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases residue with h | h
    · right; rw [Nat.add_mod, h]
    · left; rw [Nat.add_mod, h]
  rcases hmultiple with divFirst | divSecond
  · exact False.elim (not_prime_of_multiple_of_three (by omega) divFirst
      (first ▸ (gpf_spec (by omega : 2 ≤ p + 4)).1))
  · exact False.elim (not_prime_of_multiple_of_three (by omega) divSecond
      (second ▸ (gpf_spec (by omega : 2 ≤ p + 8)).1))

/-- A prime greater than 3 drops below itself within two iterations. -/
theorem drops_within_two {p : Nat} (hp : Prime p) (hlarge : 3 < p) :
    ∃ j, 0 < j ∧ j ≤ 2 ∧ trajectory p j < p := by
  have hodd : p % 2 = 1 := by
    rcases prime_two_or_odd hp with he | ho
    · omega
    · exact ho
  obtain ⟨j, hj, hle, hcutoff⟩ :=
    below_cutoff_within_two (cutoff := p - 1) hp hlarge (by omega)
  exact ⟨j, hj, hle, by omega⟩

/-- With a prime initial value above 16, two iterations suffice to halve it. -/
theorem halves_within_two {p : Nat} (hp : Prime p) (hlarge : 16 < p) :
    ∃ j, 0 < j ∧ j ≤ 2 ∧ trajectory p j ≤ p / 2 :=
  below_cutoff_within_two hp (by omega) (by omega)

private theorem trajectory_prime {p : Nat} (hp : Prime p) (n : Nat) : Prime (trajectory p n) := by
  cases n with
  | zero => exact hp
  | succ n => exact (gpf_spec (by omega : 2 ≤ trajectory p n + 4)).1

private theorem trajectory_odd {p : Nat} (hp : p % 2 = 1) (n : Nat) :
    trajectory p n % 2 = 1 := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    change gpf (trajectory p n + 4) % 2 = 1
    exact gpf_odd_of_odd (by omega) (by omega)

private theorem trajectory_add (p i j : Nat) : trajectory p (i + j) = trajectory (trajectory p i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg advance ih

private theorem small_prime_reaches_three : ∀ p : Fin 12, Prime p.val → p.val % 2 = 1 →
    ∃ n : Fin 4, trajectory p.val n.val = 3 := by decide

/-- Every odd prime reaches the member 3 of the four-cycle. -/
theorem eventually_reaches_three {p : Nat} (hp : Prime p) (hodd : p % 2 = 1) :
    ∃ n, trajectory p n = 3 := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases small : p < 12
    · obtain ⟨n, hn⟩ := small_prime_reaches_three ⟨p, small⟩ hp hodd
      exact ⟨n.val, hn⟩
    · obtain ⟨j, _, _, drop⟩ := drops_within_two hp (by omega)
      obtain ⟨k, hk⟩ := ih (trajectory p j) drop (trajectory_prime hp j) (trajectory_odd hodd j)
      exact ⟨j + k, (trajectory_add p j k).trans hk⟩

/-- At some index the four-cycle starts, and its period is valid for the whole tail. -/
theorem eventually_four_cycle {p : Nat} (hp : Prime p) (hodd : p % 2 = 1) :
    ∃ i, trajectory p i = 3 ∧ ∀ n, trajectory p (i + 4 + n) = trajectory p (i + n) := by
  obtain ⟨i, hi⟩ := eventually_reaches_three hp hodd
  have repeatedState : trajectory p (i + 4) = trajectory p i := by
    rw [trajectory_add, hi]
    decide
  exact ⟨i, hi, FiniteOrbit.repeat_implies_period advance p repeatedState⟩

#print axioms drops_within_three
#print axioms drops_within_two
#print axioms halves_within_two
#print axioms eventually_four_cycle

end GPFTribonacci.UnaryFour
