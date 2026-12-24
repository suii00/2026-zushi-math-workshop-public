import GPFTribonacci

namespace GPFTribonacci.PrimeSumRuns

/-- Every transition in this initial run has a prime sum. -/
def HasPrimeSums (s : State) (length : Nat) : Prop :=
  ∀ i : Fin length, Prime (orbit s i.val).sum

private def linearStep (s : State) : State := ⟨s.b, s.c, s.sum⟩

private abbrev linearOrbit (s : State) : Nat → State := FiniteOrbit.orbit linearStep s

private theorem prime_sum_step {s : State} (hp : Prime s.sum) : step s = linearStep s := by
  have h := hp.1
  have exactSum : gpf s.sum = s.sum := by
    simpa using gpf_eq_of_mul hp (q := 1) (by omega) (by omega)
  simp only [step, linearStep, exactSum]

private theorem linear_orbit_of_prime_sums {s : State} {length n : Nat}
    (run : HasPrimeSums s length) (within : n ≤ length) : orbit s n = linearOrbit s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbit_succ, prime_sum_step (run ⟨n, by omega⟩), ih (by omega)]
    rfl

private abbrev ModState := Fin 3 × Fin 3 × Fin 3

private def mod3 (n : Nat) : Fin 3 := ⟨n % 3, Nat.mod_lt n (by decide)⟩

private def residue (s : State) : ModState := (mod3 s.a, mod3 s.b, mod3 s.c)

private def residueStep (r : ModState) : ModState :=
  (r.2.1, r.2.2, mod3 (r.1.val + r.2.1.val + r.2.2.val))

private abbrev residueOrbit (r : ModState) : Nat → ModState := FiniteOrbit.orbit residueStep r

private theorem residue_linear (s : State) : residue (linearStep s) = residueStep (residue s) := by
  unfold linearStep residue residueStep
  congr 2
  apply Fin.ext
  change (s.a + s.b + s.c) % 3 = (s.a % 3 + s.b % 3 + s.c % 3) % 3
  calc
    _ = ((s.a + s.b) % 3 + s.c % 3) % 3 := Nat.add_mod _ _ _
    _ = ((s.a % 3 + s.b % 3) % 3 + s.c % 3) % 3 := by rw [← Nat.add_mod s.a s.b 3]
    _ = _ := Nat.mod_add_mod _ _ _

private theorem residue_orbit (s : State) (n : Nat) :
    residue (linearOrbit s n) = residueOrbit (residue s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change residue (linearStep (linearOrbit s n)) = residueStep (residueOrbit (residue s) n)
    rw [residue_linear, ih]

private theorem prime_mod_ne_zero {p d : Nat} (hp : Prime p) (hd : 1 < d) (hle : d < p) :
    p % d ≠ 0 := by
  intro hz
  rcases hp.2 d (Nat.dvd_of_mod_eq_zero hz) with h | h <;> omega

private theorem generated_residues_nonzero {s : State} {length : Nat} (hp : s.Prime)
    (run : HasPrimeSums s length) (i : Fin length) :
    (residueOrbit (residue s) (i.val + 1)).2.2 ≠ 0 := by
  rw [← residue_orbit, ← linear_orbit_of_prime_sums run (by omega : i.val + 1 ≤ length)]
  rw [orbit_succ, prime_sum_step (run i)]
  have hstate := orbit_prime hp i.val
  have ha := hstate.1.1
  have hb := hstate.2.1.1
  have hc := hstate.2.2.1
  intro hz
  have hzNat := congrArg Fin.val hz
  exact prime_mod_ne_zero (run i) (by decide : 1 < 3) (by unfold State.sum; omega) hzNat

private theorem zero_within_seven : ∀ a b c : Fin 3, ∃ i : Fin 7,
    (residueOrbit (a, b, c) (i.val + 1)).2.2 = 0 := by decide

private theorem zero_within_four : ∀ a b c : Fin 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → ∃ i : Fin 4,
    (residueOrbit (a, b, c) (i.val + 1)).2.2 = 0 := by decide

/-- Even allowing the prime 2 in the seed, there are at most six prime sums in a row. -/
theorem at_most_six {s : State} (hp : s.Prime) : ¬ HasPrimeSums s 7 := by
  intro run
  obtain ⟨i, hi⟩ := zero_within_seven (mod3 s.a) (mod3 s.b) (mod3 s.c)
  exact generated_residues_nonzero hp run i hi

/-- When all three prime inputs exceed 3, there are at most three prime sums in a row. -/
theorem at_most_three {s : State} (hp : s.Prime) (ha : 3 < s.a) (hb : 3 < s.b) (hc : 3 < s.c) :
    ¬ HasPrimeSums s 4 := by
  intro run
  have notZero (p : Nat) (prime : Prime p) (large : 3 < p) : mod3 p ≠ 0 :=
    fun hz => prime_mod_ne_zero prime (by decide : 1 < 3) large (congrArg Fin.val hz)
  obtain ⟨i, hi⟩ := zero_within_four (mod3 s.a) (mod3 s.b) (mod3 s.c)
    (notZero _ hp.1 ha) (notZero _ hp.2.1 hb) (notZero _ hp.2.2 hc)
  exact generated_residues_nonzero hp run i hi

theorem six_prime_sums_witness : HasPrimeSums ⟨5, 3, 3⟩ 6 := by
  unfold HasPrimeSums
  decide

theorem three_prime_sums_witness : HasPrimeSums ⟨5, 5, 7⟩ 3 := by
  unfold HasPrimeSums
  decide

theorem six_run_sums :
    List.ofFn (fun i : Fin 7 => (orbit ⟨5, 3, 3⟩ i.val).sum) =
      [11, 17, 31, 59, 107, 197, 363] := by decide

theorem three_run_sums :
    List.ofFn (fun i : Fin 4 => (orbit ⟨5, 5, 7⟩ i.val).sum) = [17, 29, 53, 99] := by decide

private theorem six_residues_force_zeros : ∀ a b c : Fin 3,
    (∀ i : Fin 6, (residueOrbit (a, b, c) (i.val + 1)).2.2 ≠ 0) →
      a ≠ 0 ∧ b = 0 ∧ c = 0 := by decide

private theorem prime_eq_of_mod_zero {p d : Nat} (hp : Prime p) (hd : 1 < d) (hz : p % d = 0) :
    p = d := by
  rcases hp.2 d (Nat.dvd_of_mod_eq_zero hz) with h | h <;> omega

private theorem prime_of_linear_sum {s : State} (run : HasPrimeSums s 6) (i : Fin 6) {n : Nat}
    (h : (linearOrbit s i.val).sum = n) : Prime n := by
  simpa only [linear_orbit_of_prime_sums run (Nat.le_of_lt i.isLt), h] using run i

private theorem affine_mod_of_residue {p r : Nat} (hr : r < 5) (h : p % 5 = r) (m b : Nat) :
    (m * p + b) % 5 = (m * r + b) % 5 := by
  rw [Nat.add_mod (m * p) b, Nat.add_mod (m * r) b,
    Nat.mul_mod m p 5, Nat.mul_mod m r 5, h, Nat.mod_eq_of_lt hr]

private theorem five_of_six_prime_sums {p : Nat} (hp : Prime p) (run : HasPrimeSums ⟨p, 3, 3⟩ 6) :
    p = 5 := by
  have first : Prime (1 * p + 6) := prime_of_linear_sum run 0 (by
    simp only [linearOrbit, FiniteOrbit.orbit, State.sum]
    omega)
  have second : Prime (1 * p + 12) := prime_of_linear_sum run 1 (by
    simp only [linearOrbit, FiniteOrbit.orbit, linearStep, State.sum]
    omega)
  have third : Prime (2 * p + 21) := prime_of_linear_sum run 2 (by
    simp only [linearOrbit, FiniteOrbit.orbit, linearStep, State.sum]
    omega)
  have sixth : Prime (13 * p + 132) := prime_of_linear_sum run 5 (by
    simp only [linearOrbit, FiniteOrbit.orbit, linearStep, State.sum]
    omega)
  have res : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  rcases res with h | h | h | h | h
  · exact prime_eq_of_mod_zero hp (by decide) h
  · exact False.elim (prime_mod_ne_zero sixth (by decide : 1 < 5) (by omega)
      ((affine_mod_of_residue (by decide) h 13 132).trans (by decide)))
  · exact False.elim (prime_mod_ne_zero third (by decide : 1 < 5) (by omega)
      ((affine_mod_of_residue (by decide) h 2 21).trans (by decide)))
  · exact False.elim (prime_mod_ne_zero second (by decide : 1 < 5) (by omega)
      ((affine_mod_of_residue (by decide) h 1 12).trans (by decide)))
  · exact False.elim (prime_mod_ne_zero first (by decide : 1 < 5) (by omega)
      ((affine_mod_of_residue (by decide) h 1 6).trans (by decide)))

/-- The ordered seed `(5, 3, 3)` is the only prime seed attaining the six-step bound. -/
theorem six_prime_sums_iff {s : State} (hp : s.Prime) :
    HasPrimeSums s 6 ↔ s = ⟨5, 3, 3⟩ := by
  constructor
  · intro run
    obtain ⟨a, b, c⟩ := s
    obtain ⟨_, hb, hc⟩ := six_residues_force_zeros (mod3 a) (mod3 b) (mod3 c)
      (generated_residues_nonzero hp run)
    have b_eq : b = 3 := prime_eq_of_mod_zero hp.2.1 (by decide) (congrArg Fin.val hb)
    have c_eq : c = 3 := prime_eq_of_mod_zero hp.2.2 (by decide) (congrArg Fin.val hc)
    subst b
    subst c
    exact congrArg (fun a => State.mk a 3 3) (five_of_six_prime_sums hp.1 run)
  · rintro rfl
    exact six_prime_sums_witness

#print axioms at_most_six
#print axioms at_most_three
#print axioms six_prime_sums_witness
#print axioms three_prime_sums_witness
#print axioms six_prime_sums_iff

end GPFTribonacci.PrimeSumRuns
