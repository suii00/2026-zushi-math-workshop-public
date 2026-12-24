import UnaryFour

namespace GPFTribonacci

private def Settles (s : State) : Prop := ∃ n, (orbit s n).Odd

private theorem orbit_after_one (f : α → α) (x : α) (n : Nat) :
    FiniteOrbit.orbit f (f x) n = FiniteOrbit.orbit f x (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

private theorem settles_of_odd {s : State} (h : s.Odd) : Settles s := ⟨0, h⟩

private theorem settles_of_step {s : State} (h : Settles (step s)) : Settles s := by
  obtain ⟨n, hn⟩ := h
  have hstate : orbit (step s) n = orbit s (n + 1) := orbit_after_one step s n
  rw [hstate] at hn
  exact ⟨n + 1, hn⟩

private def adjacentTwos (a : Nat) : State := ⟨a, 2, 2⟩

private def separatedTwos (a : Nat) : State := ⟨2, a, 2⟩

private def afterTwoTwos (a : Nat) : State := ⟨2, 2, a⟩

private abbrev unary := UnaryFour.advance

private theorem unary_prime {a : Nat} (ha : Prime a) : Prime (unary a) := by
  have := ha.1
  exact (gpf_spec (by omega : 2 ≤ a + 4)).1

private theorem unary_odd {a : Nat} (ha : a % 2 = 1) : unary a % 2 = 1 :=
  gpf_odd_of_odd (by omega) (by omega)

private theorem adjacent_step (a : Nat) :
    step (adjacentTwos a) = afterTwoTwos (unary a) := by
  simp [step, adjacentTwos, afterTwoTwos, State.sum, UnaryFour.advance, Nat.add_assoc]

private theorem after_step (a : Nat) :
    step (afterTwoTwos a) = ⟨2, a, unary a⟩ := by
  simp [step, afterTwoTwos, State.sum, UnaryFour.advance, Nat.add_comm]

private theorem separated_step (a : Nat) :
    step (separatedTwos a) = ⟨a, 2, unary a⟩ := by
  change State.mk a 2 (gpf (2 + a + 2)) = State.mk a 2 (gpf (a + 4))
  rw [show 2 + a + 2 = a + 4 by omega]

private theorem first_step (a b : Nat) :
    step ⟨2, a, b⟩ = ⟨a, b, gpf (a + b + 2)⟩ := by
  simp [step, State.sum, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem middle_step (a b : Nat) :
    step ⟨a, 2, b⟩ = ⟨2, b, gpf (a + b + 2)⟩ := by
  simp [step, State.sum, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem last_step (a b : Nat) :
    step ⟨a, b, 2⟩ = ⟨b, 2, gpf (a + b + 2)⟩ := rfl

private theorem pair_output_prime {a b : Nat} (ha : Prime a) :
    Prime (gpf (a + b + 2)) := by
  have := ha.1
  exact (gpf_spec (by omega : 2 ≤ a + b + 2)).1

private theorem settles_first_two {a b : Nat} (ha : Prime a)
    (hoa : a % 2 = 1) (hob : b % 2 = 1)
    (hreturn : Settles (adjacentTwos b)) : Settles ⟨2, a, b⟩ := by
  apply settles_of_step
  rw [first_step]
  rcases prime_two_or_odd (pair_output_prime (b := b) ha) with h | h
  · rw [h]
    apply settles_of_step
    rwa [last_step, h]
  · exact settles_of_odd ⟨hoa, hob, h⟩

private theorem settles_adjacent_of_next {a : Nat} (ha : Prime a) (hoa : a % 2 = 1)
    (hreturn : Settles (adjacentTwos (unary (unary a)))) : Settles (adjacentTwos a) := by
  apply settles_of_step
  rw [adjacent_step]
  apply settles_of_step
  rw [after_step]
  exact settles_first_two (unary_prime ha) (unary_odd hoa) (unary_odd (unary_odd hoa)) hreturn

private theorem settles_adjacent_of_reaches_three {a : Nat} (ha : Prime a) (hoa : a % 2 = 1)
    (n : Nat) (hn : FiniteOrbit.orbit unary a n = 3) :
    Settles (adjacentTwos a) ∧ Settles (adjacentTwos (unary a)) := by
  induction n generalizing a with
  | zero =>
    have he : a = 3 := hn
    subst a
    exact ⟨⟨3, by unfold State.Odd; decide⟩, ⟨3, by unfold State.Odd; decide⟩⟩
  | succ n ih =>
    have he : FiniteOrbit.orbit unary (unary a) n = 3 := by rwa [orbit_after_one]
    obtain ⟨h1, h2⟩ := ih (unary_prime ha) (unary_odd hoa) he
    exact ⟨settles_adjacent_of_next ha hoa h2, h1⟩

private theorem settles_separated_of_next {a : Nat} (ha : Prime a) (hoa : a % 2 = 1)
    (hadj : ∀ a, Prime a → a % 2 = 1 → Settles (adjacentTwos a))
    (hreturn : Settles (separatedTwos (unary a))) : Settles (separatedTwos a) := by
  apply settles_of_step
  rw [separated_step]
  apply settles_of_step
  rw [middle_step]
  have hp := pair_output_prime (b := unary a) ha
  rcases prime_two_or_odd hp with h | h
  · rwa [h]
  · exact settles_first_two (unary_prime ha) (unary_odd hoa) h (hadj _ hp h)

private theorem settles_separated_of_reaches_three {a : Nat} (ha : Prime a) (hoa : a % 2 = 1)
    (hadj : ∀ a, Prime a → a % 2 = 1 → Settles (adjacentTwos a))
    (n : Nat) (hn : FiniteOrbit.orbit unary a n = 3) : Settles (separatedTwos a) := by
  induction n generalizing a with
  | zero =>
    have he : a = 3 := hn
    subst a
    exact ⟨3, by unfold State.Odd; decide⟩
  | succ n ih =>
    have he : FiniteOrbit.orbit unary (unary a) n = 3 := by rwa [orbit_after_one]
    exact settles_separated_of_next ha hoa hadj (ih (unary_prime ha) (unary_odd hoa) he)

private theorem settles_middle_two {a b : Nat} (ha : Prime a) (hb : Prime b)
    (hob : b % 2 = 1)
    (hadj : ∀ a, Prime a → a % 2 = 1 → Settles (adjacentTwos a))
    (hsep : Settles (separatedTwos b)) : Settles ⟨a, 2, b⟩ := by
  apply settles_of_step
  rw [middle_step]
  have hp := pair_output_prime (b := b) ha
  rcases prime_two_or_odd hp with h | h
  · rwa [h]
  · exact settles_first_two hb hob h (hadj _ hp h)

private theorem settles_last_two {a b : Nat} (ha : Prime a) (hb : Prime b)
    (hob : b % 2 = 1)
    (hadj : ∀ a, Prime a → a % 2 = 1 → Settles (adjacentTwos a))
    (hsep : ∀ a, Prime a → a % 2 = 1 → Settles (separatedTwos a)) : Settles ⟨a, b, 2⟩ := by
  apply settles_of_step
  rw [last_step]
  have hp := pair_output_prime (b := b) ha
  rcases prime_two_or_odd hp with h | h
  · rw [h]
    exact hadj b hb hob
  · exact settles_middle_two hb hp h hadj (hsep _ hp h)

private theorem settles_of_unary
    (hUnary : ∀ a, Prime a → a % 2 = 1 → ∃ n, FiniteOrbit.orbit unary a n = 3)
    {s : State} (hs : s.Prime) : Settles s := by
  have hadj (a : Nat) (ha : Prime a) (hoa : a % 2 = 1) : Settles (adjacentTwos a) := by
    obtain ⟨n, hn⟩ := hUnary a ha hoa
    exact (settles_adjacent_of_reaches_three ha hoa n hn).1
  have hsep (a : Nat) (ha : Prime a) (hoa : a % 2 = 1) : Settles (separatedTwos a) := by
    obtain ⟨n, hn⟩ := hUnary a ha hoa
    exact settles_separated_of_reaches_three ha hoa hadj n hn
  obtain ⟨a, b, c⟩ := s
  obtain ⟨ha, hb, hc⟩ := hs
  change Prime a at ha
  change Prime b at hb
  change Prime c at hc
  rcases prime_two_or_odd ha with rfl | hoa <;>
    rcases prime_two_or_odd hb with rfl | hob <;>
    rcases prime_two_or_odd hc with rfl | hoc
  · exact ⟨3, by unfold State.Odd; decide⟩
  · apply settles_of_step
    change Settles (step (afterTwoTwos c))
    rw [after_step]
    exact settles_first_two hc hoc (unary_odd hoc) (hadj _ (unary_prime hc) (unary_odd hoc))
  · exact hsep b hb hob
  · exact settles_first_two hb hob hoc (hadj c hc hoc)
  · exact hadj a ha hoa
  · exact settles_middle_two ha hc hoc hadj (hsep c hc hoc)
  · exact settles_last_two ha hb hob hadj hsep
  · exact settles_of_odd ⟨hoa, hob, hoc⟩

/-- Every prime seed reaches an all-odd window, after which all windows are odd. -/
theorem eventually_odd {s : State} (hs : s.Prime) :
    ∃ start, ∀ n, (orbit s (start + n)).Odd := by
  obtain ⟨start, h⟩ := settles_of_unary
    (fun _ hp ho => UnaryFour.eventually_reaches_three hp ho) hs
  exact ⟨start, orbit_odd_add hs h⟩

/-- Every mathematical GPF-Tribonacci sequence contains only finitely many copies of 2. -/
theorem eventually_terms_odd {a : Nat → Nat} (ha : IsGPFSequence a) :
    ∃ start, ∀ n, start ≤ n → a n % 2 = 1 := by
  let s : State := ⟨a 0, a 1, a 2⟩
  obtain ⟨start, hs⟩ := eventually_odd (s := s) ⟨ha.1 0, ha.1 1, ha.1 2⟩
  refine ⟨start, fun n hn => ?_⟩
  have h := hs (n - start)
  change (orbit s (start + (n - start))).Odd at h
  rw [show start + (n - start) = n by omega, orbit_of_isGPFSequence ha] at h
  exact h.1

/-- Periodicity for all odd seeds is equivalent to the original problem. -/
theorem problem10_iff_odd_prime_seeds :
    Problem10 ↔
      ∀ s : State, s.Prime → s.Odd → FiniteOrbit.EventuallyPeriodic (term s) := by
  constructor
  · intro h s hp _
    exact h _ (term_isGPFSequence hp)
  · intro h a ha
    obtain ⟨start, hodd⟩ := eventually_terms_odd ha
    let tail (n : Nat) := a (start + n)
    have htail : IsGPFSequence tail := by
      refine ⟨fun n => ha.1 (start + n), fun n => ?_⟩
      simpa only [tail, Nat.add_assoc] using ha.2 (start + n)
    let s : State := ⟨tail 0, tail 1, tail 2⟩
    have hsOdd : s.Odd :=
      ⟨hodd start (by omega), hodd (start + 1) (by omega), hodd (start + 2) (by omega)⟩
    have hterm : term s = tail := funext fun n => congrArg State.a (orbit_of_isGPFSequence htail n)
    obtain ⟨i, p, hp, hPeriod⟩ := h s ⟨htail.1 0, htail.1 1, htail.1 2⟩ hsOdd
    rw [hterm] at hPeriod
    exact ⟨start + i, p, hp, fun n => by simpa only [tail, Nat.add_assoc] using hPeriod n⟩

/-- In particular, every state on a positive-period cycle consists of odd primes. -/
theorem odd_of_periodic_state {s : State} (hs : s.Prime) {period : Nat}
    (hpos : 0 < period) (hreturn : orbit s period = s) : s.Odd := by
  have hrepeated : ∀ k, orbit s (k * period) = s := by
    intro k
    induction k with
    | zero =>
      rw [Nat.zero_mul]
      rfl
    | succ k ih =>
      rw [Nat.succ_mul, Nat.add_comm]
      have h := FiniteOrbit.repeat_implies_period step s (i := 0) hreturn (k * period)
      rw [Nat.zero_add] at h
      exact h.trans ih
  obtain ⟨start, hodd⟩ := eventually_odd hs
  have hle : start ≤ start * period := Nat.le_mul_of_pos_right start hpos
  have h := hodd (start * period - start)
  rwa [show start + (start * period - start) = start * period by omega, hrepeated start] at h

#print axioms eventually_terms_odd
#print axioms problem10_iff_odd_prime_seeds
#print axioms odd_of_periodic_state

end GPFTribonacci
