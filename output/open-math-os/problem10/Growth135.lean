import GPFTribonacci

/-!
A restriction on the finite construction of ZEN University Zushi Fes,
hexagon:2611.00579v1, Theorem 1.3. No analytic prime theorem is needed.
Here a is a sequence of natural numbers, indexed from zero.
-/

namespace GPFTribonacci.Growth135

/-- The first N triples of quotients are (1,3,5). -/
def Blocks (a : Nat → Nat) (N : Nat) : Prop :=
  ∀ i < N, a (3*i) + a (3*i+1) + a (3*i+2) = a (3*i+3) ∧
    a (3*i+1) + a (3*i+2) + a (3*i+3) = 3 * a (3*i+4) ∧
    a (3*i+2) + a (3*i+3) + a (3*i+4) = 5 * a (3*i+5)

/-- The absolute difference |a(3i) - 3a(3i+2)|. -/
def gap (a : Nat → Nat) (i : Nat) : Nat :=
  (a (3*i) - 3*a (3*i+2)) + (3*a (3*i+2) - a (3*i))

theorem gap_identity {a : Nat → Nat} {N : Nat} (h : Blocks a N) :
    gap a 0 = 5^N * gap a N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have prev : Blocks a n := fun i hi => h i (by omega)
    obtain ⟨hx, hy, hz⟩ := h n (by omega)
    have step : gap a n = 5 * gap a (n+1) := by
      unfold gap
      rw [Nat.mul_succ, Nat.add_assoc (3*n) 3 2, show 3 + 2 = (5 : Nat) by decide]
      omega
    rw [ih prev, step, Nat.pow_succ, Nat.mul_assoc]

private theorem nonzero {x y : Nat} (hx : Prime x) (hy : Prime y) : x ≠ 3*y := by
  intro e
  have : y ∣ x := e.symm ▸ Nat.dvd_mul_left y 3
  have := hx.2 y this
  have := hy.1
  omega

/-- In particular the size of the seed grows at least exponentially in N. -/
theorem seed_bound {a : Nat → Nat} {N : Nat} (ha : IsGPFSequence a) (h : Blocks a N) :
    5^N ≤ gap a 0 ∧ gap a 0 < 3 * max (a 0) (max (a 1) (a 2)) := by
  constructor
  · rw [gap_identity h]
    have hne := nonzero (ha.1 (3*N)) (ha.1 (3*N+2))
    have hp : 1 ≤ gap a N := by unfold gap; omega
    simpa using Nat.mul_le_mul_left (5^N) hp
  · have hx := (ha.1 0).1
    have hz := (ha.1 2).1
    simp only [gap, Nat.mul_zero, Nat.zero_add]
    omega

/-- Odd prime seeds force an extra factor of two. -/
theorem odd_seed_bound {s : State} (hp : s.Prime) (ho : s.Odd)
    {N : Nat} (h : Blocks (term s) N) :
    2 * 5^N ≤ gap (term s) 0 ∧ gap (term s) 0 < 3 * s.maxTerm := by
  refine ⟨?_, (seed_bound (term_isGPFSequence hp) h).2⟩
  have ho' : (orbit s (3*N)).Odd :=
    by simpa using orbit_odd_add hp (start := 0) ho (3*N)
  rw [state_eq_terms] at ho'
  have hx : term s (3*N) % 2 = 1 := ho'.1
  have hz : term s (3*N+2) % 2 = 1 := ho'.2.2
  have hne := nonzero ((term_isGPFSequence hp).1 (3*N))
    ((term_isGPFSequence hp).1 (3*N+2))
  have hgap : 2 ≤ gap (term s) N := by unfold gap; omega
  rw [gap_identity h, Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ hgap

#print axioms gap_identity
#print axioms seed_bound
#print axioms odd_seed_bound

end GPFTribonacci.Growth135
