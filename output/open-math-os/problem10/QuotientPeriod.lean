import GPFTribonacci

/-!
For a prime GPF-Tribonacci orbit, eventual periodicity of the cofactors
is equivalent to eventual periodicity of the terms. Even periodicity of
the cofactors modulo a common multiple of the three starting primes
suffices, provided the modulus is chosen at the start of that period.
Only the first m^3 blocks are needed for modulus m. In particular a
repeated three-step quotient pattern (1,u,v) must end before that bound.

The linear recurrence need not be reversible over the natural numbers.
We only propagate congruences backwards along two actual orbit segments.
-/

namespace GPFTribonacci.QuotientPeriod

/-- The cofactor left after removing the next prime from the window sum. -/
def quotient (s : State) (n : Nat) : Nat :=
  (orbit s n).sum / term s (n + 3)

theorem quotient_mul {s : State} (hp : s.Prime) (n : Nat) :
    quotient s n * term s (n + 3) = (orbit s n).sum :=
  Nat.div_mul_cancel ((term_isGPFSequence hp).2 n).2.1

private def residues (m : Nat) (x : State) : State :=
  ⟨x.a % m, x.b % m, x.c % m⟩

private theorem cancel_mod {a b c d m : Nat}
    (h : (a + b) % m = (c + d) % m) (hb : b % m = d % m) :
    a % m = c % m := by
  have e : (a + b % m) % m = (c + b % m) % m := by
    rw [Nat.add_mod_mod, h, hb, Nat.add_mod_mod]
  obtain ⟨u, v, huv⟩ := Nat.mod_eq_mod_iff.mp e
  exact Nat.mod_eq_mod_iff.mpr ⟨u, v, by omega⟩

/-- Since p(n) has coefficient one, no division modulo m is needed. -/
private theorem previous {s : State} (hp : s.Prime) {m i j : Nat}
    (hq : quotient s i % m = quotient s j % m)
    (h : residues m (orbit s (i + 1)) = residues m (orbit s (j + 1))) :
    residues m (orbit s i) = residues m (orbit s j) := by
  obtain ⟨hb, hc, hd⟩ := State.mk.inj h
  change (orbit s i).b % m = (orbit s j).b % m at hb
  change (orbit s i).c % m = (orbit s j).c % m at hc
  change term s (i + 3) % m = term s (j + 3) % m at hd
  have hsum : (orbit s i).sum % m = (orbit s j).sum % m := by
    rw [← quotient_mul hp i, ← quotient_mul hp j, Nat.mul_mod (quotient s i),
      Nat.mul_mod (quotient s j), hq, hd]
  unfold State.sum at hsum
  have ha := cancel_mod (cancel_mod hsum hc) hb
  exact (State.mk.injEq ..).mpr ⟨ha, hb, hc⟩

private def box (m : Nat) : List State :=
  (List.range m).flatMap fun a =>
    (List.range m).flatMap fun b =>
      (List.range m).map fun c => ⟨a, b, c⟩

private theorem sum_constant (xs : List Nat) (n : Nat) :
    (xs.map (fun _ => n)).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

/-- Pigeonhole for any sequence, without assuming a forward map on residues. -/
private theorem collision (f : Nat → State) {m : Nat} (hm : 0 < m) :
    ∃ i j, i < j ∧ j ≤ m ^ 3 ∧ residues m (f i) = residues m (f j) := by
  let samples := List.ofFn (fun i : Fin (m ^ 3 + 1) => residues m (f i.val))
  have len : samples.length = m ^ 3 + 1 := by simp [samples]
  have size : (box m).length = m ^ 3 := by
    simp [box, sum_constant, Nat.pow_succ, Nat.mul_assoc]
  have covered : samples ⊆ box m := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    simp only [box, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨_, Nat.mod_lt (f i.val).a hm, _, Nat.mod_lt (f i.val).b hm,
      _, Nat.mod_lt (f i.val).c hm, rfl⟩
  apply Classical.byContradiction
  intro no
  have distinct : samples.Nodup := by
    refine List.nodup_iff_eq_of_getElem_eq.mpr ?_
    intro i j hi hj e
    have he : residues m (f i) = residues m (f j) := by
      simpa only [samples, List.getElem_ofFn] using e
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact False.elim (no ⟨i, j, lt, by omega, he⟩)
    · exact eq
    · exact False.elim (no ⟨j, i, gt, by omega, he.symm⟩)
  have := distinct.length_le_of_subset covered
  omega

private theorem prime_eq {p q m : Nat} (hp : Prime p) (hq : Prime q)
    (hd : p ∣ m) (h : p % m = q % m) : p = q := by
  have e : q % p = 0 := by
    rw [← Nat.mod_mod_of_dvd q hd, ← h, Nat.mod_mod_of_dvd _ hd, Nat.mod_self]
  exact (hq.2 p (Nat.dvd_of_mod_eq_zero e)).resolve_left (by have := hp.1; omega)

/-- Pull a collision of sampled states back to the first block. -/
private theorem return_mod {s : State} (hp : s.Prime) {N d m : Nat} (hm : 0 < m)
    (hq : ∀ n, d + n < m ^ 3 * d →
      quotient s (N + d + n) % m = quotient s (N + n) % m) :
    ∃ k, 0 < k ∧ k ≤ m ^ 3 ∧ residues m (orbit s N) = residues m (orbit s (N + k * d)) := by
  have shift (k n : Nat) (hlt : k * d + n < m ^ 3 * d) :
      quotient s (N + k * d + n) % m = quotient s (N + n) % m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul] at hlt ⊢
      rw [show N + (k * d + d) + n = N + d + (k * d + n) by omega,
        hq _ (by omega), ← Nat.add_assoc]
      exact ih (by omega)
  obtain ⟨i, j, hij, bound, e⟩ := collision (fun t => orbit s (N + t * d)) hm
  let k := j - i
  have hk : 0 < k := by omega
  have hj : j * d = k * d + i * d := by rw [← Nat.add_mul, show k + i = j by omega]
  have back (n : Nat) (hle : k * d + n ≤ m ^ 3 * d) :
      residues m (orbit s (N + n)) = residues m (orbit s (N + k * d + n)) →
        residues m (orbit s N) = residues m (orbit s (N + k * d)) := by
    induction n with
    | zero => exact fun h => h
    | succ n ih => exact fun h => ih (by omega) (previous hp (shift k n (by omega)).symm h)
  exact ⟨k, hk, by omega, back (i * d) (by rw [← hj]; exact Nat.mul_le_mul_right d bound)
    (by simpa only [hj, Nat.add_assoc] using e)⟩

/-- If the first m^3 blocks of d quotient residues from N are identical,
the terms have period k*d from the same N. The modulus must cover all
three primes at N. There is no assumption on later quotient values. -/
theorem periodFrom_of_finite_quotient_mod {s : State} (hp : s.Prime) {N d m : Nat}
    (hd : 0 < d) (hm : 0 < m)
    (ha : (orbit s N).a ∣ m) (hb : (orbit s N).b ∣ m) (hc : (orbit s N).c ∣ m)
    (hq : ∀ n, d + n < m ^ 3 * d →
      quotient s (N + d + n) % m = quotient s (N + n) % m) :
    ∃ k, 0 < k ∧ k ≤ m ^ 3 ∧ PeriodFrom s N (k * d) := by
  obtain ⟨k, hk, bound, start⟩ := return_mod hp hm hq
  obtain ⟨ea, eb, ec⟩ := State.mk.inj start
  obtain ⟨pa, pb, pc⟩ := orbit_prime hp N
  obtain ⟨qa, qb, qc⟩ := orbit_prime hp (N + k * d)
  refine ⟨k, hk, bound, (periodFrom_iff_repeat ..).mpr ⟨Nat.mul_pos hk hd, ?_⟩⟩
  exact ((State.mk.injEq ..).mpr ⟨prime_eq pa qa ha ea, prime_eq pb qb hb eb,
    prime_eq pc qc hc ec⟩).symm

theorem periodFrom_of_quotient_mod {s : State} (hp : s.Prime) {N d m : Nat}
    (hd : 0 < d) (hm : 0 < m)
    (ha : (orbit s N).a ∣ m) (hb : (orbit s N).b ∣ m) (hc : (orbit s N).c ∣ m)
    (hq : ∀ n, quotient s (N + d + n) % m = quotient s (N + n) % m) :
    ∃ k, 0 < k ∧ k ≤ m ^ 3 ∧ PeriodFrom s N (k * d) :=
  periodFrom_of_finite_quotient_mod hp hd hm ha hb hc (fun n _ => hq n)

/-- The product is always an admissible modulus, even with repeated primes. -/
def modulus (s : State) (N : Nat) : Nat :=
  (orbit s N).a * (orbit s N).b * (orbit s N).c

theorem periodFrom_of_finite_quotient_product {s : State} (hp : s.Prime) {N d : Nat}
    (hd : 0 < d)
    (hq : ∀ n, d + n < modulus s N ^ 3 * d →
      quotient s (N + d + n) % modulus s N = quotient s (N + n) % modulus s N) :
    ∃ k, 0 < k ∧ k ≤ modulus s N ^ 3 ∧ PeriodFrom s N (k * d) := by
  obtain ⟨pa, pb, pc⟩ := orbit_prime hp N
  have hm : 0 < modulus s N := Nat.mul_pos (Nat.mul_pos
    (Nat.lt_of_lt_of_le (by decide) pa.1) (Nat.lt_of_lt_of_le (by decide) pb.1))
    (Nat.lt_of_lt_of_le (by decide) pc.1)
  exact periodFrom_of_finite_quotient_mod hp hd hm
    (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
    (Nat.dvd_mul_left _ _) hq

theorem periodFrom_of_quotient_product {s : State} (hp : s.Prime) {N d : Nat}
    (hd : 0 < d)
    (hq : ∀ n, quotient s (N + d + n) % modulus s N = quotient s (N + n) % modulus s N) :
    ∃ k, 0 < k ∧ k ≤ modulus s N ^ 3 ∧ PeriodFrom s N (k * d) :=
  periodFrom_of_finite_quotient_product hp hd (fun n _ => hq n)

theorem eventuallyPeriodic_iff_quotient {s : State} (hp : s.Prime) :
    FiniteOrbit.EventuallyPeriodic (term s) ↔ FiniteOrbit.EventuallyPeriodic (quotient s) := by
  constructor
  · intro h
    obtain ⟨N, d, hperiod⟩ := (eventuallyPeriodic_iff_periodFrom s).mp h
    obtain ⟨hd, he⟩ := (periodFrom_iff_repeat ..).mp hperiod
    refine ⟨N, d, hd, fun n => ?_⟩
    have shift := FiniteOrbit.repeat_implies_period step s he
    unfold quotient
    rw [show orbit s (N + d + n) = orbit s (N + n) from shift n,
      show term s (N + d + n + 3) = term s (N + n + 3) from congrArg State.a (shift (n + 3))]
  · rintro ⟨N, d, hd, hq⟩
    obtain ⟨k, _, _, h⟩ := periodFrom_of_quotient_product hp (N := N) hd
      (fun n => congrArg (fun a => a % modulus s N) (hq n))
    exact (eventuallyPeriodic_iff_periodFrom s).mpr ⟨N, k * d, h⟩

/-- The start index chooses both the modulus and the start of the periodic
tail. Eventual periodicity modulo a fixed, unrelated integer is not assumed
to suffice. -/
theorem problem10_iff_quotient_mod :
    Problem10 ↔ ∀ s : State, s.Prime → ∃ N d, 0 < d ∧
      ∀ n, quotient s (N + d + n) % modulus s N = quotient s (N + n) % modulus s N := by
  constructor
  · intro h s hp
    obtain ⟨N, d, hd, hq⟩ := (eventuallyPeriodic_iff_quotient hp).mp
      (h _ (term_isGPFSequence hp))
    exact ⟨N, d, hd, fun n => congrArg (fun a => a % modulus s N) (hq n)⟩
  · intro h
    apply problem10_iff_every_orbit_bounded.mpr
    intro s hp
    obtain ⟨N, d, hd, hq⟩ := h s hp
    obtain ⟨k, _, _, hperiod⟩ := periodFrom_of_quotient_product hp hd hq
    exact (eventuallyPeriodic_iff_bounded s).mp
      ((eventuallyPeriodic_iff_periodFrom s).mpr ⟨N, k * d, hperiod⟩)

/-- Modulo just p_N the first component must return, although the other
two need not. This suffices to rule out strictly increasing block starts. -/
theorem term_return_of_finite_quotient_mod {s : State} (hp : s.Prime) {N d : Nat}
    (hq : ∀ n, d + n < term s N ^ 3 * d →
      quotient s (N + d + n) % term s N = quotient s (N + n) % term s N) :
    ∃ k, 0 < k ∧ k ≤ term s N ^ 3 ∧ term s N = term s (N + k * d) := by
  have pa : Prime (term s N) := (orbit_prime hp N).1
  obtain ⟨k, hk, bound, start⟩ := return_mod hp (Nat.lt_of_lt_of_le (by decide) pa.1) hq
  exact ⟨k, hk, bound, prime_eq pa (orbit_prime hp (N + k * d)).1 (Nat.dvd_refl _)
    (State.mk.inj start).1⟩

/-- r consecutive quotient blocks (1,u,v) starting at index N. -/
def Blocks (s : State) (N u v r : Nat) : Prop :=
  ∀ i, i < r → quotient s (N + i * 3) = 1 ∧
    quotient s (N + i * 3 + 1) = u ∧ quotient s (N + i * 3 + 2) = v

private theorem block_growth {s : State} (hp : s.Prime) {N u v r : Nat}
    (h : Blocks s N u v r) (i : Nat) (hi : i < r) :
    term s (N + i * 3) < term s (N + (i + 1) * 3) := by
  have e := quotient_mul hp (N + i * 3)
  rw [(h i hi).1, Nat.one_mul, State.sum] at e
  rw [Nat.succ_mul, ← Nat.add_assoc, e]
  have hb := (orbit_prime hp (N + i * 3)).2.1.1
  unfold term
  omega

/-- Any valid bound for the first-coordinate return yields a run bound. -/
theorem blocks_lt_of_return {s : State} (hp : s.Prime) {N u v r : Nat}
    (h : Blocks s N u v r) {L : Nat}
    (ret : (∀ n, 3+n < L*3 → quotient s (N+3+n)%term s N = quotient s (N+n)%term s N) →
      ∃ k, 0 < k ∧ k ≤ L ∧ term s N = term s (N+k*3)) : r < L := by
  apply Classical.byContradiction
  intro hlong
  have cyclic (n : Nat) (hn : 3 + n < L * 3) :
      quotient s (N + 3 + n) = quotient s (N + n) := by
    let i := n / 3
    obtain ⟨a, b, c⟩ := h i (by omega)
    obtain ⟨a', b', c'⟩ := h (i + 1) (by omega)
    rcases (show n = i * 3 ∨ n = i * 3 + 1 ∨ n = i * 3 + 2 by omega) with e | e | e
    · rw [show N + 3 + n = N + (i + 1) * 3 by omega, a', e, a]
    · rw [show N + 3 + n = N + (i + 1) * 3 + 1 by omega, b',
        show N + n = N + i * 3 + 1 by omega, b]
    · rw [show N + 3 + n = N + (i + 1) * 3 + 2 by omega, c',
        show N + n = N + i * 3 + 2 by omega, c]
  obtain ⟨k, hk, bound, same⟩ := ret
    (fun n hn => congrArg (fun x => x % term s N) (cyclic n hn))
  have growth (i : Nat) (hi : i ≤ r) : term s N + i ≤ term s (N + i * 3) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := block_growth hp h i (by omega)
      have before := ih (by omega)
      omega
  have := growth k (by omega)
  omega

/-- A fixed pattern (1,u,v) cannot last for p_N^3 complete blocks.
The bound depends only on the first prime at the start of the run. -/
theorem blocks_lt_cube {s : State} (hp : s.Prime) {N u v r : Nat}
    (h : Blocks s N u v r) : r < term s N ^ 3 := by
  exact blocks_lt_of_return hp h (term_return_of_finite_quotient_mod hp (N := N) (d := 3))

theorem blocks135_lt_cube {s : State} (hp : s.Prime) {N r : Nat}
    (h : Blocks s N 3 5 r) : r < term s N ^ 3 :=
  blocks_lt_cube hp h

#print axioms periodFrom_of_finite_quotient_mod
#print axioms periodFrom_of_finite_quotient_product
#print axioms periodFrom_of_quotient_mod
#print axioms periodFrom_of_quotient_product
#print axioms eventuallyPeriodic_iff_quotient
#print axioms problem10_iff_quotient_mod
#print axioms term_return_of_finite_quotient_mod
#print axioms blocks_lt_cube
#print axioms blocks135_lt_cube

end GPFTribonacci.QuotientPeriod
