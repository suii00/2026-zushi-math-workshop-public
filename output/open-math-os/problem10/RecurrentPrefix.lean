import QuotientPeriod

/-!
Recurrence of every initial word of the quotient residues suffices for
pure periodicity of the prime terms from that same index. The positive
shift may depend on the length and may exceed the length.

Let A_k consist of the states at positive occurrences of the prefix of
length k. These finite sets decrease, hence stabilize at some A. Fix one
such occurrence at shift b after stabilization. Every x in A occurs at
some t matching at least b+k symbols, so the state at t+b also lies in A.
Reading the first b symbols backwards sends the latter state to x.
Thus this backwards operation covers A and cannot also send any state
of A outside A. It sends the state at b to the initial state, giving
the required return.
-/

namespace GPFTribonacci.QuotientPeriod

/-- A finite decreasing family eventually contains only permanent members. -/
private theorem stabilize {α : Type} (xs : List α) (P : Nat → α → Prop)
    (down : ∀ i j x, i ≤ j → P j x → P i x) :
    ∃ k, ∀ x ∈ xs, P k x → ∀ n, P n x := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons y ys ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases hy : ∀ n, P n y
    · refine ⟨k, fun x hx h => ?_⟩
      rcases List.mem_cons.mp hx with rfl | ht
      · exact hy
      · exact hk x ht h
    · obtain ⟨l, hl⟩ := Classical.not_forall.mp hy
      refine ⟨max k l, fun x hx h => ?_⟩
      rcases List.mem_cons.mp hx with rfl | ht
      · exact False.elim (hl (down _ _ _ (Nat.le_max_right k l) h))
      · exact hk x ht (down _ _ _ (Nat.le_max_left k l) h)

/-- Regard R x y as saying that y maps back to x. If all elements of a
finite set A have preimages in A, then the image of A is contained in A.
The map need only be defined on the pairs used in the argument. -/
private theorem closed {α : Type} [DecidableEq α] (R : α → α → Prop)
    (unique : ∀ x y z, R x z → R y z → x = y)
    (n : Nat) (xs : List α) (size : xs.length ≤ n)
    (A : α → Prop) (cover : ∀ x, A x → x ∈ xs)
    (onto : ∀ x, A x → ∃ y, A y ∧ R x y)
    (x y : α) (hy : A y) (hxy : R x y) : A x := by
  induction n generalizing xs A x y with
  | zero =>
    have := List.length_pos_of_mem (cover y hy)
    omega
  | succ n ih =>
    apply Classical.byContradiction
    intro outside
    have lift (z : α) (hz : A z) : ∃ w, (A w ∧ w ≠ y) ∧ R z w := by
      obtain ⟨w, hw, hzw⟩ := onto z hz
      refine ⟨w, ⟨hw, ?_⟩, hzw⟩
      intro heq
      subst w
      exact outside (unique z x y hzw hxy ▸ hz)
    obtain ⟨w, hw, hyw⟩ := lift y hy
    have shorter : (xs.erase y).length ≤ n := by
      rw [List.length_erase_of_mem (cover y hy)]
      omega
    have bad := ih (xs.erase y) shorter (fun z => A z ∧ z ≠ y)
      (fun z hz => (List.mem_erase_of_ne hz.2).mpr (cover z hz.1))
      (fun z hz => lift z hz.1) y w hw hyw
    exact bad.2 rfl

/-- A finite state sequence with a unique previous state given the current
symbol and the next state inherits a return from its recurrent symbols. -/
private theorem finite_return {α β : Type} [DecidableEq α]
    (X : Nat → α) (q : Nat → β) (xs : List α) (cover : ∀ i, X i ∈ xs)
    (back : ∀ i j, q i = q j → X (i + 1) = X (j + 1) → X i = X j)
    (recurs : ∀ k, ∃ t, 0 < t ∧ ∀ i, i < k → q (t + i) = q i) :
    ∃ t, 0 < t ∧ X t = X 0 := by
  let P : Nat → α → Prop := fun k x =>
    ∃ t, 0 < t ∧ X t = x ∧ ∀ i, i < k → q (t + i) = q i
  have down (k l : Nat) (x : α) (hkl : k ≤ l) (h : P l x) : P k x := by
    obtain ⟨t, ht, he, hq⟩ := h
    exact ⟨t, ht, he, fun i hi => hq i (Nat.lt_of_lt_of_le hi hkl)⟩
  obtain ⟨k, stable⟩ := stabilize xs P down
  have cov (x : α) (hx : P k x) : x ∈ xs := by
    obtain ⟨t, _, rfl, _⟩ := hx
    exact cover t
  obtain ⟨b, hb, matchB⟩ := recurs k
  let R : α → α → Prop := fun x y =>
    ∃ t, X t = x ∧ X (t + b) = y ∧ ∀ i, i < b → q (t + i) = q i
  have unique (x y z : α) (hx : R x z) (hy : R y z) : x = y := by
    obtain ⟨u, rfl, hu, hqu⟩ := hx
    obtain ⟨v, rfl, hv, hqv⟩ := hy
    have pull (i : Nat) (hi : i ≤ b) (e : X (u + i) = X (v + i)) : X u = X v := by
      induction i with
      | zero => exact e
      | succ i ih =>
        exact ih (by omega) (back _ _ ((hqu i hi).trans (hqv i hi).symm) e)
    exact pull b (Nat.le_refl _) (hu.trans hv.symm)
  have onto (x : α) (hx : P k x) : ∃ y, P k y ∧ R x y := by
    obtain ⟨t, ht, he, hq⟩ := stable x (cov x hx) hx (b + k)
    refine ⟨X (t + b), ⟨t + b, by omega, rfl, ?_⟩, t, he, rfl, fun i hi => hq i (by omega)⟩
    intro i hi
    rw [Nat.add_assoc, hq (b + i) (by omega), matchB i hi]
  have first : R (X 0) (X b) := ⟨0, rfl, by simp, fun _ _ => by simp⟩
  have h := closed R unique xs.length xs (Nat.le_refl _) (P k) cov onto
    (X 0) (X b) ⟨b, hb, rfl, matchB⟩ first
  obtain ⟨t, ht, he, _⟩ := h
  exact ⟨t, ht, he⟩

private def reduceState (m : Nat) (x : State) : State :=
  ⟨x.a % m, x.b % m, x.c % m⟩

private theorem cancel_sum {a b c d m : Nat}
    (hs : (a + b) % m = (c + d) % m) (hb : b % m = d % m) :
    a % m = c % m := by
  have e : (a + b % m) % m = (c + b % m) % m := by
    rw [Nat.add_mod_mod, hs, hb, Nat.add_mod_mod]
  obtain ⟨u, v, huv⟩ := Nat.mod_eq_mod_iff.mp e
  exact Nat.mod_eq_mod_iff.mpr ⟨u, v, by omega⟩

/-- Recover the first coordinate modulo m by cancelling the second and
third coordinates from q_n p_{n+3} = p_n + p_{n+1} + p_{n+2}. -/
private theorem recover {s : State} (hp : s.Prime) {m i j : Nat}
    (hq : quotient s i % m = quotient s j % m)
    (h : reduceState m (orbit s (i + 1)) = reduceState m (orbit s (j + 1))) :
    reduceState m (orbit s i) = reduceState m (orbit s j) := by
  obtain ⟨hb, hc, hd⟩ := State.mk.inj h
  change (orbit s i).b % m = (orbit s j).b % m at hb
  change (orbit s i).c % m = (orbit s j).c % m at hc
  change term s (i + 3) % m = term s (j + 3) % m at hd
  have hs : (orbit s i).sum % m = (orbit s j).sum % m := by
    rw [← quotient_mul hp i, ← quotient_mul hp j, Nat.mul_mod (quotient s i),
      Nat.mul_mod (quotient s j), hq, hd]
  unfold State.sum at hs
  exact (State.mk.injEq ..).mpr ⟨cancel_sum (cancel_sum hs hc) hb, hb, hc⟩

private theorem lift_prime {p q m : Nat} (hp : Prime p) (hq : Prime q)
    (hd : p ∣ m) (h : p % m = q % m) : p = q := by
  have e : q % p = 0 := by
    rw [← Nat.mod_mod_of_dvd q hd, ← h, Nat.mod_mod_of_dvd _ hd, Nat.mod_self]
  exact (hq.2 p (Nat.dvd_of_mod_eq_zero e)).resolve_left (by have := hp.1; omega)

/-- At N every finite prefix of the quotient word modulo m reappears
at some strictly positive shift. No bound on the shift is required. -/
def RecurrentPrefix (s : State) (N m : Nat) : Prop :=
  ∀ k, ∃ t, 0 < t ∧ ∀ i, i < k →
    quotient s (N + t + i) % m = quotient s (N + i) % m

theorem periodFrom_of_recurrentPrefix_mod {s : State} (hp : s.Prime) {N m : Nat}
    (hm : 0 < m)
    (ha : (orbit s N).a ∣ m) (hb : (orbit s N).b ∣ m) (hc : (orbit s N).c ∣ m)
    (h : RecurrentPrefix s N m) : ∃ t, PeriodFrom s N t := by
  let X (i : Nat) := reduceState m (orbit s (N + i))
  let q (i : Nat) := quotient s (N + i) % m
  let xs : List State := (List.range m).flatMap fun a =>
    (List.range m).flatMap fun b => (List.range m).map fun c => ⟨a, b, c⟩
  have cov (i : Nat) : X i ∈ xs := by
    simp only [xs, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨_, Nat.mod_lt (orbit s (N + i)).a hm, _, Nat.mod_lt (orbit s (N + i)).b hm,
      _, Nat.mod_lt (orbit s (N + i)).c hm, rfl⟩
  have recurrence (k : Nat) : ∃ t, 0 < t ∧ ∀ i, i < k → q (t + i) = q i := by
    obtain ⟨t, ht, he⟩ := h k
    exact ⟨t, ht, fun i hi => by simpa only [q, Nat.add_assoc] using he i hi⟩
  obtain ⟨t, ht, e⟩ := finite_return X q xs cov
    (fun i j hq he => recover (i := N + i) (j := N + j) (m := m) hp hq he) recurrence
  obtain ⟨ea, eb, ec⟩ := State.mk.inj e.symm
  obtain ⟨pa, pb, pc⟩ := orbit_prime hp N
  obtain ⟨qa, qb, qc⟩ := orbit_prime hp (N + t)
  refine ⟨t, (periodFrom_iff_repeat ..).mpr ⟨ht, ?_⟩⟩
  exact ((State.mk.injEq ..).mpr ⟨lift_prime pa qa ha ea, lift_prime pb qb hb eb,
    lift_prime pc qc hc ec⟩).symm

/-- At any chosen index N, coincidence of arbitrarily long prefixes at
positive shifts is equivalent to a single period valid from N. -/
theorem periodFrom_iff_recurrentPrefix {s : State} (hp : s.Prime) (N : Nat) :
    (∃ t, PeriodFrom s N t) ↔ RecurrentPrefix s N (modulus s N) := by
  constructor
  · rintro ⟨t, h⟩ k
    obtain ⟨ht, he⟩ := (periodFrom_iff_repeat ..).mp h
    refine ⟨t, ht, fun i _ => ?_⟩
    have shift := FiniteOrbit.repeat_implies_period step s he
    unfold quotient
    rw [show orbit s (N + t + i) = orbit s (N + i) from shift i,
      show term s (N + t + i + 3) = term s (N + i + 3) from congrArg State.a (shift (i + 3))]
  · obtain ⟨pa, pb, pc⟩ := orbit_prime hp N
    have hm : 0 < modulus s N := Nat.mul_pos (Nat.mul_pos
      (Nat.lt_of_lt_of_le (by decide) pa.1) (Nat.lt_of_lt_of_le (by decide) pb.1))
      (Nat.lt_of_lt_of_le (by decide) pc.1)
    exact periodFrom_of_recurrentPrefix_mod hp hm
      (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
      (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
      (Nat.dvd_mul_left _ _)

theorem pure_period_of_recurrentPrefix {s : State} (hp : s.Prime)
    (h : RecurrentPrefix s 0 (s.a * s.b * s.c)) : ∃ t, PeriodFrom s 0 t :=
  (periodFrom_iff_recurrentPrefix hp 0).mpr h

theorem problem10_iff_recurrentPrefix :
    Problem10 ↔ ∀ s : State, s.Prime → ∃ N, RecurrentPrefix s N (modulus s N) := by
  constructor
  · intro h s hp
    obtain ⟨N, t, hperiod⟩ := (eventuallyPeriodic_iff_periodFrom s).mp
      (h _ (term_isGPFSequence hp))
    exact ⟨N, (periodFrom_iff_recurrentPrefix hp N).mp ⟨t, hperiod⟩⟩
  · intro h
    apply problem10_iff_every_orbit_bounded.mpr
    intro s hp
    obtain ⟨N, hn⟩ := h s hp
    exact (eventuallyPeriodic_iff_bounded s).mp ((eventuallyPeriodic_iff_periodFrom s).mpr
      ⟨N, (periodFrom_iff_recurrentPrefix hp N).mpr hn⟩)

#print axioms periodFrom_of_recurrentPrefix_mod
#print axioms periodFrom_iff_recurrentPrefix
#print axioms pure_period_of_recurrentPrefix
#print axioms problem10_iff_recurrentPrefix

end GPFTribonacci.QuotientPeriod
