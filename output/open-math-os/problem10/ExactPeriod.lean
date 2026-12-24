import QuotientPeriod

/-!
Exact periods of the quotient word.  Once the modular argument has supplied a
period k*d, the two positive solutions a(n) and a(n+d) of the same recurrence
are proportional.  This maximum principle uses only natural number arithmetic.
-/

namespace GPFTribonacci.QuotientPeriod

private theorem fraction_trans {a b c d e f : Nat} (hd : 0 < d)
    (h : a*d ≤ c*b) (g : c*f ≤ e*d) : a*f ≤ e*b := by
  apply Nat.le_of_mul_le_mul_left _ hd
  calc
    _ = a*d*f := by ac_rfl
    _ ≤ c*b*f := Nat.mul_le_mul_right _ h
    _ = c*f*b := by ac_rfl
    _ ≤ e*d*b := Nat.mul_le_mul_right _ g
    _ = _ := by ac_rfl

private theorem peak (x y : Nat → Nat) (hx : ∀ i, 0 < x i) (n : Nat) :
    ∃ j, ∀ i ≤ n, y i * x j ≤ y j * x i := by
  induction n with
  | zero => exact ⟨0, fun i hi => by simp [show i = 0 by omega]⟩
  | succ n ih =>
    obtain ⟨j,hj⟩ := ih
    rcases Nat.le_total (y (n+1) * x j) (y j * x (n+1)) with lt | ge
    · refine ⟨j, fun i hi => ?_⟩
      by_cases e : i = n+1
      · exact e.symm ▸ lt
      exact hj i (by omega)
    · refine ⟨n+1, fun i hi => ?_⟩
      by_cases e : i = n+1
      · simp [e]
      exact fraction_trans (hx j) (hj i (by omega)) ge

private theorem proportional (x y q : Nat → Nat) (hx : ∀ i, 0 < x i)
    (rx : ∀ i, q i * x (i+3) = x i + x (i+1) + x (i+2))
    (ry : ∀ i, q i * y (i+3) = y i + y (i+1) + y (i+2))
    (p : Nat) (hp : 0 < p) (px : ∀ i, x (i+p) = x i) (py : ∀ i, y (i+p) = y i) :
    ∃ j, ∀ i, y i * x j = y j * x i := by
  obtain ⟨j,hj⟩ := peak x y hx p
  have bound (i : Nat) : y i * x j ≤ y j * x i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases h : i ≤ p
      · exact hj i h
      have g := ih (i-p) (by omega)
      rw [← px (i-p), ← py (i-p), show i-p+p = i by omega] at g
      exact g
  let eq := fun i => y i * x j = y j * x i
  have pred (i : Nat) (h : eq (i+3)) : eq (i+2) := by
    have m := congrArg (fun r => q i * r) h
    dsimp only [eq] at m ⊢
    rw [← Nat.mul_assoc, ry, Nat.mul_left_comm, rx] at m
    simp only [Nat.add_mul, Nat.mul_add] at m
    have b0 := bound i
    have b1 := bound (i+1)
    have b2 := bound (i+2)
    omega
  have back (l i : Nat) (hi : i ≥ 2) (h : eq (i+l)) : eq i := by
    induction l with
    | zero => exact h
    | succ l ih =>
      apply ih
      have g := pred (i+l-2) (by rw [show i+l-2+3 = i+l.succ by omega]; exact h)
      rwa [show i+l-2+2 = i+l by omega] at g
  have addP (i k : Nat) : eq (i+k*p) ↔ eq i := by
    induction k with
    | zero => simp
    | succ k ih =>
      unfold eq at *
      rw [Nat.succ_mul, ← Nat.add_assoc, px, py]
      exact ih
  refine ⟨j, fun i => (addP i 2).mp ?_⟩
  let t := i+2*p
  have ht : t ≤ j+t*p := Nat.le_trans (Nat.le_mul_of_pos_right t hp) (Nat.le_add_left _ _)
  apply back (j+t*p-t) t (by unfold t; omega)
  rw [show t+(j+t*p-t) = j+t*p by omega]
  exact (addP j t).mpr rfl

private theorem same_shift (x : Nat → Nat) (hx : ∀ i, 0 < x i)
    {d k : Nat} (hk : 0 < k) (ret : x (k*d) = x 0) {j : Nat}
    (he : ∀ i, x (i+d) * x j = x (j+d) * x i) : ∀ i, x (i+d) = x i := by
  rcases Nat.lt_trichotomy (x (j+d)) (x j) with smaller | same | larger
  · have drop (i : Nat) : x (i+d) < x i := by
      apply Nat.lt_of_mul_lt_mul_left (a := x j)
      rw [Nat.mul_comm (x j) (x (i+d)), he]
      exact Nat.mul_lt_mul_of_pos_right smaller (hx i)
    have dec (r : Nat) : x (r*d) + r ≤ x 0 := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.succ_mul]
        have := drop (r*d)
        omega
    have := dec k
    omega
  · intro i
    apply Nat.mul_right_cancel (hx j)
    rw [he, same, Nat.mul_comm]
  · have rise (i : Nat) : x i < x (i+d) := by
      apply Nat.lt_of_mul_lt_mul_left (a := x j)
      rw [Nat.mul_comm (x j) (x (i+d)), he]
      exact Nat.mul_lt_mul_of_pos_right larger (hx i)
    have inc (r : Nat) : x 0 + r ≤ x (r*d) := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.succ_mul]
        have := rise (r*d)
        omega
    have := inc k
    omega

/-- Periodic *integer* quotients give exactly the same admissible periods
and starting indices as the terms, including nonminimal periods. -/
theorem periodFrom_iff_exact_quotient {s : State} (hp : s.Prime) (N d : Nat) :
    PeriodFrom s N d ↔ 0 < d ∧ ∀ n, quotient s (N+d+n) = quotient s (N+n) := by
  constructor
  · intro h
    obtain ⟨hd, e⟩ := (periodFrom_iff_repeat ..).mp h
    refine ⟨hd, fun n => ?_⟩
    have shift := FiniteOrbit.repeat_implies_period step s e
    unfold quotient
    rw [show orbit s (N+d+n) = orbit s (N+n) from shift n,
        show term s (N+d+n+3) = term s (N+n+3) from congrArg State.a (shift (n+3))]
  rintro ⟨hd, hq⟩
  obtain ⟨k, hk, _, h⟩ := periodFrom_of_quotient_product hp (N := N) hd
    (fun n => congrArg (fun a => a % modulus s N) (hq n))
  let x := fun i => term s (N+i)
  let q := fun i => quotient s (N+i)
  have pos (i : Nat) : 0 < x i := Nat.lt_of_lt_of_le (by decide)
    ((term_isGPFSequence hp).1 (N+i)).1
  have px (i : Nat) : x (i+k*d) = x i := by
    unfold x
    rw [← Nat.add_assoc, h.2 (N+i) (by omega)]
  have recX (i : Nat) : q i * x (i+3) = x i + x (i+1) + x (i+2) := by
    unfold q x
    simp only [← Nat.add_assoc]
    exact quotient_mul hp (N+i)
  have recY (i : Nat) : q i * x (i+3+d) = x (i+d) + x (i+1+d) + x (i+2+d) := by
    have shift : q i = q (i+d) := by
      unfold q
      rw [show N+(i+d) = N+d+i by omega, hq]
    rw [shift, show i+3+d = i+d+3 by omega, show i+1+d = i+d+1 by omega,
        show i+2+d = i+d+2 by omega]
    exact recX (i+d)
  obtain ⟨j, prop⟩ := proportional x (fun i => x (i+d)) q pos recX recY
    (k*d) h.1 px (fun i => by rw [show i+k*d+d = i+d+k*d by omega, px])
  have same := same_shift x pos hk (by simpa using px 0) prop
  refine ⟨hd, fun n hn => ?_⟩
  simpa only [x, ← Nat.add_assoc, Nat.add_sub_of_le hn] using same (n-N)

#print axioms periodFrom_iff_exact_quotient

end GPFTribonacci.QuotientPeriod
