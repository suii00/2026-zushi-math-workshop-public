import Lean
import FiniteOrbit

namespace GPFTribonacci

/-- The divisor characterization of ordinary prime natural numbers. -/
def Prime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

/-- Check just the possible proper divisors. -/
def primeB (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (n - 2)).all (fun d => n % d != 0)

theorem primeB_spec (n : Nat) : primeB n = true ↔ Prime n := by
  rw [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd => ?_⟩
    have hle := Nat.le_of_dvd (by omega : 0 < n) hd
    by_cases h1 : d = 1
    · exact Or.inl h1
    by_cases hn' : d = n
    · exact Or.inr hn'
    have hd0 : d ≠ 0 := by
      intro e
      subst d
      simp at hd
      omega
    have hm : d ∈ List.range' 2 (n - 2) := by
      rw [List.mem_range'_1]
      exact ⟨by omega, by omega⟩
    simpa [Nat.mod_eq_zero_of_dvd hd] using h d hm
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd => ?_⟩
    rw [List.mem_range'_1] at hd
    have hm : n % d ≠ 0 := by
      intro e
      rcases h d (Nat.dvd_of_mod_eq_zero e) with h1 | hn'
      · omega
      · omega
    simpa using hm

instance (n : Nat) : Decidable (Prime n) :=
  decidable_of_iff (primeB n = true) (primeB_spec n)

theorem prime_dvd_mul {p a b : Nat} (hp : Prime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases hp.2 (p.gcd a) (Nat.gcd_dvd_left p a) with hg | hg
  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left hg h)
  · exact Or.inl (Nat.gcd_eq_left_iff_dvd.mp hg)

private theorem exists_prime_dvd (n : Nat) (hn : 2 ≤ n) :
    ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : Prime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · obtain ⟨d, hbad⟩ := Classical.not_forall.mp
        (show ¬ ∀ d, d ∣ n → d = 1 ∨ d = n from fun h => hp ⟨hn, h⟩)
      have hd' : d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        classical
        simpa using hbad
      rcases hd' with ⟨hd, hd1, hdn⟩
      have hd0 : d ≠ 0 := by
        intro e
        subst d
        simp at hd
        omega
      have hle := Nat.le_of_dvd (by omega : 0 < n) hd
      obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

private def gpfUp (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    if n % (k + 1) == 0 && primeB (k + 1) then k + 1 else gpfUp n k

private theorem gpfUp_spec (n k : Nat) :
    (gpfUp n k = 1 ∨ (Prime (gpfUp n k) ∧ gpfUp n k ∣ n)) ∧
      ∀ p, Prime p → p ∣ n → p ≤ k → p ≤ gpfUp n k := by
  induction k with
  | zero =>
    refine ⟨Or.inl rfl, fun p hp _ hpk => ?_⟩
    have := hp.1
    omega
  | succ k ih =>
    rw [gpfUp]
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨Or.inr ⟨(primeB_spec _).mp h.2, Nat.dvd_of_mod_eq_zero h.1⟩,
        fun _ _ _ hpk => hpk⟩
    · rename_i h
      refine ⟨ih.1, fun p hp hpd hpk => ih.2 p hp hpd ?_⟩
      by_cases heq : p = k + 1
      · subst p
        exact False.elim (h (by simp [Nat.mod_eq_zero_of_dvd hpd, (primeB_spec _).mpr hp]))
      · omega

/-- Greatest prime factor, with the sentinel value 1 on inputs 0 and 1. -/
def gpf (n : Nat) : Nat := gpfUp n n

/-- Mathematical specification of the greatest prime factor. -/
def IsGPF (p n : Nat) : Prop :=
  Prime p ∧ p ∣ n ∧ ∀ q, Prime q → q ∣ n → q ≤ p

theorem gpf_spec {n : Nat} (hn : 2 ≤ n) : IsGPF (gpf n) n := by
  have h := gpfUp_spec n n
  have upper (p : Nat) (hp : Prime p) (hd : p ∣ n) : p ≤ gpf n :=
    h.2 p hp hd (Nat.le_of_dvd (by omega) hd)
  rcases h.1 with heq | ⟨hp, hd⟩
  · obtain ⟨p, hp, hd⟩ := exists_prime_dvd n hn
    have hle := upper p hp hd
    have hlo := hp.1
    rw [gpf, heq] at hle
    omega
  · exact ⟨hp, hd, upper⟩

theorem gpf_eq_iff {n p : Nat} (hn : 2 ≤ n) : gpf n = p ↔ IsGPF p n := by
  constructor
  · rintro rfl
    exact gpf_spec hn
  · intro hp
    exact Nat.le_antisymm (hp.2.2 _ (gpf_spec hn).1 (gpf_spec hn).2.1)
      ((gpf_spec hn).2.2 _ hp.1 hp.2.1)

/-- A prime output dominates all prime factors of its certified cofactor. -/
theorem gpf_eq_of_mul {p q : Nat} (hp : Prime p) (hq : 0 < q) (hle : q ≤ p) :
    gpf (q * p) = p := by
  have hlo := hp.1
  have hmul : p ≤ q * p := by
    simpa using Nat.mul_le_mul_right p (show 1 ≤ q by omega)
  apply (gpf_eq_iff (by omega)).mpr
  refine ⟨hp, Nat.dvd_mul_left p q, fun r hr hd => ?_⟩
  rcases prime_dvd_mul hr hd with hdq | hdp
  · exact Nat.le_trans (Nat.le_of_dvd hq hdq) hle
  · exact Nat.le_of_dvd (by omega) hdp

theorem prime_two_or_odd {p : Nat} (hp : Prime p) : p = 2 ∨ p % 2 = 1 := by
  by_cases h : p % 2 = 0
  · obtain he | he := hp.2 2 (Nat.dvd_of_mod_eq_zero h)
    · omega
    · exact Or.inl he.symm
  · exact Or.inr (by omega)

theorem gpf_odd_of_odd {n : Nat} (hn : 2 ≤ n) (hodd : n % 2 = 1) :
    gpf n % 2 = 1 := by
  have hs := gpf_spec hn
  rcases prime_two_or_odd hs.1 with he | ho
  · have hz : n % 2 = 0 := Nat.mod_eq_zero_of_dvd (he ▸ hs.2.1)
    omega
  · exact ho

structure State where
  a : Nat
  b : Nat
  c : Nat
  deriving Repr, DecidableEq, BEq

def State.sum (s : State) : Nat := s.a + s.b + s.c

def State.maxTerm (s : State) : Nat := max s.a (max s.b s.c)

def State.Prime (s : State) : Prop :=
  GPFTribonacci.Prime s.a ∧ GPFTribonacci.Prime s.b ∧ GPFTribonacci.Prime s.c

def State.primeB (s : State) : Bool :=
  GPFTribonacci.primeB s.a && GPFTribonacci.primeB s.b && GPFTribonacci.primeB s.c

theorem State.primeB_spec (s : State) : s.primeB = true ↔ s.Prime := by
  simp [State.primeB, State.Prime, GPFTribonacci.primeB_spec, and_assoc]

def step (s : State) : State := ⟨s.b, s.c, gpf s.sum⟩

theorem step_prime {s : State} (hp : s.Prime) : (step s).Prime := by
  obtain ⟨ha, hb, hc⟩ := hp
  have hlo := ha.1
  exact ⟨hb, hc, (gpf_spec (by unfold State.sum; omega)).1⟩

def State.Odd (s : State) : Prop := s.a % 2 = 1 ∧ s.b % 2 = 1 ∧ s.c % 2 = 1

theorem step_odd {s : State} (hp : s.Prime) (hodd : s.Odd) : (step s).Odd := by
  obtain ⟨ha, hb, hc⟩ := hodd
  have hn := hp.1.1
  exact ⟨hb, hc, gpf_odd_of_odd (by unfold State.sum; omega) (by unfold State.sum; omega)⟩

/-- A composite sum cannot raise the current maximum, except at (2, 2, 2). -/
theorem local_growth_iff {s : State} (hp : s.Prime) :
    s.maxTerm < (step s).c ↔ Prime s.sum ∨ s = ⟨2, 2, 2⟩ := by
  have hsum : 2 ≤ s.sum := by
    have := hp.1.1
    unfold State.sum
    omega
  constructor
  · intro h
    let p := gpf s.sum
    have hp' : Prime p := (gpf_spec hsum).1
    have hlt : s.a < p ∧ s.b < p ∧ s.c < p := by
      simpa [State.maxTerm, step, p, Nat.max_lt, and_assoc] using h
    obtain ⟨ha, hb, hc⟩ := hlt
    have hpa := hp.1.1
    have hpb := hp.2.1.1
    have hpc := hp.2.2.1
    have hodd : p % 2 = 1 := by
      rcases prime_two_or_odd hp' with he | ho
      · omega
      · exact ho
    obtain ⟨q, hq⟩ := (gpf_spec hsum).2.1
    change s.sum = p * q at hq
    by_cases h1 : q = 1
    · have he : s.sum = p := by simpa [h1] using hq
      exact Or.inl (he ▸ hp')
    by_cases h2 : q = 2
    · have hq2 : s.a + s.b + s.c = 2 * p := by
        simpa [h2, State.sum, Nat.mul_comm] using hq
      right
      obtain ⟨a, b, c⟩ := s
      rcases prime_two_or_odd hp.1 with hA | hA <;>
        rcases prime_two_or_odd hp.2.1 with hB | hB <;>
        rcases prime_two_or_odd hp.2.2 with hC | hC
      · simp_all
      all_goals
        change a + b + c = 2 * p at hq2
        change a < p at ha
        change b < p at hb
        change c < p at hc
        dsimp at hA hB hC
        omega
    have h3 : 3 ≤ q := by
      cases q with
      | zero => simp_all
      | succ q => omega
    have hmul := Nat.mul_le_mul_left p h3
    rw [← hq, Nat.mul_comm p 3, State.sum] at hmul
    omega
  · rintro (h | rfl)
    · have he : gpf s.sum = s.sum := by
        simpa using gpf_eq_of_mul h (q := 1) (by omega) (by omega)
      have ha := hp.1.1
      have hb := hp.2.1.1
      have hc := hp.2.2.1
      change s.maxTerm < gpf s.sum
      rw [he]
      simp only [State.maxTerm, State.sum, Nat.max_lt]
      omega
    · decide

abbrev orbit (s : State) : Nat → State := FiniteOrbit.orbit step s

def term (s : State) (n : Nat) : Nat := (orbit s n).a

theorem orbit_succ (s : State) (n : Nat) : orbit s (n + 1) = step (orbit s n) := rfl

theorem state_eq_terms (s : State) (n : Nat) :
    orbit s n = ⟨term s n, term s (n + 1), term s (n + 2)⟩ := by
  change orbit s n = ⟨(orbit s n).a, (orbit s n).b, (orbit s n).c⟩
  rfl

theorem term_recurrence (s : State) (n : Nat) :
    term s (n + 3) = gpf (term s n + term s (n + 1) + term s (n + 2)) := rfl

theorem orbit_prime {s : State} (hp : s.Prime) (n : Nat) : (orbit s n).Prime := by
  induction n with
  | zero => exact hp
  | succ n ih => exact step_prime ih

theorem orbit_odd_add {s : State} (hp : s.Prime) {start : Nat} (h : (orbit s start).Odd)
    (n : Nat) : (orbit s (start + n)).Odd := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_odd (orbit_prime hp (start + n)) ih

def IsGPFSequence (a : Nat → Nat) : Prop :=
  (∀ n, Prime (a n)) ∧
    ∀ n, IsGPF (a (n + 3)) (a n + a (n + 1) + a (n + 2))

theorem term_isGPFSequence {s : State} (hp : s.Prime) : IsGPFSequence (term s) := by
  refine ⟨fun n => (orbit_prime hp n).1, fun n => ?_⟩
  rw [term_recurrence]
  have hlo := (orbit_prime hp n).1.1
  exact gpf_spec (by unfold term; omega)

theorem orbit_of_isGPFSequence {a : Nat → Nat} (ha : IsGPFSequence a) (n : Nat) :
    orbit ⟨a 0, a 1, a 2⟩ n = ⟨a n, a (n + 1), a (n + 2)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbit_succ, ih]
    change State.mk _ _ (gpf (a n + a (n + 1) + a (n + 2))) = State.mk _ _ _
    have h := (ha.1 n).1
    rw [(gpf_eq_iff (by omega)).mpr (ha.2 n)]

def PeriodFrom (s : State) (start period : Nat) : Prop :=
  0 < period ∧ ∀ n, start ≤ n → term s (n + period) = term s n

theorem periodFrom_iff_repeat (s : State) (start period : Nat) :
    PeriodFrom s start period ↔
      0 < period ∧ orbit s (start + period) = orbit s start := by
  constructor
  · rintro ⟨hpos, h⟩
    refine ⟨hpos, ?_⟩
    rw [state_eq_terms s (start + period), state_eq_terms s start]
    rw [h start (Nat.le_refl _),
      show start + period + 1 = start + 1 + period by omega,
      h (start + 1) (by omega),
      show start + period + 2 = start + 2 + period by omega,
      h (start + 2) (by omega)]
  · rintro ⟨hpos, h⟩
    refine ⟨hpos, fun n hn => ?_⟩
    have shift (k : Nat) : orbit s (start + k + period) = orbit s (start + k) := by
      rw [show start + k + period = (start + period) + k by omega]
      exact FiniteOrbit.repeat_implies_period step s h k
    have hindex : start + (n - start) = n := by omega
    simpa [term, hindex] using congrArg State.a (shift (n - start))

theorem eventuallyPeriodic_iff_periodFrom (s : State) :
    FiniteOrbit.EventuallyPeriodic (term s) ↔ ∃ start period, PeriodFrom s start period := by
  constructor
  · rintro ⟨i, p, hp, h⟩
    refine ⟨i, p, hp, fun n hn => ?_⟩
    have e : i + (n - i) = n := by omega
    simpa [show i + p + (n - i) = n + p by omega, e] using h (n - i)
  · rintro ⟨i, p, hp, h⟩
    refine ⟨i, p, hp, fun n => ?_⟩
    rw [show i + p + n = i + n + p by omega]
    exact h (i + n) (by omega)

private theorem initial_bound (a : Nat → Nat) (n : Nat) :
    ∃ B, ∀ k ≤ n, a k ≤ B := by
  induction n with
  | zero => exact ⟨a 0, fun k hk => congrArg a (Nat.eq_zero_of_le_zero hk) ▸ Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (a (n + 1)), fun k hk => ?_⟩
    by_cases e : k = n + 1
    · subst k
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (hB k (by omega)) (Nat.le_max_left _ _)

private def stateBox (B : Nat) : List State :=
  (List.range (B + 1)).flatMap fun a =>
    (List.range (B + 1)).flatMap fun b =>
      (List.range (B + 1)).map fun c => ⟨a, b, c⟩

private theorem mem_stateBox {s : State} {B : Nat} (ha : s.a ≤ B) (hb : s.b ≤ B) (hc : s.c ≤ B) :
    s ∈ stateBox B := by
  rw [stateBox, List.mem_flatMap]
  refine ⟨s.a, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]
  exact ⟨s.b, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨s.c, List.mem_range.mpr (by omega), by cases s; rfl⟩⟩

theorem eventuallyPeriodic_iff_bounded (s : State) :
    FiniteOrbit.EventuallyPeriodic (term s) ↔ ∃ B, ∀ n, term s n ≤ B := by
  rw [eventuallyPeriodic_iff_periodFrom]
  constructor
  · rintro ⟨i, p, hp, h⟩
    obtain ⟨B, hB⟩ := initial_bound (term s) (i + p)
    refine ⟨B, fun n => ?_⟩
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n ≤ i + p
      · exact hB n hn
      · have he : n - p + p = n := by omega
        rw [← he, h (n - p) (by omega)]
        exact ih (n - p) (by omega)
  · rintro ⟨B, hB⟩
    obtain ⟨i, j, hlt, _, he⟩ :=
      FiniteOrbit.repeat_of_finite_cover step s (stateBox B) (fun n _ => by
        change orbit s n ∈ stateBox B
        rw [state_eq_terms]
        exact mem_stateBox (hB n) (hB (n + 1)) (hB (n + 2)))
    refine ⟨i, j - i, (periodFrom_iff_repeat s i (j - i)).mpr ⟨by omega, ?_⟩⟩
    simpa [show i + (j - i) = j by omega] using he

/-- The original problem, quantified over all prime-valued GPF-Tribonacci sequences. -/
def Problem10 : Prop :=
  ∀ a, IsGPFSequence a → FiniteOrbit.EventuallyPeriodic a

theorem problem10_iff_every_orbit_bounded :
    Problem10 ↔ ∀ s : State, s.Prime → ∃ B, ∀ n, term s n ≤ B := by
  constructor
  · intro h s hs
    exact (eventuallyPeriodic_iff_bounded s).mp (h _ (term_isGPFSequence hs))
  · intro h a ha
    let s : State := ⟨a 0, a 1, a 2⟩
    have he : term s = a := funext fun n => congrArg State.a (orbit_of_isGPFSequence ha n)
    rw [← he]
    exact (eventuallyPeriodic_iff_bounded s).mpr (h s ⟨ha.1 0, ha.1 1, ha.1 2⟩)

def checkRepeat (s : State) (start period : Nat) : Bool :=
  s.primeB && decide (0 < period) && decide (orbit s (start + period) = orbit s start)

theorem checkRepeat_spec (s : State) (start period : Nat) :
    checkRepeat s start period = true ↔ s.Prime ∧ PeriodFrom s start period := by
  rw [periodFrom_iff_repeat]
  simp [checkRepeat, State.primeB_spec, and_assoc]

private def checkPathSteps (s : State) : List Nat → Bool
  | [] => true
  | p :: ps => (gpf s.sum == p) && checkPathSteps ⟨s.b, s.c, p⟩ ps

private def PathSteps (s : State) : List Nat → Prop
  | [] => True
  | p :: ps => IsGPF p s.sum ∧ PathSteps ⟨s.b, s.c, p⟩ ps

/-- A finite list of proposed output terms, after the prime seed. -/
def checkPath (s : State) (ps : List Nat) : Bool := s.primeB && checkPathSteps s ps

/-- The seed is prime and each proposed output is the greatest prime factor of its window. -/
def Path (s : State) (ps : List Nat) : Prop := s.Prime ∧ PathSteps s ps

private theorem pathSteps_of_check {s : State} (hs : s.Prime) {ps : List Nat}
    (h : checkPathSteps s ps = true) : PathSteps s ps := by
  induction ps generalizing s with
  | nil => exact True.intro
  | cons p ps ih =>
    rcases Bool.and_eq_true_iff.mp h with ⟨heq, htail⟩
    have he : gpf s.sum = p := beq_iff_eq.mp heq
    have hlo := hs.1.1
    have hg := (gpf_eq_iff (by unfold State.sum; omega)).mp he
    exact ⟨hg, ih ⟨hs.2.1, hs.2.2, hg.1⟩ htail⟩

private theorem check_of_pathSteps {s : State} (hs : s.Prime) {ps : List Nat}
    (h : PathSteps s ps) : checkPathSteps s ps = true := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    have hlo := hs.1.1
    have he := (gpf_eq_iff (by unfold State.sum; omega)).mpr h.1
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr he, ih ⟨hs.2.1, hs.2.2, h.1.1⟩ h.2⟩

theorem checkPath_spec (s : State) (ps : List Nat) : checkPath s ps = true ↔ Path s ps := by
  rw [checkPath, Bool.and_eq_true_iff, State.primeB_spec, Path]
  exact ⟨fun ⟨hs, h⟩ => ⟨hs, pathSteps_of_check hs h⟩,
    fun ⟨hs, h⟩ => ⟨hs, check_of_pathSteps hs h⟩⟩

#print axioms gpf_spec
#print axioms local_growth_iff
#print axioms checkPath_spec
#print axioms checkRepeat_spec
#print axioms problem10_iff_every_orbit_bounded

end GPFTribonacci
