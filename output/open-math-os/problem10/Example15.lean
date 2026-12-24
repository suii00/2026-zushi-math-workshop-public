import GPFTribonacci
import Balance

/-!
A kernel-checked orbit certificate for Example 1.5 of hexagon:2611.00579v1.
The two lists contain proposed new terms. For each term p we check primality,
divisibility of the sum and the prime factors of the remaining cofactor.
We also verify minimality of both indices and the global maximum.
-/

namespace GPFTribonacci.Example15

private def trial (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p.sqrt - 1)).all (fun d => p % d != 0)

private theorem trial_sound {p : Nat} (h : trial p = true) : Prime p := by
  rw [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hp, test⟩ := h
  have large (d : Nat) (hd : d ∣ p) (h1 : 2 ≤ d) : p.sqrt < d := by
    by_cases hle : d ≤ p.sqrt
    · have bad := test d (List.mem_range'_1.mpr ⟨h1, by omega⟩)
      simp [Nat.mod_eq_zero_of_dvd hd] at bad
    · omega
  refine ⟨hp, fun d hd => ?_⟩
  obtain ⟨q, e⟩ := hd
  change p = d * q at e
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  by_cases hq1 : q = 1
  · exact Or.inr (by simpa [hq1] using e.symm)
  have hd0 : d ≠ 0 := fun h0 => by simp [h0] at e; omega
  have hq0 : q ≠ 0 := fun h0 => by simp [h0] at e; omega
  have ld := large d ⟨q, e⟩ (by omega)
  have lq := large q ⟨d, by rw [Nat.mul_comm, ← e]⟩ (by omega)
  have lo : p.sqrt.succ * p.sqrt.succ ≤ d * q := Nat.mul_le_mul ld lq
  have hi := Nat.lt_succ_sqrt p
  omega

/-- A candidate p can be certified without running the descending gpf scan.
Only divisors of the cofactor strictly above p require another test. -/
private def checkFactor (n p : Nat) : Bool :=
  let q := n / p
  trial p && (n % p == 0) && decide (0 < q) &&
    (List.range' (p + 1) (q - p)).all (fun d => q % d != 0 || !primeB d)

private theorem factor_sound {n p : Nat} (h : checkFactor n p = true) : gpf n = p := by
  simp only [checkFactor, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨ht, hn⟩, hq⟩, check⟩ := h
  have hp := trial_sound ht
  have hd := Nat.dvd_of_mod_eq_zero hn
  have hn0 : n ≠ 0 := fun e => by simp [e] at hq
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd
  apply (gpf_eq_iff (Nat.le_trans hp.1 hle)).mpr
  refine ⟨hp, hd, fun d pd hdn => ?_⟩
  rw [← Nat.mul_div_cancel' hd] at hdn
  rcases prime_dvd_mul pd hdn with hdp | hdq
  · exact Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide) hp.1) hdp
  · have hbound := Nat.le_of_dvd hq hdq
    by_cases le : d ≤ p
    · exact le
    have bad := check d (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    simp [Nat.mod_eq_zero_of_dvd hdq, (primeB_spec _).mpr pd] at bad

private def replay (target : State) : State → List Nat → Bool
  | s, [] => decide (s = target)
  | s, p :: ps => checkFactor s.sum p && replay target ⟨s.b, s.c, p⟩ ps

private theorem orbit_add (s : State) (n k : Nat) :
    orbit s (n + k) = orbit (orbit s n) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg step ih

private theorem replay_sound (s target : State) (ps : List Nat)
    (h : replay target s ps = true) : orbit s ps.length = target := by
  induction ps generalizing s with
  | nil => exact of_decide_eq_true (show decide (s = target) = true from h)
  | cons p ps ih =>
    rw [replay, Bool.and_eq_true] at h
    rw [List.length_cons, Nat.add_comm, orbit_add]
    change orbit ⟨s.b, s.c, gpf s.sum⟩ ps.length = target
    rw [factor_sound h.1]
    exact ih _ h.2

def seed : State := ⟨149, 4549, 883⟩
def entry : State := ⟨7, 41, 11⟩

theorem seed_prime : seed.Prime :=
  ⟨trial_sound (by decide +kernel), trial_sound (by decide +kernel),
    trial_sound (by decide +kernel)⟩

private def initialTerms : List Nat :=
  [5581, 3671, 2027, 11279, 5659, 3793, 20731, 10061, 6917, 5387, 71, 11, 1823, 127, 53, 2003,
   59, 47, 37, 13, 97, 7, 13, 13, 11, 37, 61, 109, 23, 193, 13, 229,
   29, 271, 23, 19, 313, 71, 31, 83, 37, 151, 271, 17, 439, 727, 13, 131,
   67, 211, 409, 229, 283, 307, 13, 67, 43, 41, 151, 47, 239, 23, 103, 73,
   199, 5, 277, 37, 29, 7, 73, 109, 7, 7, 41, 11]

private def cycleTerms : List Nat :=
  [59, 37, 107, 29, 173, 103, 61, 337, 167, 113, 617, 23, 251, 11, 19, 281,
   311, 47, 71, 13, 131, 43, 17, 191, 251, 17, 17, 19, 53, 89, 23, 11,
   41, 5, 19, 13, 37, 23, 73, 19, 23, 23, 13, 59, 19, 13, 13, 5,
   31, 7, 43, 3, 53, 11, 67, 131, 19, 31, 181, 11, 223, 83, 317, 89,
   163, 569, 821, 1553, 109, 191, 109, 409, 709, 409, 509, 1627, 509, 23, 127, 659,
   809, 29, 499, 191, 719, 1409, 773, 967, 67, 139, 23, 229, 23, 11, 263, 11,
   19, 293, 19, 331, 643, 331, 29, 59, 419, 13, 491, 71, 23, 13, 107, 13,
   19, 139, 19, 59, 31, 109, 199, 113, 421, 733, 181, 89, 59, 47, 13, 17,
   11, 41, 23, 5, 23, 17, 5, 5, 3, 13, 7, 23, 43, 73, 139, 17,
   229, 11, 257, 71, 113, 7, 191, 311, 509, 337, 89, 17, 443, 61, 521, 41,
   89, 31, 23, 13, 67, 103, 61, 11, 7, 79, 97, 61, 79, 79, 73, 11,
   163, 19, 193, 5, 31, 229, 53, 313, 17, 383, 31, 431, 13, 19, 463, 11,
   29, 503, 181, 31, 13, 5, 7, 5, 17, 29, 17, 7, 53, 11, 71, 5,
   29, 7, 41, 11]

set_option maxRecDepth 4096 in
theorem entry_after_76 : orbit seed 76 = entry :=
  replay_sound seed entry initialTerms (by decide +kernel)

set_option maxRecDepth 4096 in
theorem return_after_212 : orbit entry 212 = entry :=
  replay_sound entry entry cycleTerms (by decide +kernel)

theorem example15 : PeriodFrom ⟨149, 4549, 883⟩ 76 212 := by
  change PeriodFrom seed 76 212
  apply (periodFrom_iff_repeat ..).mpr
  exact ⟨by decide, by rw [orbit_add, entry_after_76, return_after_212]⟩

/-- Check each state *before* a listed transition against a Boolean predicate. -/
private def along (P : State → Bool) : State → List Nat → Bool
  | _, [] => true
  | s, p :: ps => P s && along P ⟨s.b, s.c, p⟩ ps

private theorem along_sound (P : State → Bool) (s target : State) (ps : List Nat)
    (hc : replay target s ps = true) (hv : along P s ps = true) :
    ∀ i < ps.length, P (orbit s i) = true := by
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih =>
    rw [replay, Bool.and_eq_true] at hc
    rw [along, Bool.and_eq_true] at hv
    rintro (_ | i) hi
    · exact hv.1
    · rw [Nat.add_comm, orbit_add]
      change P (orbit ⟨s.b, s.c, gpf s.sum⟩ i) = true
      rw [factor_sound hc.1]
      exact ih _ hc.2 hv.2 i (Nat.lt_of_succ_lt_succ hi)

set_option maxRecDepth 4096 in
private theorem first_return : ∀ i < 211, orbit entry (i+1) ≠ entry := by
  have h := along_sound (fun x => decide (x ≠ entry)) ⟨41,11,59⟩ entry
    cycleTerms.tail (by decide +kernel) (by decide +kernel)
  have e : orbit entry 1 = ⟨41,11,59⟩ :=
    replay_sound entry ⟨41,11,59⟩ [59] (by decide +kernel)
  intro i hi
  rw [Nat.add_comm, orbit_add, e]
  exact of_decide_eq_true (h i hi)

set_option maxRecDepth 4096 in
private theorem preceding : term seed (75+212) ≠ term seed 75 := by
  have e : orbit seed 75 = ⟨7,7,41⟩ :=
    replay_sound seed ⟨7,7,41⟩ (initialTerms.take 75) (by decide +kernel)
  have f : orbit entry 211 = ⟨29,7,41⟩ :=
    replay_sound entry ⟨29,7,41⟩ (cycleTerms.take 211) (by decide +kernel)
  unfold term
  rw [show 75+212 = 76+211 by decide, orbit_add, entry_after_76, f, e]
  decide

private theorem reduce (i : Nat) : orbit entry i = orbit entry (i % 212) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 212
    · rw [Nat.mod_eq_of_lt h]
    have b : 212 ≤ i := by omega
    have shift : orbit entry i = orbit entry (i-212) := by
      conv => lhs; rw [← Nat.add_sub_of_le b, orbit_add, return_after_212]
    rw [shift, ih (i-212) (by omega), ← Nat.mod_eq_sub_mod b]

theorem periods (N d : Nat) :
    PeriodFrom seed N d ↔ 76 ≤ N ∧ 0 < d ∧ 212 ∣ d := by
  constructor
  · intro h
    have lower : 76 ≤ N := by
      apply Classical.byContradiction
      intro hN
      have hd := h.1
      apply preceding
      rw [← h.2 (75+212) (by omega), ← h.2 75 (by omega),
        show 75+212+d = 75+d+212 by omega]
      exact example15.2 (75+d) (by omega)
    have ret : orbit entry d = entry := by
      let j := 76 + 212*N
      have hj : N ≤ j := by unfold j; omega
      have hj' : orbit seed j = entry := by
        unfold j
        rw [orbit_add, entry_after_76, reduce, Nat.mul_mod_right]
        rfl
      have e := ((periodFrom_iff_repeat seed j d).mp
        ⟨h.1,fun i hi => h.2 i (Nat.le_trans hj hi)⟩).2
      rwa [orbit_add, hj'] at e
    rw [reduce] at ret
    refine ⟨lower, h.1, Nat.dvd_of_mod_eq_zero ?_⟩
    by_cases e : d % 212 = 0
    · exact e
    exact False.elim (first_return (d%212-1) (by omega) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ d%212)]))
  · rintro ⟨hN,hd,hdiv⟩
    have h : PeriodFrom seed 76 d := by
      apply (periodFrom_iff_repeat ..).mpr
      refine ⟨hd, ?_⟩
      rw [orbit_add, entry_after_76, reduce, Nat.mod_eq_zero_of_dvd hdiv]
      rfl
    exact ⟨hd,fun n hn => h.2 n (by omega)⟩

set_option maxRecDepth 4096 in
theorem peak : term seed 9 = 20731 ∧ ∀ i, term seed i ≤ 20731 := by
  have e : orbit seed 9 = ⟨20731,10061,6917⟩ :=
    replay_sound seed ⟨20731,10061,6917⟩ (initialTerms.take 9) (by decide +kernel)
  refine ⟨congrArg State.a e, fun i => ?_⟩
  by_cases hi : i < 76
  · exact of_decide_eq_true (along_sound (fun x => decide (x.a ≤ 20731)) seed entry
      initialTerms (by decide +kernel) (by decide +kernel) i hi)
  unfold term
  rw [← Nat.add_sub_of_le (by omega : 76 ≤ i), orbit_add, entry_after_76, reduce]
  exact of_decide_eq_true (along_sound (fun x => decide (x.a ≤ 20731)) entry entry
    cycleTerms (by decide +kernel) (by decide +kernel) _ (Nat.mod_lt _ (by decide : 0 < 212)))

open GPFTribonacci.QuotientPeriod

/-- Add a cost for each certified quotient in the list. -/
private def tally (cost : Nat → Nat) : State → List Nat → Nat
  | _, [] => 0
  | s, p :: ps => cost (s.sum / p) + tally cost ⟨s.b, s.c, p⟩ ps

private theorem tally_sound (cost F : Nat → Nat)
    (inc : ∀ n, F (n + 1) = F n + cost (quotient seed n))
    (n : Nat) (s : State) (hs : orbit seed n = s)
    (ps : List Nat) (hc : replay entry s ps = true) :
    F (n + ps.length) = F n + tally cost s ps := by
  induction ps generalizing n s with
  | nil => simp [tally]
  | cons p ps ih =>
    rw [replay, Bool.and_eq_true] at hc
    have next : orbit seed (n + 1) = ⟨s.b, s.c, p⟩ := by
      rw [orbit_succ, hs, step, factor_sound hc.1]
    have hq : quotient seed n = s.sum / p := by
      change (orbit seed n).sum / (orbit seed (n + 1)).c = _
      rw [hs, next]
    rw [List.length_cons, show n + (ps.length + 1) = n + 1 + ps.length by omega,
      ih _ _ next hc.2, inc n, hq, Nat.add_assoc, tally]

set_option maxRecDepth 4096 in
theorem cycle_counts (n : Nat) (h : orbit seed n = entry) :
    gains seed (n + 212) = gains seed n + 608 ∧
    losses seed (n + 212) = losses seed n + 106 := by
  have hc : replay entry entry cycleTerms = true := by decide +kernel
  have g := tally_sound gain (gains seed) (fun i => by rw [gains]) n entry h cycleTerms hc
  have l := tally_sound loss (losses seed) (fun i => by rw [losses]) n entry h cycleTerms hc
  have len : cycleTerms.length = 212 := by decide +kernel
  rw [len, show tally gain entry cycleTerms = 608 by decide +kernel] at g
  rw [len, show tally loss entry cycleTerms = 106 by decide +kernel] at l
  exact ⟨g, l⟩

private theorem drift_forces_unbounded (g l : Nat → Nat)
    (step : ∀ k, g (76 + 212*k + 212) = g (76 + 212*k) + 608 ∧
      l (76 + 212*k + 212) = l (76 + 212*k) + 106) :
    ¬ ∃ B, ∀ n, g n ≤ l n + B := by
  rintro ⟨B, h⟩
  have drift (k : Nat) :
      g (76 + 212*k) + l 76 = l (76 + 212*k) + g 76 + 502*k := by
    induction k with
    | zero => simp [Nat.add_comm]
    | succ k ih =>
      obtain ⟨hg, hl⟩ := step k
      rw [Nat.mul_succ, ← Nat.add_assoc, hg, hl, Nat.mul_succ]
      omega
  let k := B + l 76 + 1
  have d := drift k
  have ub := h (76 + 212*k)
  omega

/-- The sufficient hypothesis of periodic_of_count_bound is not necessary.
Every cycle adds 608 to gains and only 106 to losses. -/
theorem no_count_bound : ¬ ∃ B, ∀ n, gains seed n ≤ losses seed n + B := by
  apply drift_forces_unbounded (gains seed) (losses seed)
  intro k
  apply cycle_counts
  rw [orbit_add, entry_after_76, reduce, Nat.mul_mod_right]
  rfl

#print axioms cycle_counts
#print axioms no_count_bound

#print axioms periods
#print axioms peak
#print axioms seed_prime
#print axioms entry_after_76
#print axioms return_after_212
#print axioms example15

end GPFTribonacci.Example15
