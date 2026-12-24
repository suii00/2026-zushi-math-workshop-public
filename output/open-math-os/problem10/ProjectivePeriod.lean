import ProjectiveCode
import QuotientPeriod

/-!
A projective refinement of the modular return test. Compare the three
entries up to a common scalar, independently for each starting prime.
No modular inverse of the quotient or of a transition matrix is required.
-/
namespace GPFTribonacci.QuotientPeriod

def budget : List Nat → Nat
  | [] => 1
  | p :: ps => (p^2 + p + 2) * budget ps

private def words : List Nat → List (List Nat)
  | [] => [[]]
  | p :: ps => (List.range (p^2+p+2)).flatMap (fun v => (words ps).map (v :: ·))

private theorem repeatSum (xs : List Nat) (n : Nat) :
    (xs.map (fun _ => n)).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem count_words (ps : List Nat) : (words ps).length = budget ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [words, budget, ih, repeatSum]

private theorem collide (f : Nat → List Nat) (ps : List Nat)
    (h : ∀ i, f i ∈ words ps) :
    ∃ i j, i < j ∧ j ≤ budget ps ∧ f i = f j := by
  let samples := List.ofFn (fun i : Fin (budget ps + 1) => f i.val)
  have len : samples.length = budget ps + 1 := by simp [samples]
  have covered : samples ⊆ words ps := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact h i.val
  apply Classical.byContradiction
  intro no
  have distinct : samples.Nodup := by
    refine List.nodup_iff_eq_of_getElem_eq.mpr ?_
    intro i j hi hj e
    have he : f i = f j := by simpa only [samples, List.getElem_ofFn] using e
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact False.elim (no ⟨i, j, lt, by omega, he⟩)
    · exact eq
    · exact False.elim (no ⟨j, i, gt, by omega, he.symm⟩)
  have := distinct.length_le_of_subset covered
  rw [count_words] at this
  omega

private def scaled (p c : Nat) (x y : State) : Prop :=
  (x.a*c)%p = y.a%p ∧ (x.b*c)%p = y.b%p ∧ (x.c*c)%p = y.c%p

private theorem cancel_right {a b c d m : Nat}
    (h : (a + b) % m = (c + d) % m) (hb : b % m = d % m) :
    a % m = c % m := by
  have e : (a + b % m) % m = (c + b % m) % m := by
    rw [Nat.add_mod_mod, h, hb, Nat.add_mod_mod]
  obtain ⟨u, v, huv⟩ := Nat.mod_eq_mod_iff.mp e
  exact Nat.mod_eq_mod_iff.mpr ⟨u, v, by omega⟩

private theorem back_one {s : State} (hp : s.Prime) {i j p c : Nat}
    (hq : quotient s i % p = quotient s j % p)
    (h : scaled p c (orbit s (i+1)) (orbit s (j+1))) :
    scaled p c (orbit s i) (orbit s j) := by
  obtain ⟨hb,hc,hd⟩ := h
  change ((orbit s i).b*c)%p = (orbit s j).b%p at hb
  change ((orbit s i).c*c)%p = (orbit s j).c%p at hc
  change (term s (i+3)*c)%p = term s (j+3)%p at hd
  have hs : ((orbit s i).sum*c)%p = (orbit s j).sum%p := by
    rw [← quotient_mul hp i, ← quotient_mul hp j, Nat.mul_assoc,
      Nat.mul_mod (quotient s i), Nat.mul_mod (quotient s j), hq, hd]
  simp only [State.sum, Nat.add_mul] at hs
  exact ⟨cancel_right (cancel_right hs hc) hb, hb, hc⟩

private theorem lift_scale {p q c : Nat} (hp : Prime p) (hq : Prime q)
    (h : (p*c)%p = q%p) : p = q := by
  rw [Nat.mul_mod_right] at h
  exact (hq.2 p (Nat.dvd_of_mod_eq_zero h.symm)).resolve_left (by have := hp.1; omega)

section
variable (label : (p : Nat) → State → Fin (p^2+p+2))

private def labels (ps : List Nat) (x : State) := ps.map fun p => (label p x).val

private theorem labels_mem (ps : List Nat) (x : State) : labels label ps x ∈ words ps := by
  induction ps with
  | nil => simp [labels, words]
  | cons p ps ih =>
    exact List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (label p x).isLt,
      List.mem_map.mpr ⟨_, ih, rfl⟩⟩

private theorem at_prime {ps : List Nat} {x y : State} {p : Nat}
    (mem : p ∈ ps) (e : labels label ps x = labels label ps y) :
    label p x = label p y := by
  induction ps with
  | nil => simp at mem
  | cons a ps ih =>
    obtain ⟨eq,tail⟩ := List.cons.inj e
    rcases List.mem_cons.mp mem with rfl | h
    · exact Fin.ext eq
    · exact ih h tail

private theorem return_with
    (sound : ∀ {p : Nat}, Prime p → ∀ {x y : State}, label p x = label p y →
      ∃ c : Nat, ¬ p ∣ c ∧ (x.a*c)%p = y.a%p ∧ (x.b*c)%p = y.b%p ∧ (x.c*c)%p = y.c%p)
    {s : State} (hp : s.Prime) {N d : Nat} (ps : List Nat)
    (hq : ∀ p ∈ ps, ∀ n, d+n < budget ps*d → quotient s (N+d+n)%p = quotient s (N+n)%p) :
    ∃ k, 0 < k ∧ k ≤ budget ps ∧ ∀ p ∈ ps, Prime p →
      ∃ c, scaled p c (orbit s N) (orbit s (N+k*d)) := by
  obtain ⟨i,j,hij,bound,e⟩ := collide
    (fun i => labels label ps (orbit s (N+i*d))) ps (fun _ => labels_mem label _ _)
  let k := j-i
  have hk : 0 < k := by omega
  have hj : j*d = k*d+i*d := by rw [← Nat.add_mul, show k+i = j by omega]
  have back (p : Nat) (mem : p ∈ ps) (prime : Prime p) :
      ∃ c, scaled p c (orbit s N) (orbit s (N+k*d)) := by
    have shift (r n : Nat) (hlt : r*d+n < budget ps*d) :
        quotient s (N+r*d+n)%p = quotient s (N+n)%p := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.succ_mul] at hlt ⊢
        rw [show N+(r*d+d)+n = N+d+(r*d+n) by omega, hq p mem _ (by omega), ← Nat.add_assoc]
        exact ih (by omega)
    obtain ⟨c,_,eq⟩ := sound prime (at_prime label mem e)
    have descend (n : Nat) (hle : k*d+n ≤ budget ps*d) :
        scaled p c (orbit s (N+n)) (orbit s (N+k*d+n)) →
        scaled p c (orbit s N) (orbit s (N+k*d)) := by
      induction n with
      | zero => exact id
      | succ n ih => exact fun h => ih (by omega) (back_one hp (shift k n (by omega)).symm h)
    refine ⟨c, descend (i*d) (by rw [← hj]; exact Nat.mul_le_mul_right d bound) ?_⟩
    rw [Nat.add_assoc, ← hj]
    exact eq
  exact ⟨k,hk,by omega,back⟩

end

/-- Take ps to be the three primes at N with duplicates removed. The
quotients need only agree modulo each member, and only up to the bound. -/
theorem periodFrom_of_projective {s : State} (hp : s.Prime) {N d : Nat}
    (hd : 0 < d) (ps : List Nat)
    (ha : (orbit s N).a ∈ ps) (hb : (orbit s N).b ∈ ps) (hc : (orbit s N).c ∈ ps)
    (hq : ∀ p ∈ ps, ∀ n, d+n < budget ps*d → quotient s (N+d+n)%p = quotient s (N+n)%p) :
    ∃ k, 0 < k ∧ k ≤ budget ps ∧ PeriodFrom s N (k*d) := by
  obtain ⟨k,hk,bound,back⟩ := return_with code code_sound hp ps hq
  obtain ⟨pa,pb,pc⟩ := orbit_prime hp N
  obtain ⟨qa,qb,qc⟩ := orbit_prime hp (N+k*d)
  obtain ⟨_,ea,_,_⟩ := back _ ha pa
  obtain ⟨_,_,eb,_⟩ := back _ hb pb
  obtain ⟨_,_,_,ec⟩ := back _ hc pc
  refine ⟨k,hk,by omega,(periodFrom_iff_repeat ..).mpr ⟨Nat.mul_pos hk hd, ?_⟩⟩
  exact ((State.mk.injEq ..).mpr ⟨lift_scale pa qa ea, lift_scale pb qb eb,
    lift_scale pc qc ec⟩).symm

theorem term_return_projective {s : State} (hp : s.Prime) {N d : Nat}
    (hq : ∀ n, d+n < (term s N ^ 2 + term s N + 2)*d →
      quotient s (N+d+n)%term s N = quotient s (N+n)%term s N) :
    ∃ k, 0 < k ∧ k ≤ term s N ^ 2 + term s N + 2 ∧ term s N = term s (N+k*d) := by
  have test : ∀ p ∈ [term s N], ∀ n, d+n < budget [term s N]*d →
      quotient s (N+d+n)%p = quotient s (N+n)%p := by
    simpa only [List.mem_singleton, forall_eq, budget, Nat.mul_one] using hq
  obtain ⟨k,hk,bound,back⟩ := return_with code code_sound hp [term s N] test
  have pa : Prime (term s N) := (orbit_prime hp N).1
  obtain ⟨c,first,_,_⟩ := back _ (by simp) pa
  exact ⟨k,hk,by simpa [budget] using bound, lift_scale pa (orbit_prime hp (N+k*d)).1 first⟩

theorem blocks_lt_projective {s : State} (hp : s.Prime) {N u v r : Nat}
    (h : Blocks s N u v r) : r < term s N ^ 2 + term s N + 2 :=
  blocks_lt_of_return hp h (term_return_projective hp (N := N) (d := 3))

#print axioms periodFrom_of_projective
#print axioms term_return_projective
#print axioms blocks_lt_projective
end GPFTribonacci.QuotientPeriod
