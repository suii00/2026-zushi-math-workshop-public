import Std

/-!
# Problem 09. The positive-weight step of the weighted sieve

All inequalities in this file are exact inequalities of natural numbers.
A charge at p has multiplicative cost max(y,p)/p. Extra charges can only
increase this cost. If B bounds F, the cleared form of positive weight is

    (charged.map (max y)).prod * B < y^r * charged.prod.

The product comparison and length bound use only multiplicity coverage.
The final theorem derives a squarefree P₃ from the positive-weight inequality,
a squarefreeness hypothesis and coverage of the small prime divisors of F.
Existence of an edge with these hypotheses is not proved by this module.
-/

namespace Workshop17.Sieve

/-- Multiplicities, not just membership, are required for a general list. -/
def Covers (y : Nat) (f charged : List Nat) : Prop :=
  ∀ p, p < y → f.count p ≤ charged.count p

def Positive (y r B : Nat) (charged : List Nat) : Prop :=
  (charged.map (max y)).prod * B < y^r * charged.prod

private theorem extra_charges (y : Nat) (xs : List Nat) :
    xs.prod ≤ (xs.map (max y)).prod := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p xs ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (Nat.le_max_right _ _) ih

/-- Every factor below y consumes one matching charge. A larger factor
    supplies a factor y directly. The remaining charges are harmless. -/
theorem product_comparison {y : Nat} {f charged : List Nat}
    (hc : Covers y f charged) :
    y^f.length * charged.prod ≤ (charged.map (max y)).prod * f.prod := by
  induction f generalizing charged with
  | nil => simpa using extra_charges y charged
  | cons p f ih =>
    by_cases hp : p < y
    · have hm : p ∈ charged := by
        apply List.count_pos_iff.mp
        have h := hc p hp
        rw [List.count_cons_self] at h
        omega
      obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hm
      have hc' : Covers y f (s ++ t) := by
        intro q hq
        have h := hc q hq
        rw [List.count_append, List.count_cons, List.count_cons] at h
        rw [List.count_append]
        omega
      have h := Nat.mul_le_mul_left (y*p) (ih hc')
      simp only [List.length_cons, Nat.pow_succ, List.prod_append, List.prod_cons,
        List.map_append, List.map_cons, Nat.max_eq_left (Nat.le_of_lt hp)] at h ⊢
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
    · have hc' : Covers y f charged := by
        intro q hq
        have h := hc q hq
        rw [List.count_cons] at h
        omega
      have h := Nat.mul_le_mul (Nat.le_of_not_gt hp) (ih hc')
      rw [List.length_cons, Nat.pow_succ, List.prod_cons]
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

/-- The weighted-sieve inequality implies strictly fewer than r factors,
    counted with multiplicity.  No assumption on primality is needed here. -/
theorem length_lt_of_positive {y r B : Nat} {f charged : List Nat}
    (hy : 0 < y) (hc : Covers y f charged) (hB : f.prod ≤ B)
    (hw : Positive y r B charged) : f.length < r := by
  apply Nat.lt_of_not_le
  intro h
  apply (Nat.not_lt_of_ge _) hw
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hy h))
    (Nat.le_trans (product_comparison hc) (Nat.mul_le_mul_left _ hB))

theorem at_most_three {y n : Nat} {f charged : List Nat}
    (hy : 0 < y) (hc : Covers y f charged) (hB : f.prod ≤ 3*n^2)
    (hw : Positive y 4 (3*n^2) charged) : f.length ≤ 3 :=
  Nat.le_of_lt_succ (length_lt_of_positive hy hc hB hw)

/-! ## From forbidden congruence classes to a squarefree almost-prime -/

/-- Elementary primality, independent of a factorization algorithm. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def Squarefree (F : Nat) : Prop := ∀ p, Prime p → ¬ p*p ∣ F

/-- Existence of a product of one to three *distinct* prime factors. -/
def SquarefreeP3 (F : Nat) : Prop :=
  ∃ f : List Nat, f.prod = F ∧ f.Nodup ∧ 1 ≤ f.length ∧ f.length ≤ 3 ∧
    ∀ p ∈ f, Prime p

theorem prime_factors_exist (F : Nat) (hF : 1 < F) :
    ∃ f : List Nat, f.prod = F ∧ ∀ p ∈ f, Prime p := by
  induction F using Nat.strongRecOn with
  | ind F ih =>
    by_cases h : Prime F
    · exact ⟨[F], by simp, by simpa using h⟩
    have hdiv : ∃ d, d ∣ F ∧ d ≠ 1 ∧ d ≠ F := by
      apply Classical.byContradiction
      intro h'
      refine h ⟨hF, ?_⟩
      intro d hd
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases he : d = F
        · exact Or.inr he
        · exact False.elim (h' ⟨d,hd,hd1,he⟩)
    obtain ⟨d,hd,hd1,hdF⟩ := hdiv
    have hdpos := Nat.pos_of_dvd_of_pos hd (by omega)
    have hdlt := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hdF
    obtain ⟨e,he⟩ := hd
    have hepos : 0 < e := Nat.pos_of_dvd_of_pos
      (show e ∣ F by rw [he]; exact Nat.dvd_mul_left e d) (by omega)
    have helt : e < F := by
      calc
        e = 1*e := (Nat.one_mul _).symm
        _ < d*e := Nat.mul_lt_mul_of_pos_right (by omega) hepos
        _ = F := he.symm
    have he1 : e ≠ 1 := by intro h; rw [h,Nat.mul_one] at he; omega
    obtain ⟨s,hs,ps⟩ := ih d hdlt (by omega)
    obtain ⟨t,ht,pt⟩ := ih e helt (by omega)
    refine ⟨s ++ t, by rw [List.prod_append, hs, ht, ← he], ?_⟩
    intro p hp
    exact (List.mem_append.mp hp).elim (ps p) (pt p)

theorem divides_prod {p : Nat} {f : List Nat} (h : p ∈ f) : p ∣ f.prod := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp h
  rw [List.prod_append, List.prod_cons, Nat.mul_left_comm]
  exact Nat.dvd_mul_right _ _

theorem nodup_of_squarefree {f : List Nat} (hp : ∀ p ∈ f, Prime p)
    (hs : Squarefree f.prod) : f.Nodup := by
  induction f with
  | nil => exact List.nodup_nil
  | cons p f ih =>
    rw [List.prod_cons] at hs
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      exact hs p (hp p (by simp)) (Nat.mul_dvd_mul (Nat.dvd_refl p) (divides_prod hm))
    · apply ih (fun q h => hp q (by simp [h]))
      intro q hq he
      exact hs q hq (Nat.dvd_trans he (Nat.dvd_mul_left _ _))

private theorem count_le_one {f : List Nat} (hn : f.Nodup) (p : Nat) :
    f.count p ≤ 1 := by
  induction f with
  | nil => simp
  | cons q f ih =>
    obtain ⟨h₁,h₂⟩ := List.nodup_cons.mp hn
    by_cases hp : q = p
    · subst q
      rw [List.count_cons_self, List.count_eq_zero_of_not_mem h₁]
      exact Nat.le_refl 1
    · rw [List.count_cons_of_ne hp]
      exact ih h₂

/-- For a squarefree F, coverage of prime divisors as a set implies
    multiplicity coverage for any prime factorization of F. -/
theorem covers_of_squarefree {F y : Nat} {f charged : List Nat}
    (hf : f.prod = F) (hp : ∀ p ∈ f, Prime p) (hs : Squarefree F)
    (hc : ∀ p, Prime p → p ∣ F → p < y → p ∈ charged) : Covers y f charged := by
  intro p hpy
  by_cases hm : p ∈ f
  · have hd : p ∣ F := hf ▸ divides_prod hm
    have hpos := List.count_pos_iff.mpr (hc p (hp p hm) hd hpy)
    have hn := nodup_of_squarefree hp (by rw [hf]; exact hs)
    exact Nat.le_trans (count_le_one hn p) hpos
  · rw [List.count_eq_zero_of_not_mem hm]
    exact Nat.zero_le _

/-- The arithmetic implication in §5, stated for the integer F itself.
    No factorization, ordering of charges or absence of false positives
    is assumed. -/
theorem squarefree_p3_of_positive {F n y : Nat} {charged : List Nat}
    (hy : 0 < y) (hF : 1 < F) (hB : F ≤ 3*n^2) (hs : Squarefree F)
    (hc : ∀ p, Prime p → p ∣ F → p < y → p ∈ charged)
    (hw : Positive y 4 (3*n^2) charged) : SquarefreeP3 F := by
  obtain ⟨f,hf,hp⟩ := prime_factors_exist F hF
  have hm := covers_of_squarefree hf hp hs hc
  have hlen := at_most_three hy hm (by rw [hf]; exact hB) hw
  have hne : 1 ≤ f.length := by
    cases f with
    | nil => simp at hf; omega
    | cons p f => simp
  exact ⟨f,hf,nodup_of_squarefree hp (by rw [hf]; exact hs),hne,hlen,hp⟩

end Workshop17.Sieve
