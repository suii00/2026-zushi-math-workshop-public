/-
PassComplement.lean: Constructive mex definition of the unique losing third heap `F a b`
for 3-heap Nim with a one-time Pass (`p = true`), proved equivalent to `Losing true a b c`.
Zero sorry, zero native_decide, standard axioms only.
-/

import PassNimDef

namespace PassNim

/-- Collect values of `f i hi` for `i < n` into a list. -/
def collectLt : (n : Nat) → ((i : Nat) → i < n → Nat) → List Nat
  | 0, _ => []
  | n + 1, f => f n (Nat.lt_succ_self n) :: collectLt n (fun i hi => f i (Nat.lt_succ_of_lt hi))

theorem mem_collectLt {n : Nat} {f : (i : Nat) → i < n → Nat} {x : Nat} :
    x ∈ collectLt n f ↔ ∃ i, ∃ hi : i < n, f i hi = x := by
  induction n with
  | zero =>
    simp [collectLt]
  | succ n ih =>
    simp only [collectLt, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases he : i = n
      · subst he; exact Or.inl rfl
      · exact Or.inr ⟨i, by omega, rfl⟩

private theorem length_filter_le_self {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> simp <;> omega

private theorem length_filter_le_of_imp {α : Type} (p q : α → Bool) (l : List α)
    (hqp : ∀ x, q x = true → p x = true) :
    (l.filter q).length ≤ (l.filter p).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hqx : q x
    · cases p x <;> simp <;> omega
    · have hpx : p x = true := hqp x hqx
      simp [hpx]; omega

private theorem length_filter_lt_of_mem {α : Type} (p q : α → Bool) (a : α) (l : List α)
    (ha : a ∈ l) (hp : p a = true) (hq : q a = false)
    (hqp : ∀ x, q x = true → p x = true) :
    (l.filter q).length < (l.filter p).length := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    simp only [List.filter_cons]
    rcases ha with rfl | hmem
    · simp only [hp, hq]
      have hle := length_filter_le_of_imp p q xs hqp
      simp; omega
    · have hlt := ih hmem
      cases hqx : q x
      · cases p x <;> simp <;> omega
      · have hpx : p x = true := hqp x hqx
        simp [hpx]; omega

private def memBool (k : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => (x == k) || memBool k xs

private theorem memBool_eq_true (k : Nat) (l : List Nat) : memBool k l = true ↔ k ∈ l := by
  induction l with
  | nil => simp [memBool]
  | cons x xs ih =>
    rw [memBool, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]
    exact or_congr_left eq_comm

/-- Bounded upward search for the smallest natural number `≥ k` not in `l`. -/
def mexFrom (l : List Nat) (k : Nat) : Nat → Nat
  | 0 => k
  | fuel + 1 => if memBool k l then mexFrom l (k + 1) fuel else k

/-- Minimum excluded natural number (`mex`) of a list. -/
def mex (l : List Nat) : Nat :=
  mexFrom l 0 (l.length + 1)

private theorem mexFrom_spec :
    ∀ (fuel : Nat) (l : List Nat) (k : Nat),
      (l.filter (fun x => decide (k ≤ x))).length < fuel →
      mexFrom l k fuel ≥ k ∧
      mexFrom l k fuel ∉ l ∧
      (∀ c, k ≤ c → c < mexFrom l k fuel → c ∈ l)
  | 0, _, _, h => by omega
  | fuel + 1, l, k, h => by
    dsimp [mexFrom]
    cases hc : memBool k l
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnotin : k ∉ l := fun hm => by
        have ht := (memBool_eq_true k l).mpr hm
        rw [hc] at ht; cases ht
      refine ⟨Nat.le_refl k, hnotin, fun c hkc hck => by omega⟩
    · simp only [↓reduceIte]
      have hmem : k ∈ l := (memBool_eq_true k l).mp hc
      have hlt_filt :
          (l.filter (fun x => decide (k + 1 ≤ x))).length <
            (l.filter (fun x => decide (k ≤ x))).length :=
        length_filter_lt_of_mem (fun x => decide (k ≤ x)) (fun x => decide (k + 1 ≤ x))
          k l hmem (by simp) (by simp) (fun x hx => by
            simp only [decide_eq_true_eq] at hx ⊢; omega)
      have hfuel : (l.filter (fun x => decide (k + 1 ≤ x))).length < fuel := by omega
      have ih := mexFrom_spec fuel l (k + 1) hfuel
      refine ⟨by omega, ih.2.1, fun c hkc hcm => ?_⟩
      by_cases heq : c = k
      · subst heq; exact hmem
      · exact ih.2.2 c (by omega) hcm

theorem mex_not_mem (l : List Nat) : mex l ∉ l := by
  have hle := length_filter_le_self (fun x => decide (0 ≤ x)) l
  exact (mexFrom_spec (l.length + 1) l 0 (by omega)).2.1

theorem mem_of_lt_mex {l : List Nat} {c : Nat} (hc : c < mex l) : c ∈ l := by
  have hle := length_filter_le_self (fun x => decide (0 ≤ x)) l
  exact (mexFrom_spec (l.length + 1) l 0 (by omega)).2.2 c (Nat.zero_le c) hc

/-- Unique losing third heap size `F a b` for 3-heap Nim with an unused Pass (`p = true`). -/
def F (a b : Nat) : Nat :=
  if _ : a + b = 0 then 0
  else
    mex (collectLt a (fun i _ => F i b) ++
         collectLt b (fun j _ => F a j) ++
         [a ^^^ b])
termination_by a + b
decreasing_by all_goals omega

theorem F_zero_zero : F 0 0 = 0 := by
  simp [F]

theorem F_eq_mex {a b : Nat} (h : a + b > 0) :
    F a b = mex (collectLt a (fun i _ => F i b) ++
                 collectLt b (fun j _ => F a j) ++
                 [a ^^^ b]) := by
  rw [F]
  split
  · omega
  · rfl

theorem F_ne_left {i a b : Nat} (hi : i < a) : F i b ≠ F a b := by
  have hpos : a + b > 0 := by omega
  rw [F_eq_mex hpos]
  intro heq
  apply mex_not_mem (collectLt a (fun i _ => F i b) ++
    collectLt b (fun j _ => F a j) ++ [a ^^^ b])
  rw [← heq]
  simp only [List.mem_append, mem_collectLt]
  exact Or.inl (Or.inl ⟨i, hi, rfl⟩)

theorem F_ne_right {j a b : Nat} (hj : j < b) : F a j ≠ F a b := by
  have hpos : a + b > 0 := by omega
  rw [F_eq_mex hpos]
  intro heq
  apply mex_not_mem (collectLt a (fun i _ => F i b) ++
    collectLt b (fun j _ => F a j) ++ [a ^^^ b])
  rw [← heq]
  simp only [List.mem_append, mem_collectLt]
  exact Or.inl (Or.inr ⟨j, hj, rfl⟩)

theorem F_ne_xor {a b : Nat} (h : a + b > 0) : F a b ≠ a ^^^ b := by
  rw [F_eq_mex h]
  intro heq
  let l := collectLt a (fun i _ => F i b) ++ collectLt b (fun j _ => F a j) ++ [a ^^^ b]
  have hmem : a ^^^ b ∈ l := by simp [l]
  have hmem' : mex l ∈ l := heq ▸ hmem
  exact mex_not_mem l hmem'

theorem F_minimal {a b c : Nat} (hc : c < F a b) :
    (∃ i < a, F i b = c) ∨ (∃ j < b, F a j = c) ∨ (a + b > 0 ∧ a ^^^ b = c) := by
  by_cases hz : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    rw [F_zero_zero] at hc
    omega
  · have hpos : a + b > 0 := by omega
    rw [F_eq_mex hpos] at hc
    have hmem := mem_of_lt_mex hc
    simp only [List.mem_append, List.mem_singleton, mem_collectLt] at hmem
    rcases hmem with (⟨i, hi, heq⟩ | ⟨j, hj, heq⟩) | heq
    · exact Or.inl ⟨i, hi, heq⟩
    · exact Or.inr (Or.inl ⟨j, hj, heq⟩)
    · exact Or.inr (Or.inr ⟨hpos, heq.symm⟩)

private theorem xor_eq_zero_iff (a b c : Nat) : a ^^^ b ^^^ c = 0 ↔ c = a ^^^ b := by
  constructor
  · intro h
    have h1 := congrArg ((a ^^^ b) ^^^ ·) h
    simpa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using h1
  · intro h
    rw [h, Nat.xor_self]

private theorem losing_true_iff_eq_F_aux :
    ∀ (s a b c : Nat), a + b + c = s → (Losing true a b c ↔ c = F a b) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b c hs
    rw [losing_iff true a b c]
    have h1 : (∀ i < a, ¬ Losing true i b c) ↔ (∀ i < a, c ≠ F i b) := by
      constructor <;> intro h i hi hbad
      · exact h i hi ((ih (i + b + c) (by omega) i b c rfl).mpr hbad)
      · exact h i hi ((ih (i + b + c) (by omega) i b c rfl).mp hbad)
    have h2 : (∀ j < b, ¬ Losing true a j c) ↔ (∀ j < b, c ≠ F a j) := by
      constructor <;> intro h j hj hbad
      · exact h j hj ((ih (a + j + c) (by omega) a j c rfl).mpr hbad)
      · exact h j hj ((ih (a + j + c) (by omega) a j c rfl).mp hbad)
    have h3 : (∀ k < c, ¬ Losing true a b k) ↔ (∀ k < c, k ≠ F a b) := by
      constructor <;> intro h k hk hbad
      · exact h k hk ((ih (a + b + k) (by omega) a b k rfl).mpr hbad)
      · exact h k hk ((ih (a + b + k) (by omega) a b k rfl).mp hbad)
    have h4 : (true = true → a + b + c ≠ 0 → ¬ Losing false a b c) ↔
        (a + b + c ≠ 0 → c ≠ a ^^^ b) := by
      simp only [true_implies, losing_false_iff_xor_zero, xor_eq_zero_iff]
    constructor
    · rintro ⟨ha, hb, hc, hp⟩
      have ha' := h1.mp ha
      have hb' := h2.mp hb
      have hc' := h3.mp hc
      have hp' := h4.mp hp
      rcases Nat.lt_trichotomy c (F a b) with hlt | heq | hgt
      · rcases F_minimal hlt with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨hpos, heq⟩
        · exact absurd rfl (ha' i hi)
        · exact absurd rfl (hb' j hj)
        · exact absurd heq.symm (hp' (by omega))
      · exact heq
      · exact absurd rfl (hc' (F a b) hgt)
    · intro hcf
      subst hcf
      refine ⟨h1.mpr ?_, h2.mpr ?_, h3.mpr ?_, h4.mpr ?_⟩
      · intro i hi heq; exact F_ne_left hi heq.symm
      · intro j hj heq; exact F_ne_right hj heq.symm
      · intro k hk heq; omega
      · intro hne
        by_cases hpos : a + b > 0
        · exact F_ne_xor hpos
        · have ha0 : a = 0 := by omega
          have hb0 : b = 0 := by omega
          subst ha0; subst hb0
          rw [F_zero_zero] at hne
          omega

/-- Main characterization: `Losing true a b c ↔ c = F a b`. -/
theorem losing_true_iff_eq_F (a b c : Nat) : Losing true a b c ↔ c = F a b :=
  losing_true_iff_eq_F_aux (a + b + c) a b c rfl

/-- Symmetry `F a b = F b a`. -/
theorem F_symm (a b : Nat) : F a b = F b a := by
  have h1 : Losing true a b (F a b) := (losing_true_iff_eq_F a b (F a b)).mpr rfl
  have h2 : Losing true b a (F a b) :=
    (losing_swap12 (2 * (a + b + F a b) + (true : Bool).toNat) true a b (F a b) rfl).mp h1
  exact (losing_true_iff_eq_F b a (F a b)).mp h2

#print axioms F
#print axioms losing_true_iff_eq_F
#print axioms F_symm
#print axioms F_ne_left
#print axioms F_ne_right
#print axioms F_ne_xor
#print axioms F_minimal

end PassNim
