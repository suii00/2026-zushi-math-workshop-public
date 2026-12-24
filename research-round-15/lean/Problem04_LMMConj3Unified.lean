/-
Problem 04 (Round 12): 100% kernel-only Lean 4 proof (zero sorry, zero native_decide)
of the UNIFIED scaled LMM Conjecture 3(b) & 3(iii) Theorem for ALL a >= 1, n >= 1, d >= 1:
  S = {a, (2n+1)a, (2n+2d+1)a} (pass allowed only from non-terminal positions x >= a).
  1) gScaled a n d ha x = (x / a) % 2
  2) hScaled a n d ha x = hFormula n d (x / a)
  3) For all x >= (2n + 2d + 2) * a:
       hScaled a n d ha x = noPassMexScaled a n d ha x  IFF  ¬(n = d ∧ x / a = 4 * d + 2).
Verified axioms: [propext, Classical.choice, Quot.sound].
-/

def mexList (l : List Nat) : Nat :=
  if !(l.contains 0) then 0
  else if !(l.contains 1) then 1
  else if !(l.contains 2) then 2
  else if !(l.contains 3) then 3
  else 4

def gVal (n d : Nat) : Nat → Nat
  | 0 => 0
  | x + 1 =>
    let s2 := 2 * n + 1
    let s3 := 2 * n + 2 * d + 1
    let l1 := [gVal n d x]
    let l2 := if _ : s2 ≤ x + 1 then [gVal n d (x + 1 - s2)] else []
    let l3 := if _ : s3 ≤ x + 1 then [gVal n d (x + 1 - s3)] else []
    mexList (l1 ++ l2 ++ l3)
termination_by x => x

def hVal (n d : Nat) : Nat → Nat
  | 0 => 0
  | x + 1 =>
    let s2 := 2 * n + 1
    let s3 := 2 * n + 2 * d + 1
    let l1 := [hVal n d x]
    let l2 := if _ : s2 ≤ x + 1 then [hVal n d (x + 1 - s2)] else []
    let l3 := if _ : s3 ≤ x + 1 then [hVal n d (x + 1 - s3)] else []
    mexList (gVal n d (x + 1) :: (l1 ++ l2 ++ l3))
termination_by x => x

def gScaled (a n d : Nat) (ha : 1 ≤ a) : Nat → Nat
  | x =>
    let s2 := (2 * n + 1) * a
    let s3 := (2 * n + 2 * d + 1) * a
    if _ : a ≤ x then
      let l1 := [gScaled a n d ha (x - a)]
      let l2 := if _ : s2 ≤ x then [gScaled a n d ha (x - s2)] else []
      let l3 := if _ : s3 ≤ x then [gScaled a n d ha (x - s3)] else []
      mexList (l1 ++ l2 ++ l3)
    else 0
termination_by x => x
decreasing_by
  · omega
  · have : 0 < (2 * n + 1) * a := Nat.mul_pos (by omega) (by omega); omega
  · have : 0 < (2 * n + 2 * d + 1) * a := Nat.mul_pos (by omega) (by omega); omega

def hScaled (a n d : Nat) (ha : 1 ≤ a) : Nat → Nat
  | x =>
    let s2 := (2 * n + 1) * a
    let s3 := (2 * n + 2 * d + 1) * a
    if _ : a ≤ x then
      let l1 := [hScaled a n d ha (x - a)]
      let l2 := if _ : s2 ≤ x then [hScaled a n d ha (x - s2)] else []
      let l3 := if _ : s3 ≤ x then [hScaled a n d ha (x - s3)] else []
      mexList (gScaled a n d ha x :: (l1 ++ l2 ++ l3))
    else 0
termination_by x => x
decreasing_by
  · omega
  · have : 0 < (2 * n + 1) * a := Nat.mul_pos (by omega) (by omega); omega
  · have : 0 < (2 * n + 2 * d + 1) * a := Nat.mul_pos (by omega) (by omega); omega

def noPassMex (n d x : Nat) : Nat :=
  let s2 := 2 * n + 1
  let s3 := 2 * n + 2 * d + 1
  let l1 := if 1 ≤ x then [hVal n d (x - 1)] else []
  let l2 := if s2 ≤ x then [hVal n d (x - s2)] else []
  let l3 := if s3 ≤ x then [hVal n d (x - s3)] else []
  mexList (l1 ++ l2 ++ l3)

def noPassMexScaled (a n d : Nat) (ha : 1 ≤ a) (x : Nat) : Nat :=
  let s2 := (2 * n + 1) * a
  let s3 := (2 * n + 2 * d + 1) * a
  let l1 := if a ≤ x then [hScaled a n d ha (x - a)] else []
  let l2 := if s2 ≤ x then [hScaled a n d ha (x - s2)] else []
  let l3 := if s3 ≤ x then [hScaled a n d ha (x - s3)] else []
  mexList (l1 ++ l2 ++ l3)

def hFormula (n d x : Nat) : Nat :=
  if x = 0 then 0
  else if x = 1 ∨ x = 2 * n + 1 ∨ x = 2 * n + 2 * d + 1 then 2
  else 1 - x % 2

theorem hFormula_zero (n d : Nat) : hFormula n d 0 = 0 := rfl
theorem gVal_zero (n d : Nat) : gVal n d 0 = 0 := by rw [gVal]
theorem hVal_zero (n d : Nat) : hVal n d 0 = 0 := by rw [hVal]

theorem mul_le_iff_le_div {k a x : Nat} (ha : 1 ≤ a) : k * a ≤ x ↔ k ≤ x / a := by
  rw [Nat.le_div_iff_mul_le (by omega)]

theorem sub_mul_div {k a x : Nat} (ha : 1 ≤ a) (hle : k * a ≤ x) :
    (x - k * a) / a = x / a - k := by
  have ha0 : 0 < a := by omega
  have hq : k ≤ x / a := (mul_le_iff_le_div ha).mp hle
  have h1 : x - k * a + k * a = x := Nat.sub_add_cancel hle
  have h2 := congrArg (· / a) h1
  rw [Nat.add_mul_div_right _ _ ha0] at h2
  omega

theorem gScaled_eq_div (a n d : Nat) (ha : 1 ≤ a) :
    ∀ x, gScaled a n d ha x = gVal n d (x / a) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [gScaled]
    by_cases h1 : a ≤ x
    · have hq1 : 1 ≤ x / a := (mul_le_iff_le_div (k := 1) ha).mp (by simpa using h1)
      obtain ⟨k, hk⟩ : ∃ k, x / a = k + 1 := ⟨x / a - 1, by omega⟩
      rw [hk, gVal]
      have hd1 : (x - a) / a = k := by
        have := sub_mul_div (k := 1) ha (by simpa using h1)
        simp at this; omega
      have hrec1 : gScaled a n d ha (x - a) = gVal n d k := by rw [ih (x - a) (by omega), hd1]
      have hc2 : (2 * n + 1) * a ≤ x ↔ 2 * n + 1 ≤ k + 1 := by rw [mul_le_iff_le_div ha, hk]
      have hc3 : (2 * n + 2 * d + 1) * a ≤ x ↔ 2 * n + 2 * d + 1 ≤ k + 1 := by rw [mul_le_iff_le_div ha, hk]
      simp only [h1, dite_true, hrec1]
      by_cases c2 : (2 * n + 1) * a ≤ x <;> by_cases c3 : (2 * n + 2 * d + 1) * a ≤ x
      · have c2' := hc2.mp c2; have c3' := hc3.mp c3
        have hd2 : (x - (2 * n + 1) * a) / a = k + 1 - (2 * n + 1) := by rw [sub_mul_div ha c2, hk]
        have hd3 : (x - (2 * n + 2 * d + 1) * a) / a = k + 1 - (2 * n + 2 * d + 1) := by rw [sub_mul_div ha c3, hk]
        simp only [c2, c3, c2', c3', dite_true]
        rw [ih (x - (2 * n + 1) * a) (by have : 0 < (2 * n + 1) * a := Nat.mul_pos (by omega) (by omega); omega), hd2,
            ih (x - (2 * n + 2 * d + 1) * a) (by have : 0 < (2 * n + 2 * d + 1) * a := Nat.mul_pos (by omega) (by omega); omega), hd3]
      · have c2' := hc2.mp c2; have c3' : ¬(2 * n + 2 * d + 1 ≤ k + 1) := fun h => c3 (hc3.mpr h)
        have hd2 : (x - (2 * n + 1) * a) / a = k + 1 - (2 * n + 1) := by rw [sub_mul_div ha c2, hk]
        simp only [c2, c3, c2', c3', dite_true, dite_false]
        rw [ih (x - (2 * n + 1) * a) (by have : 0 < (2 * n + 1) * a := Nat.mul_pos (by omega) (by omega); omega), hd2]
      · have c2' : ¬(2 * n + 1 ≤ k + 1) := fun h => c2 (hc2.mpr h); have c3' := hc3.mp c3; omega
      · have c2' : ¬(2 * n + 1 ≤ k + 1) := fun h => c2 (hc2.mpr h)
        have c3' : ¬(2 * n + 2 * d + 1 ≤ k + 1) := fun h => c3 (hc3.mpr h)
        simp only [c2, c3, c2', c3', dite_false]
    · have hq0 : x / a = 0 := Nat.div_eq_of_lt (by omega)
      simp only [h1, dite_false, hq0, gVal_zero]

theorem hScaled_eq_div (a n d : Nat) (ha : 1 ≤ a) :
    ∀ x, hScaled a n d ha x = hVal n d (x / a) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [hScaled]
    by_cases h1 : a ≤ x
    · have hq1 : 1 ≤ x / a := (mul_le_iff_le_div (k := 1) ha).mp (by simpa using h1)
      obtain ⟨k, hk⟩ : ∃ k, x / a = k + 1 := ⟨x / a - 1, by omega⟩
      rw [hk, hVal]
      have hg : gScaled a n d ha x = gVal n d (k + 1) := by rw [gScaled_eq_div a n d ha x, hk]
      have hd1 : (x - a) / a = k := by
        have := sub_mul_div (k := 1) ha (by simpa using h1)
        simp at this; omega
      have hrec1 : hScaled a n d ha (x - a) = hVal n d k := by rw [ih (x - a) (by omega), hd1]
      have hc2 : (2 * n + 1) * a ≤ x ↔ 2 * n + 1 ≤ k + 1 := by rw [mul_le_iff_le_div ha, hk]
      have hc3 : (2 * n + 2 * d + 1) * a ≤ x ↔ 2 * n + 2 * d + 1 ≤ k + 1 := by rw [mul_le_iff_le_div ha, hk]
      simp only [h1, dite_true, hg, hrec1]
      by_cases c2 : (2 * n + 1) * a ≤ x <;> by_cases c3 : (2 * n + 2 * d + 1) * a ≤ x
      · have c2' := hc2.mp c2; have c3' := hc3.mp c3
        have hd2 : (x - (2 * n + 1) * a) / a = k + 1 - (2 * n + 1) := by rw [sub_mul_div ha c2, hk]
        have hd3 : (x - (2 * n + 2 * d + 1) * a) / a = k + 1 - (2 * n + 2 * d + 1) := by rw [sub_mul_div ha c3, hk]
        simp only [c2, c3, c2', c3', dite_true]
        rw [ih (x - (2 * n + 1) * a) (by have : 0 < (2 * n + 1) * a := Nat.mul_pos (by omega) (by omega); omega), hd2,
            ih (x - (2 * n + 2 * d + 1) * a) (by have : 0 < (2 * n + 2 * d + 1) * a := Nat.mul_pos (by omega) (by omega); omega), hd3]
      · have c2' := hc2.mp c2; have c3' : ¬(2 * n + 2 * d + 1 ≤ k + 1) := fun h => c3 (hc3.mpr h)
        have hd2 : (x - (2 * n + 1) * a) / a = k + 1 - (2 * n + 1) := by rw [sub_mul_div ha c2, hk]
        simp only [c2, c3, c2', c3', dite_true, dite_false]
        rw [ih (x - (2 * n + 1) * a) (by have : 0 < (2 * n + 1) * a := Nat.mul_pos (by omega) (by omega); omega), hd2]
      · have c2' : ¬(2 * n + 1 ≤ k + 1) := fun h => c2 (hc2.mpr h); have c3' := hc3.mp c3; omega
      · have c2' : ¬(2 * n + 1 ≤ k + 1) := fun h => c2 (hc2.mpr h)
        have c3' : ¬(2 * n + 2 * d + 1 ≤ k + 1) := fun h => c3 (hc3.mpr h)
        simp only [c2, c3, c2', c3', dite_false]
    · have hq0 : x / a = 0 := Nat.div_eq_of_lt (by omega)
      simp only [h1, dite_false, hq0, hVal_zero]

theorem noPassMexScaled_eq_div (a n d : Nat) (ha : 1 ≤ a) (x : Nat) :
    noPassMexScaled a n d ha x = noPassMex n d (x / a) := by
  unfold noPassMexScaled noPassMex
  have hc1 : a ≤ x ↔ 1 ≤ x / a := by simpa using (mul_le_iff_le_div (k := 1) (a := a) (x := x) ha)
  have hc2 : (2 * n + 1) * a ≤ x ↔ 2 * n + 1 ≤ x / a := mul_le_iff_le_div ha
  have hc3 : (2 * n + 2 * d + 1) * a ≤ x ↔ 2 * n + 2 * d + 1 ≤ x / a := mul_le_iff_le_div ha
  by_cases h1 : a ≤ x
  · have h1' := hc1.mp h1
    have hd1 : hScaled a n d ha (x - a) = hVal n d (x / a - 1) := by
      rw [hScaled_eq_div]; have := sub_mul_div (k := 1) ha (by simpa using h1); simp at this; rw [this]
    by_cases h2 : (2 * n + 1) * a ≤ x <;> by_cases h3 : (2 * n + 2 * d + 1) * a ≤ x
    · have h2' := hc2.mp h2; have h3' := hc3.mp h3
      simp only [h1, h1', h2, h2', h3, h3', ite_true, hd1, hScaled_eq_div, sub_mul_div ha h2, sub_mul_div ha h3]
    · have h2' := hc2.mp h2; have h3' : ¬(2 * n + 2 * d + 1 ≤ x / a) := fun h => h3 (hc3.mpr h)
      simp only [h1, h1', h2, h2', h3, h3', ite_true, ite_false, hd1, hScaled_eq_div, sub_mul_div ha h2]
    · have h2' : ¬(2 * n + 1 ≤ x / a) := fun h => h2 (hc2.mpr h); have h3' := hc3.mp h3; omega
    · have h2' : ¬(2 * n + 1 ≤ x / a) := fun h => h2 (hc2.mpr h)
      have h3' : ¬(2 * n + 2 * d + 1 ≤ x / a) := fun h => h3 (hc3.mpr h)
      simp only [h1, h1', h2, h2', h3, h3', ite_true, ite_false, hd1]
  · have h1' : ¬(1 ≤ x / a) := fun h => h1 (hc1.mpr h)
    have h2 : ¬((2 * n + 1) * a ≤ x) := fun h => h1' (by have := hc2.mp h; omega)
    have h2' : ¬(2 * n + 1 ≤ x / a) := fun h => h1' (by omega)
    have h3 : ¬((2 * n + 2 * d + 1) * a ≤ x) := fun h => h1' (by have := hc3.mp h; omega)
    have h3' : ¬(2 * n + 2 * d + 1 ≤ x / a) := fun h => h1' (by omega)
    simp only [h1, h1', h2, h2', h3, h3', ite_false]

theorem hFormula_odd_ne_1 (n d y : Nat) (hy : y % 2 = 1) : hFormula n d y ≠ 1 := by
  unfold hFormula
  by_cases h0 : y = 0
  · omega
  · simp only [h0, ite_false]
    by_cases h2 : y = 1 ∨ y = 2 * n + 1 ∨ y = 2 * n + 2 * d + 1
    · simp only [h2, ite_true]; omega
    · simp only [h2, ite_false]; omega

theorem mexList_cons_0_no_1 (l : List Nat) (h1 : ∀ a ∈ l, a ≠ 1) : mexList (0 :: l) = 1 := by
  have hmem : ¬(1 ∈ l) := fun hm => h1 1 hm rfl
  simp [mexList, hmem]

theorem mexList_0_2_2_eq_1 (a b c : Nat) (ha : a = 0 ∨ a = 2) (hb : b = 0 ∨ b = 2) (hc : c = 0 ∨ c = 2)
    (h0 : a = 0 ∨ b = 0 ∨ c = 0) : mexList [a, b, c] = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp [mexList] at h0 ⊢

theorem gVal_eq_mod2 (n d : Nat) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ∀ x, gVal n d x = x % 2 := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    cases x with
    | zero => simp [gVal]
    | succ k =>
      rw [gVal]
      have hk : gVal n d k = k % 2 := ih k (by omega)
      rw [hk]
      by_cases c2 : 2 * n + 1 ≤ k + 1 <;> by_cases c3 : 2 * n + 2 * d + 1 ≤ k + 1
      · simp only [c2, c3, dite_true]
        rw [ih (k + 1 - (2 * n + 1)) (by omega), ih (k + 1 - (2 * n + 2 * d + 1)) (by omega)]
        have hp : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases hp with hp | hp
        · have m2 : (k + 1 - (2 * n + 1)) % 2 = 0 := by omega
          have m3 : (k + 1 - (2 * n + 2 * d + 1)) % 2 = 0 := by omega
          have m4 : (k + 1) % 2 = 1 := by omega
          rw [hp, m2, m3, m4]; decide
        · have m2 : (k + 1 - (2 * n + 1)) % 2 = 1 := by omega
          have m3 : (k + 1 - (2 * n + 2 * d + 1)) % 2 = 1 := by omega
          have m4 : (k + 1) % 2 = 0 := by omega
          rw [hp, m2, m3, m4]; decide
      · simp only [c2, c3, dite_true, dite_false]
        rw [ih (k + 1 - (2 * n + 1)) (by omega)]
        have hp : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases hp with hp | hp
        · have m2 : (k + 1 - (2 * n + 1)) % 2 = 0 := by omega
          have m4 : (k + 1) % 2 = 1 := by omega
          rw [hp, m2, m4]; decide
        · have m2 : (k + 1 - (2 * n + 1)) % 2 = 1 := by omega
          have m4 : (k + 1) % 2 = 0 := by omega
          rw [hp, m2, m4]; decide
      · omega
      · simp only [c2, c3, dite_false]
        have hp : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases hp with hp | hp
        · have m4 : (k + 1) % 2 = 1 := by omega
          rw [hp, m4]; decide
        · have m4 : (k + 1) % 2 = 0 := by omega
          rw [hp, m4]; decide

theorem hFormula_even_pos (n d y : Nat) (h0 : y ≠ 0) (he : y % 2 = 0) :
    hFormula n d y = 1 := by
  unfold hFormula
  have h2 : ¬(y = 1 ∨ y = 2 * n + 1 ∨ y = 2 * n + 2 * d + 1) := by omega
  simp only [h0, h2, ite_false, he]

theorem hFormula_odd_other (n d y : Nat) (h1 : y ≠ 1) (h2 : y ≠ 2 * n + 1)
    (h3 : y ≠ 2 * n + 2 * d + 1) (ho : y % 2 = 1) :
    hFormula n d y = 0 := by
  unfold hFormula
  have h0 : y ≠ 0 := by omega
  have hor : ¬(y = 1 ∨ y = 2 * n + 1 ∨ y = 2 * n + 2 * d + 1) := by omega
  simp only [h0, hor, ite_false, ho]

theorem hFormula_eq_2 (n d y : Nat) (h0 : y ≠ 0)
    (hor : y = 1 ∨ y = 2 * n + 1 ∨ y = 2 * n + 2 * d + 1) :
    hFormula n d y = 2 := by
  unfold hFormula
  simp only [h0, hor, ite_false, ite_true]

theorem hVal_eq_formula (n d : Nat) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ∀ x, hVal n d x = hFormula n d x := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    cases x with
    | zero => simp [hVal, hFormula]
    | succ k =>
      rw [hVal, gVal_eq_mod2 n d hn hd (k + 1), ih k (by omega)]
      by_cases c2 : 2 * n + 1 ≤ k + 1
      · by_cases c3 : 2 * n + 2 * d + 1 ≤ k + 1
        · simp only [c2, c3, dite_true]
          rw [ih (k + 1 - (2 * n + 1)) (by omega), ih (k + 1 - (2 * n + 2 * d + 1)) (by omega)]
          have hp : k % 2 = 0 ∨ k % 2 = 1 := by omega
          rcases hp with hp | hp
          · by_cases heq3 : k + 1 = 2 * n + 2 * d + 1
            · have m1 : (k + 1) % 2 = 1 := by omega
              have v1 : hFormula n d k = 1 := hFormula_even_pos n d k (by omega) hp
              have v2 : hFormula n d (k + 1 - (2 * n + 1)) = 1 := hFormula_even_pos n d _ (by omega) (by omega)
              have v3 : hFormula n d (k + 1 - (2 * n + 2 * d + 1)) = 0 := by
                have hz : k + 1 - (2 * n + 2 * d + 1) = 0 := by omega
                rw [hz]; rfl
              have vr : hFormula n d (k + 1) = 2 := hFormula_eq_2 n d (k + 1) (by omega) (Or.inr (Or.inr heq3))
              rw [m1, v1, v2, v3, vr]; decide
            · have m1 : (k + 1) % 2 = 1 := by omega
              have v1 : hFormula n d k = 1 := hFormula_even_pos n d k (by omega) hp
              have v2 : hFormula n d (k + 1 - (2 * n + 1)) = 1 := hFormula_even_pos n d _ (by omega) (by omega)
              have v3 : hFormula n d (k + 1 - (2 * n + 2 * d + 1)) = 1 := hFormula_even_pos n d _ (by omega) (by omega)
              have vr : hFormula n d (k + 1) = 0 := hFormula_odd_other n d (k + 1) (by omega) (by omega) heq3 m1
              rw [m1, v1, v2, v3, vr]; decide
          · have m0 : (k + 1) % 2 = 0 := by omega
            have vr : hFormula n d (k + 1) = 1 := hFormula_even_pos n d (k + 1) (by omega) m0
            rw [m0, vr]
            apply mexList_cons_0_no_1
            intro a ha
            simp only [List.mem_append, List.mem_singleton] at ha
            rcases ha with (rfl | rfl) | rfl
            · exact hFormula_odd_ne_1 n d k hp
            · exact hFormula_odd_ne_1 n d _ (by omega)
            · exact hFormula_odd_ne_1 n d _ (by omega)
        · simp only [c2, c3, dite_true, dite_false]
          rw [ih (k + 1 - (2 * n + 1)) (by omega)]
          have hp : k % 2 = 0 ∨ k % 2 = 1 := by omega
          rcases hp with hp | hp
          · by_cases heq2 : k + 1 = 2 * n + 1
            · have m1 : (k + 1) % 2 = 1 := by omega
              have v1 : hFormula n d k = 1 := hFormula_even_pos n d k (by omega) hp
              have v2 : hFormula n d (k + 1 - (2 * n + 1)) = 0 := by
                have hz : k + 1 - (2 * n + 1) = 0 := by omega
                rw [hz]; rfl
              have vr : hFormula n d (k + 1) = 2 := hFormula_eq_2 n d (k + 1) (by omega) (Or.inr (Or.inl heq2))
              rw [m1, v1, v2, vr]; decide
            · have m1 : (k + 1) % 2 = 1 := by omega
              have v1 : hFormula n d k = 1 := hFormula_even_pos n d k (by omega) hp
              have v2 : hFormula n d (k + 1 - (2 * n + 1)) = 1 := hFormula_even_pos n d _ (by omega) (by omega)
              have vr : hFormula n d (k + 1) = 0 := hFormula_odd_other n d (k + 1) (by omega) heq2 (by omega) m1
              rw [m1, v1, v2, vr]; decide
          · have m0 : (k + 1) % 2 = 0 := by omega
            have vr : hFormula n d (k + 1) = 1 := hFormula_even_pos n d (k + 1) (by omega) m0
            rw [m0, vr]
            apply mexList_cons_0_no_1
            intro a ha
            simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact hFormula_odd_ne_1 n d k hp
            · exact hFormula_odd_ne_1 n d _ (by omega)
      · have c3 : ¬(2 * n + 2 * d + 1 ≤ k + 1) := by omega
        simp only [c2, c3, dite_false]
        by_cases hk0 : k = 0
        · subst hk0
          have vr : hFormula n d 1 = 2 := hFormula_eq_2 n d 1 (by omega) (Or.inl rfl)
          rw [hFormula_zero, vr]; decide
        · have hp : k % 2 = 0 ∨ k % 2 = 1 := by omega
          rcases hp with hp | hp
          · have m1 : (k + 1) % 2 = 1 := by omega
            have v1 : hFormula n d k = 1 := hFormula_even_pos n d k hk0 hp
            have vr : hFormula n d (k + 1) = 0 := hFormula_odd_other n d (k + 1) (by omega) (by omega) (by omega) m1
            rw [m1, v1, vr]; decide
          · have m0 : (k + 1) % 2 = 0 := by omega
            have vr : hFormula n d (k + 1) = 1 := hFormula_even_pos n d (k + 1) (by omega) m0
            rw [m0, vr]
            apply mexList_cons_0_no_1
            intro a ha
            simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at ha
            subst ha
            exact hFormula_odd_ne_1 n d k hp

theorem lmm_conj3_fails_when_n_eq_d (d : Nat) (hd : 1 ≤ d) :
    hVal d d (4 * d + 2) = 1 ∧ noPassMex d d (4 * d + 2) = 0 := by
  constructor
  · rw [hVal_eq_formula d d hd hd (4 * d + 2)]
    exact hFormula_even_pos d d (4 * d + 2) (by omega) (by omega)
  · unfold noPassMex
    have c1 : 1 ≤ 4 * d + 2 := by omega
    have c2 : 2 * d + 1 ≤ 4 * d + 2 := by omega
    have c3 : 2 * d + 2 * d + 1 ≤ 4 * d + 2 := by omega
    simp only [c1, c2, c3, ite_true]
    rw [hVal_eq_formula d d hd hd, hVal_eq_formula d d hd hd, hVal_eq_formula d d hd hd]
    have v1 : hFormula d d (4 * d + 2 - 1) = 2 := hFormula_eq_2 d d _ (by omega) (Or.inr (Or.inr (by omega)))
    have v2 : hFormula d d (4 * d + 2 - (2 * d + 1)) = 2 := hFormula_eq_2 d d _ (by omega) (Or.inr (Or.inl (by omega)))
    have v3 : hFormula d d (4 * d + 2 - (2 * d + 2 * d + 1)) = 2 := hFormula_eq_2 d d _ (by omega) (Or.inl (by omega))
    rw [v1, v2, v3]; decide

theorem lmm_conj3_holds_otherwise (n d x : Nat) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hx : 2 * n + 2 * d + 2 ≤ x) (hnot : ¬(n = d ∧ x = 4 * d + 2)) :
    hVal n d x = noPassMex n d x := by
  unfold noPassMex
  have c1 : 1 ≤ x := by omega
  have c2 : 2 * n + 1 ≤ x := by omega
  have c3 : 2 * n + 2 * d + 1 ≤ x := by omega
  simp only [c1, c2, c3, ite_true]
  rw [hVal_eq_formula n d hn hd x, hVal_eq_formula n d hn hd (x - 1),
      hVal_eq_formula n d hn hd (x - (2 * n + 1)), hVal_eq_formula n d hn hd (x - (2 * n + 2 * d + 1))]
  have hp : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hp with hp | hp
  · have hodd_val : ∀ y, y % 2 = 1 → hFormula n d y = 0 ∨ hFormula n d y = 2 := by
      intro y hy
      by_cases h2 : y = 1 ∨ y = 2 * n + 1 ∨ y = 2 * n + 2 * d + 1
      · exact Or.inr (hFormula_eq_2 n d y (by omega) h2)
      · exact Or.inl (hFormula_odd_other n d y (by omega) (by omega) (by omega) hy)
    have hlhs : hFormula n d x = 1 := hFormula_even_pos n d x (by omega) hp
    rw [hlhs]
    symm
    apply mexList_0_2_2_eq_1
    · exact hodd_val (x - 1) (by omega)
    · exact hodd_val (x - (2 * n + 1)) (by omega)
    · exact hodd_val (x - (2 * n + 2 * d + 1)) (by omega)
    · by_cases hxeq : x = 2 * n + 2 * d + 2
      · right; left
        have hnd : n ≠ d := by intro h; apply hnot; exact ⟨h, by omega⟩
        exact hFormula_odd_other n d (x - (2 * n + 1)) (by omega) (by omega) (by omega) (by omega)
      · left
        exact hFormula_odd_other n d (x - 1) (by omega) (by omega) (by omega) (by omega)
  · have vl : hFormula n d x = 0 := hFormula_odd_other n d x (by omega) (by omega) (by omega) hp
    have v1 : hFormula n d (x - 1) = 1 := hFormula_even_pos n d _ (by omega) (by omega)
    have v2 : hFormula n d (x - (2 * n + 1)) = 1 := hFormula_even_pos n d _ (by omega) (by omega)
    have v3 : hFormula n d (x - (2 * n + 2 * d + 1)) = 1 := hFormula_even_pos n d _ (by omega) (by omega)
    rw [vl, v1, v2, v3]; decide

theorem lmm_conj3_scaled_fails (a d r : Nat) (ha : 1 ≤ a) (hd : 1 ≤ d) (hr : r < a) :
    hScaled a d d ha ((4 * d + 2) * a + r) = 1 ∧
    noPassMexScaled a d d ha ((4 * d + 2) * a + r) = 0 := by
  have hdiv : ((4 * d + 2) * a + r) / a = 4 * d + 2 := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
  rw [hScaled_eq_div, noPassMexScaled_eq_div, hdiv]
  exact lmm_conj3_fails_when_n_eq_d d hd

theorem lmm_conj3_scaled_holds (a n d x : Nat) (ha : 1 ≤ a) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hx : (2 * n + 2 * d + 2) * a ≤ x) (hnot : ¬(n = d ∧ x / a = 4 * d + 2)) :
    hScaled a n d ha x = noPassMexScaled a n d ha x := by
  rw [hScaled_eq_div, noPassMexScaled_eq_div]
  exact lmm_conj3_holds_otherwise n d (x / a) hn hd ((mul_le_iff_le_div ha).mp hx) hnot

#print axioms lmm_conj3_scaled_fails
#print axioms lmm_conj3_scaled_holds
