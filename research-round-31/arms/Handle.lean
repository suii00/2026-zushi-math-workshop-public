import Mathlib.Data.Nat.Fib.Basic

namespace Handle

/-- 道の上で使うのは、前後の差が中央の値の絶対値から一を引いたもの以上という条件。 -/
def Step (x : ℕ → ℤ) (k : ℕ) : Prop :=
  ∀ i, i+2 ≤ k → x i + |x (i+1)| - 1 ≤ x (i+2)

theorem reverse {x : ℕ → ℤ} {k : ℕ} (h : Step x k) :
    Step (fun i => - x (k-i)) k := by
  intro i hi
  have z := h (k-(i+2)) (by omega)
  rw [show k-(i+2)+1 = k-(i+1) by omega,
      show k-(i+2)+2 = k-i by omega] at z
  simp only [abs_neg]
  omega

/-- 値が三以上の位置から三つ先以降では、フィボナッチ数が下界を与える。 -/
theorem grows {x : ℕ → ℤ} {j k : ℕ} (h : Step x k) (hj : 3 ≤ x j) :
    ∀ t : ℕ, j+3+t ≤ k → 1 + (Nat.fib t : ℤ) ≤ x (j+3+t) := by
  have first : ∀ _ : j+3 ≤ k, 2 ≤ x (j+2) ∧ 1 ≤ x (j+3) := by
    intro hk
    have z := h j (by omega)
    have w := h (j+1) hk
    rw [show j+1+1=j+2 by omega, show j+1+2=j+3 by omega] at w
    rw [abs_eq_max_neg] at z w
    omega
  intro t
  induction t using Nat.twoStepInduction with
  | zero =>
    intro hk
    have u := (first hk).2
    simp only [Nat.fib_zero, Nat.cast_zero, add_zero]
    exact u
  | one =>
    intro hk
    have u := first (by omega)
    have z := h (j+2) hk
    rw [show j+2+1=j+3 by omega, show j+2+2=j+3+1 by omega] at z
    rw [abs_eq_max_neg] at z
    simp only [Nat.fib_one, Nat.cast_one]
    omega
  | more t ht ht' =>
    intro hk
    have u := ht (by omega)
    have v := ht' (by omega)
    have z := h (j+3+t) (by omega)
    rw [abs_eq_max_neg, Nat.add_assoc (j+3) t 1, Nat.add_assoc (j+3) t 2] at z
    rw [Nat.fib_add_two, Nat.cast_add]
    omega

theorem bounded {x : ℕ → ℤ} {k : ℕ} {M : ℤ} (h : Step x k)
    (upper : ∀ i, i ≤ k → x i ≤ M)
    {j t : ℕ} (long : j+3+t ≤ k) (big : M ≤ (Nat.fib t : ℤ)) :
    x j ≤ 2 := by
  by_contra! bad
  have z := grows h (show 3 ≤ x j by omega) t long
  have v := upper (j+3+t) long
  omega

theorem budgets {x : ℕ → ℤ} {k : ℕ} {M Y : ℤ} (h : Step x k)
    (size : ∀ i, i ≤ k → -M ≤ x i ∧ x i ≤ M)
    {t : ℕ} (long : 5+t ≤ k) (big : M ≤ (Nat.fib t : ℤ))
    (first : x 1 ≤ Y ∧ Y ≤ x 1 + 1) :
    x 0 ≤ 2 ∧ Y ≤ 3 ∧ x 0 - Y ≤ 3 ∧ x 0 + Y ≤ 4 ∧ -2 ≤ x (k-1) := by
  have upper : ∀ i, i ≤ k → x i ≤ M := fun i hi => (size i hi).2
  have lower : ∀ i, i ≤ k → - x (k-i) ≤ M := by
    intro i hi
    have z := size (k-i) (by omega)
    omega
  have a := bounded (j := 0) h upper (by omega : 0+3+t ≤ k) big
  have b := bounded (j := 1) h upper (by omega : 1+3+t ≤ k) big
  have c := bounded (j := 2) h upper (by omega : 2+3+t ≤ k) big
  have d := bounded (j := 1) (reverse h) lower (by omega : 1+3+t ≤ k) big
  have z := h 0 (by omega)
  change x 0 + |x 1| - 1 ≤ x 2 at z
  rw [abs_eq_max_neg] at z
  omega

theorem window {a b c d e : ℤ} (ha : a ≤ 2) (hb : b ≤ 2)
    (hc : c ≤ 2) (hd : d ≤ 2) (he : e ≤ 2)
    (u : a + b - 1 ≤ c) (v : b + c - 1 ≤ d) (w : c + d - 1 ≤ e) :
    a + b ≤ 2 := by omega

#print axioms window
#print axioms budgets
#print axioms bounded
#print axioms reverse
#print axioms grows

end Handle
