import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Two accounting arguments for Dyadic.md. No graph generation or complexity
    assumptions. The first lemma takes one chain unit as the unit of mass. -/
namespace DyadicRun

structure Link where
  left : ℕ
  right : ℕ
  demand : ℕ
  count : ℕ

def balanced : ℕ → List Link → Prop
  | _, [] => True
  | prev, a :: tail =>
    (prev + a.left) % 2 = 0 ∧ 0 < a.demand ∧ a.demand % 2 = 0 ∧
    a.left + a.right = a.demand * a.count ∧ balanced a.right tail

def wanted (l : List Link) := (l.map Link.demand).sum
def actual (l : List Link) := (l.map fun a => a.demand * a.count).sum

theorem chain (l : List Link) (prev : ℕ)
    (p : prev % 2 = 1) (h : balanced prev l) :
    wanted l ≤ actual l ∧ (actual l = wanted l → ∀ a ∈ l, a.count = 1) := by
  induction l generalizing prev with
  | nil => simp [wanted, actual]
  | cons a l ih =>
    obtain ⟨even, pos, ev, ha, tail⟩ := h
    have he : (a.left + a.right) % 2 = 0 := by
      rw [ha, Nat.mul_mod, ev]
      simp
    have hn : 1 ≤ a.count := by
      by_contra! hz
      rw [show a.count = 0 by omega, Nat.mul_zero] at ha
      omega
    have lo : a.demand ≤ a.demand * a.count := by
      simpa using Nat.mul_le_mul_left a.demand hn
    obtain ⟨low, eq⟩ := ih a.right (by omega) tail
    rw [show wanted (a :: l) = a.demand + wanted l by simp [wanted],
        show actual (a :: l) = a.demand * a.count + actual l by simp [actual]]
    refine ⟨by omega, ?_⟩
    intro htot b hb
    rcases List.mem_cons.mp hb with hsame | hmem
    · subst b
      by_contra heq
      have hh : 2 ≤ a.count := by omega
      have hmul := Nat.mul_le_mul_left a.demand hh
      omega
    · exact eq (by omega) b hmem

open Finset
variable {C J : Type} [Fintype C] [Fintype J]

/-- The initial mass H - q j at each B exceeds what can remain there or
    in a dead end. excess c j is incoming payment beyond q j. The Z chain
    can collect at most D plus the net amount released by the old accounts.
    waste includes unspent initial selector mass and stranded chain mass. -/
theorem settlement (H E Q D z waste : ℤ) (q : J → ℤ)
    (delta : C → ℤ) (excess count : C → J → ℤ)
    (hH : 0 < H) (hE : E < Q) (gap : E + D < H)
    (nonneg : 0 ≤ z) (hw : 0 ≤ waste)
    (paid : ∀ c j, 0 ≤ q j + excess c j)
    (rest : ∀ c j, 0 ≤ H + excess c j - H * count c j ∧
                       H + excess c j - H * count c j < H - q j)
    (bound : ∀ c, delta c + (∑ j, excess c j) ≤ E)
    (cut : ∀ c, Q ∣ delta c)
    (chainMax : z + waste ≤ D + ∑ c, delta c)
    (target : D + (∑ _c : C, ∑ _j : J, H) ≤
               z + ∑ c, ∑ j, H * count c j) :
    (∀ c j, count c j = 1) ∧ (∀ c, delta c = 0) ∧ z = D ∧ waste = 0 := by
  classical
  have once (c : C) (j : J) : 1 ≤ count c j := by
    have hp : 0 < H * count c j := by linarith [(rest c j).2, paid c j]
    by_contra! hn
    have h0 : count c j ≤ 0 := by omega
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hH.le h0)) hp
  have extra (c : C) (j : J) : 0 ≤ excess c j := by
    linarith [(rest c j).1, mul_le_mul_of_nonneg_left (once c j) hH.le]
  have sign (c : C) : delta c ≤ 0 := by
    by_contra! hp
    have hm := Int.le_of_dvd hp (cut c)
    have he : 0 ≤ ∑ j, excess c j := sum_nonneg fun j _ => extra c j
    linarith [bound c]
  have inc (c : C) : (∑ t, delta t) ≤ delta c := by
    have hl := single_le_sum (f := fun t => -delta t)
      (fun t _ => neg_nonneg.mpr (sign t)) (mem_univ c)
    rw [sum_neg_distrib] at hl
    omega
  have exactly (c : C) (j : J) : count c j = 1 := by
    by_contra hn
    have lo : 2 ≤ count c j := by have := once c j; omega
    have hi := single_le_sum (f := excess c) (fun t _ => extra c t) (mem_univ j)
    linarith [bound c, inc c, (rest c j).1, mul_le_mul_of_nonneg_left lo hH.le]
  simp_rw [exactly, mul_one] at target
  have neg : (∑ c, delta c) ≤ 0 := sum_nonpos fun c _ => sign c
  exact ⟨exactly, fun c => by have := inc c; have := sign c; omega,
    by omega, by omega⟩

#print axioms chain
#print axioms settlement
end DyadicRun
