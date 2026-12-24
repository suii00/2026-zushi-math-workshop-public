import Lean

namespace CentralDefect

/-- Length-2hp factors of the regular side, using exactly q complete periods. -/
def phases (p q : Nat) : Nat :=
  (q - 1) / 2 * p + (if q % 2 = 0 then 1 else 0)

/-- Additional mixed factors when both sides of the exceptional run are present. -/
def added (p l r : Nat) : Nat := if l = 0 ∨ r = 0 then 0 else p

private theorem coefficient (l r : Nat) (hm : 3 ≤ l + r) :
    l + r + (if max l r % 2 = 0 then 0 else 1) ≤
      4 * ((max l r - 1) / 2 + (if l = 0 ∨ r = 0 then 0 else 1)) := by
  rcases Nat.le_total l r with h | h
  · rw [Nat.max_eq_right h]
    split <;> split <;> omega
  · rw [Nat.max_eq_left h]
    split <;> split <;> omega

theorem mixed_bound (p l r : Nat) (hp : 2 ≤ p) (hm : 3 ≤ l + r) :
    (l + r) * p + 2 ≤ 4 * (phases p (max l r) + added p l r) := by
  have h := Nat.mul_le_mul_right p (coefficient l r hm)
  by_cases he : l = 0 ∨ r = 0 <;> by_cases hv : max l r % 2 = 0 <;>
    simp [phases, added, he, hv, Nat.add_mul, Nat.mul_assoc, Nat.mul_add] at h ⊢ <;> omega

/-- Arithmetic lower bound for the sum of the four disjoint sets of literal factors
    in the proof. The hypothesis on n gives the length of the word. -/
theorem all_positions (a b s t m j n : Nat)
    (ha : 0 < a) (hb : 0 < b) (hm : 4 ≤ m) (hj : 1 ≤ j) (hjm : j ≤ m)
    (hn : n = (m - 1) * (a + b) + b + 1 + s + t) :
    let l := j - 1
    let r := m - j
    let total := phases (a + b) (max l r) + added (a + b) l r
      + max a (max s t) / 2 + (b + 1) / 2
    n < 4 * total ∧ n / 4 + 1 ≤ total := by
  dsimp only
  have hsum : (j - 1) + (m - j) = m - 1 := by omega
  have h := mixed_bound (a + b) (j - 1) (m - j) (by omega) (by omega)
  rw [hsum] at h
  have hs := Nat.le_trans (Nat.le_max_left s t) (Nat.le_max_right a (max s t))
  have ht := Nat.le_trans (Nat.le_max_right s t) (Nat.le_max_right a (max s t))
  omega

/-- In 1^x 0^a 1^d 0^a 1^y, the midpoint consumes k letters of 1^d.
    The two halves have equal lengths and equal one counts. -/
theorem crossing_halves (a d x : Nat) (hd : 0 < d) (hx : 0 < x) :
    let y := x - d % 2
    let k := d / 2
    y ≤ x ∧ k ≤ d ∧ x + k = (d - k) + y ∧ x + a + k = (d - k) + a + y := by
  dsimp only
  omega

#print axioms mixed_bound
#print axioms all_positions
#print axioms crossing_halves
end CentralDefect
