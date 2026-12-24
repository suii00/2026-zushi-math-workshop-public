import Std

namespace VanEckReturn

/-- The last occurrence before n, encoded by index plus one or zero if unseen. -/
def last (a : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if a n = x then n+1 else last a x n

def Follows (a : Nat → Nat) : Prop :=
  a 0 = 0 ∧ ∀ n, a (n+1) = if last a (a n) n = 0 then 0 else n+1 - last a (a n) n

theorem last_of_gap (a : Nat → Nat) (i j : Nat) (hij : i < j)
    (h : ∀ k, i < k → k < j → a k ≠ a i) : last a (a i) j = i+1 := by
  induction j with
  | zero => omega
  | succ n ih =>
    by_cases hn : i = n
    · subst n; simp [last]
    · have hlt : i < n := by omega
      have hne := h n hlt (by omega)
      simpa [last, hne] using ih hlt (fun k hi hk => h k hi (by omega))

theorem next_of_return {a : Nat → Nat} (ha : Follows a) {i j : Nat} (hij : i < j)
    (heq : a j = a i) (h : ∀ k, i < k → k < j → a k ≠ a i) : a (j+1) = j-i := by
  rw [ha.2, heq, last_of_gap a i j hij h]; simp

/-- A repeated block of period d with a singleton at offset r forces the value d. -/
theorem singleton_in_tandem {a : Nat → Nat} (ha : Follows a) {s d r : Nat} (hr : r < d)
    (same : ∀ u < d, a (s+d+u) = a (s+u))
    (unique : ∀ u < d, u ≠ r → a (s+u) ≠ a (s+r)) : a (s+d+r+1) = d := by
  have between : ∀ k, s+r < k → k < s+d+r → a k ≠ a (s+r) := by
    intro k hlo hhi
    by_cases left : k < s+d
    · have h := unique (k-s) (by omega) (by omega)
      have e : s+(k-s) = k := by omega
      simpa only [e] using h
    · have h := unique (k-(s+d)) (by omega) (by omega)
      have e := same (k-(s+d)) (by omega)
      have id : s+d+(k-(s+d)) = k := by omega
      rw [id] at e
      exact e ▸ h
  have eq := next_of_return ha (i:=s+r) (j:=s+d+r) (by omega) (same r hr) between
  have diff : s+d+r-(s+r) = d := by omega
  simpa only [diff] using eq

/-- If d is first produced here, a tandem witness may use a singleton only at its end. -/
theorem first_forced_at_last {a : Nat → Nat} (ha : Follows a) {s d r : Nat} (hr : r < d)
    (same : ∀ u < d, a (s+d+u) = a (s+u))
    (unique : ∀ u < d, u ≠ r → a (s+u) ≠ a (s+r))
    (first : ∀ k < s+d+r+1, a k ≠ d) : r+1 = d := by
  by_cases h : r+1 = d
  · exact h
  exfalso
  have hu : r+1 < d := by omega
  have hmatch := same (r+1) hu
  have hvalue := singleton_in_tandem ha hr same unique
  have hprevious : a (s+(r+1)) = d := hmatch.symm.trans hvalue
  exact first (s+(r+1)) (by omega) hprevious

#print axioms first_forced_at_last
#print axioms next_of_return
#print axioms singleton_in_tandem
end VanEckReturn
