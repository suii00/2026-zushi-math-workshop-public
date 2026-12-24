import Std

namespace ReverseMexCounterexample

private def mex (options : List Nat) : Nat :=
  (((List.range 4).find? (fun n => !options.contains n))).getD 4

private def moves : List Nat := [2, 4, 7]

/-- The initial eight Grundy values, followed by the repeating word 102. -/
def value (n : Nat) : Nat :=
  if n < 8 then [0, 0, 1, 1, 2, 2, 0, 3][n]?.getD 0
  else [1, 0, 2][(n-8) % 3]?.getD 0

private def forward (n : Nat) : List Nat :=
  (moves.filter (· ≤ n)).map (fun s => value (n-s))

private theorem period (n : Nat) (h : 8 ≤ n) : value (n+3) = value n := by
  have shifted : ¬ n + 3 < 8 := by omega
  have unshifted : ¬ n < 8 := by omega
  have same : (n+3-8) % 3 = (n-8) % 3 := by omega
  simp only [value, ite_eq_right shifted, ite_eq_right unshifted, same]

/-- The word is the Grundy sequence, by uniqueness of the forward mex recurrence.
There are at most three distinct options, so `mex` need only inspect 0 through 3. -/
theorem forward_rule (n : Nat) : value n = mex (forward n) := by
  by_cases small : n < 18
  · exact (show ∀ n : Fin 18, value n = mex (forward n) from by decide) ⟨n, small⟩
  · let k := n - 3
    have hk : k + 3 = n := by dsimp [k]; omega
    have enough : 15 ≤ k := by dsimp [k]; omega
    have smaller : k < n := by dsimp [k]; omega
    have state : forward n = forward k := by
      have shift (s : Nat) (hs : s ≤ 7) : value (n-s) = value (k-s) := by
        have eq : n-s = k-s+3 := by omega
        rw [eq, period _ (by omega)]
      have a : 2 ≤ n := by omega
      have b : 4 ≤ n := by omega
      have c : 7 ≤ n := by omega
      have d : 2 ≤ k := by omega
      have e : 4 ≤ k := by omega
      have f : 7 ≤ k := by omega
      simp [forward, moves, a, b, c, d, e, f, shift]
    rw [state, ← hk, period k (by omega)]
    exact forward_rule k
termination_by n

/-- The distance from the sole zero in the cycle to its predecessor along step 2 is 3. -/
theorem cyclic_distance :
    value 9 = 0 ∧ value 10 ≠ 0 ∧ value 8 ≠ 0 := by decide

theorem reverse_fails : value 3 ≠ mex (moves.map (fun s => value (3+s))) := by decide

#print axioms forward_rule
#print axioms reverse_fails

end ReverseMexCounterexample
