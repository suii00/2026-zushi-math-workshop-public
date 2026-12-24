import VanEckReturn

namespace VanEckWindow

open VanEckReturn

private def initialTerms : List Nat :=
  [0, 0, 1, 0, 2, 0, 2, 2, 1, 6, 0, 5, 0, 2, 6, 5, 4, 0, 5, 3,
   0, 3, 2, 9, 0, 4, 9, 3, 6, 14, 0, 6, 3, 5, 15, 0, 5, 3, 5]

private def prefixTerm (n : Nat) : Nat := initialTerms[n]?.getD 0

private theorem checkedPrefix : ∀ n : Fin (initialTerms.length - 1),
    prefixTerm (n.val + 1) =
      if last prefixTerm (prefixTerm n.val) n.val = 0 then 0
      else n.val + 1 - last prefixTerm (prefixTerm n.val) n.val := by decide

private theorem last_congr_before {a b : Nat → Nat} (x n : Nat)
    (same : ∀ k < n, a k = b k) : last a x n = last b x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [last]
    rw [same n (Nat.lt_succ_self n), ih (fun k hk => same k (Nat.lt_succ_of_lt hk))]

private theorem prefix_matches {a : Nat → Nat} (ha : Follows a) (n : Nat)
    (hn : n < initialTerms.length) : a n = prefixTerm n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact ha.1
    | succ n =>
      have current := ih n (Nat.lt_succ_self n) (by omega)
      have earlier := last_congr_before (a := a) (b := prefixTerm) (prefixTerm n) n
        (fun k hk => ih k (Nat.lt_succ_of_lt hk) (by omega))
      rw [ha.2 n, current, earlier]
      exact (checkedPrefix ⟨n, by omega⟩).symm

/-- The same three-value window can have different successors in the Van Eck sequence. -/
theorem equal_three_windows_different_successors {a : Nat → Nat} (ha : Follows a) :
    (a 17, a 18, a 19) = (0, 5, 3) ∧ (a 35, a 36, a 37) = (0, 5, 3) ∧
      a 20 = 0 ∧ a 38 = 5 := by
  have first := prefix_matches ha 17 (by decide)
  have second := prefix_matches ha 18 (by decide)
  have third := prefix_matches ha 19 (by decide)
  have fourth := prefix_matches ha 20 (by decide)
  have laterFirst := prefix_matches ha 35 (by decide)
  have laterSecond := prefix_matches ha 36 (by decide)
  have laterThird := prefix_matches ha 37 (by decide)
  have laterFourth := prefix_matches ha 38 (by decide)
  rw [first, second, third, fourth, laterFirst, laterSecond, laterThird, laterFourth]
  decide

/-- A deterministic update of the three-value window cannot reproduce Van Eck. -/
theorem no_three_window_step {a : Nat → Nat} (ha : Follows a) :
    ¬ ∃ step : Nat × Nat × Nat → Nat, ∀ n, a (n + 3) = step (a n, a (n + 1), a (n + 2)) := by
  rintro ⟨step, agrees⟩
  obtain ⟨first, later, next, laterNext⟩ := equal_three_windows_different_successors ha
  have atFirst := agrees 17
  have atLater := agrees 35
  rw [show 17 + 3 = 20 by decide, show 17 + 1 = 18 by decide, show 17 + 2 = 19 by decide,
    first, next] at atFirst
  rw [show 35 + 3 = 38 by decide, show 35 + 1 = 36 by decide, show 35 + 2 = 37 by decide,
    later, laterNext] at atLater
  omega

#print axioms equal_three_windows_different_successors
#print axioms no_three_window_step

end VanEckWindow
