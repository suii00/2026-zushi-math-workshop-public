import Core

namespace CircularNim.Regular

private theorem fin_four_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  omega

private def four (a b c d : Nat) : Position 4 :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0)))

@[simp] private theorem four_zero (a b c d : Nat) : four a b c d 0 = a := rfl
@[simp] private theorem four_one (a b c d : Nat) : four a b c d 1 = b := rfl
@[simp] private theorem four_two (a b c d : Nat) : four a b c d 2 = c := rfl
@[simp] private theorem four_three (a b c d : Nat) : four a b c d 3 = d := rfl

private theorem path_four_move_iff (p q : Position 4) :
    (path 4).Move p q ↔
      (q 2 = p 2 ∧ q 3 = p 3 ∧ q 0 ≤ p 0 ∧ q 1 ≤ p 1 ∧ (q 0 < p 0 ∨ q 1 < p 1)) ∨
      (q 0 = p 0 ∧ q 3 = p 3 ∧ q 1 ≤ p 1 ∧ q 2 ≤ p 2 ∧ (q 1 < p 1 ∨ q 2 < p 2)) ∨
      (q 0 = p 0 ∧ q 1 = p 1 ∧ q 2 ≤ p 2 ∧ q 3 ≤ p 3 ∧ (q 2 < p 2 ∨ q 3 < p 3)) := by
  change EdgeMove AdjPath p q ↔ _
  constructor
  · rintro ⟨le, ⟨k, lt⟩, i, j, adjacent, fixed⟩
    have edges : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) := by
      unfold AdjPath at adjacent
      omega
    rcases edges with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h2 := fixed 2 (by decide) (by decide)
      have h3 := fixed 3 (by decide) (by decide)
      refine Or.inl ⟨h2, h3, le 0, le 1, ?_⟩
      rcases fin_four_cases k with rfl | rfl | rfl | rfl <;> omega
    · have h0 := fixed 0 (by decide) (by decide)
      have h3 := fixed 3 (by decide) (by decide)
      refine Or.inr (Or.inl ⟨h0, h3, le 1, le 2, ?_⟩)
      rcases fin_four_cases k with rfl | rfl | rfl | rfl <;> omega
    · have h0 := fixed 0 (by decide) (by decide)
      have h1 := fixed 1 (by decide) (by decide)
      refine Or.inr (Or.inr ⟨h0, h1, le 2, le 3, ?_⟩)
      rcases fin_four_cases k with rfl | rfl | rfl | rfl <;> omega
  · rintro (⟨h2, h3, le0, le1, lt⟩ | ⟨h0, h3, le1, le2, lt⟩ | ⟨h0, h1, le2, le3, lt⟩)
    · refine ⟨?_, lt.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩), 0, 1, rfl, ?_⟩
      · intro k
        rcases fin_four_cases k with rfl | rfl | rfl | rfl <;> omega
      · intro k outsideLeft outsideRight
        rcases fin_four_cases k with rfl | rfl | rfl | rfl <;> simp_all
    · refine ⟨?_, lt.elim (fun h => ⟨1, h⟩) (fun h => ⟨2, h⟩), 1, 2, rfl, ?_⟩
      · intro k
        rcases fin_four_cases k with rfl | rfl | rfl | rfl <;> omega
      · intro k outsideLeft outsideRight
        rcases fin_four_cases k with rfl | rfl | rfl | rfl <;> simp_all
    · refine ⟨?_, lt.elim (fun h => ⟨2, h⟩) (fun h => ⟨3, h⟩), 2, 3, rfl, ?_⟩
      · intro k
        rcases fin_four_cases k with rfl | rfl | rfl | rfl <;> omega
      · intro k outsideLeft outsideRight
        rcases fin_four_cases k with rfl | rfl | rfl | rfl <;> simp_all

private def pathFourP (p : Position 4) : Prop :=
  (p 1 = 0 ∧ p 0 = p 2 + p 3) ∨ (p 2 = 0 ∧ p 0 + p 1 = p 3)

private theorem path_four_independent {p q : Position 4} (move : (path 4).Move p q)
    (fromP : pathFourP p) (toP : pathFourP q) : False := by
  rcases (path_four_move_iff p q).mp move with
    ⟨h2, h3, le0, le1, lt⟩ | ⟨h0, h3, le1, le2, lt⟩ | ⟨h0, h1, le2, le3, lt⟩ <;>
    unfold pathFourP at fromP toP <;>
    rcases fromP with ⟨zeroFrom, sumFrom⟩ | ⟨zeroFrom, sumFrom⟩ <;>
    rcases toP with ⟨zeroTo, sumTo⟩ | ⟨zeroTo, sumTo⟩ <;> omega

private theorem path_four_absorbs (p : Position 4) (outside : ¬ pathFourP p) :
    ∃ q, (path 4).Move p q ∧ pathFourP q := by
  by_cases left : p 2 + p 3 ≤ p 0
  · refine ⟨four (p 2 + p 3) 0 (p 2) (p 3), ?_, ?_⟩
    · apply (path_four_move_iff _ _).mpr
      have strict : p 2 + p 3 < p 0 ∨ 0 < p 1 := by
        unfold pathFourP at outside
        omega
      exact Or.inl ⟨rfl, rfl, left, Nat.zero_le _, strict⟩
    · exact Or.inl ⟨rfl, rfl⟩
  by_cases right : p 0 + p 1 ≤ p 3
  · refine ⟨four (p 0) (p 1) 0 (p 0 + p 1), ?_, ?_⟩
    · apply (path_four_move_iff _ _).mpr
      have strict : 0 < p 2 ∨ p 0 + p 1 < p 3 := by
        unfold pathFourP at outside
        omega
      exact Or.inr (Or.inr ⟨rfl, rfl, Nat.zero_le _, right, strict⟩)
    · exact Or.inr ⟨rfl, rfl⟩
  by_cases ends : p 0 ≤ p 3
  · refine ⟨four (p 0) (p 3 - p 0) 0 (p 3), ?_, ?_⟩
    · apply (path_four_move_iff _ _).mpr
      have strict : p 3 - p 0 < p 1 := by omega
      exact Or.inr (Or.inl ⟨rfl, rfl, Nat.le_of_lt strict, Nat.zero_le _, Or.inl strict⟩)
    · exact Or.inr ⟨rfl, by simp only [four_zero, four_one, four_three]; omega⟩
  · refine ⟨four (p 0) 0 (p 0 - p 3) (p 3), ?_, ?_⟩
    · apply (path_four_move_iff _ _).mpr
      have strict : p 0 - p 3 < p 2 := by omega
      exact Or.inr (Or.inl ⟨rfl, rfl, Nat.zero_le _, Nat.le_of_lt strict, Or.inr strict⟩)
    · exact Or.inl ⟨rfl, by simp only [four_zero, four_two, four_three]; omega⟩

/-- The four-heap instance of Kadam, Dufour and Heubach, Theorem 4.1. -/
theorem path_four_p_iff (p : Position 4) :
    (path 4).IsP p ↔ (p 1 = 0 ∧ p 0 = p 2 + p 3) ∨ (p 2 = 0 ∧ p 0 + p 1 = p 3) :=
  (path 4).p_iff_of_kernel pathFourP path_four_independent path_four_absorbs p

end CircularNim.Regular
