import OpenProblemThree
import ZeroReduction

namespace CircularNim.Regular

private instance {n : Nat} (i j : Fin n) : Decidable (AdjPath i j) :=
  inferInstanceAs (Decidable (j.val = i.val + 1))

private instance {n : Nat} (i j : Fin n) : Decidable (AdjCycle i j) :=
  inferInstanceAs (Decidable (j.val = (i.val + 1) % n))

private instance (i j : Fin 4) : Decidable (AdjProblemThree i j) :=
  inferInstanceAs (Decidable ((i.val < 2 ∧ j.val = i.val + 1) ∨ (i = 3 ∧ j = 3)))

/-- Keep the piles in the order a,b,c,d in a cycle of the form (a,b,c,0,d,0),
starting at any cyclic index r. -/
def keepSeparated (r : Fin 6) (i : Fin 4) : Fin 6 :=
  (if i = 3 then 4 else i.castLE (by decide)) + r

theorem cycle_separated_zeros_moves (r : Fin 6) (p : Position 4) (Q : Position 6) :
    (cycle 6).Move (zeroExtend (keepSeparated r) p) Q ↔
      ∃ q, problemThree.Move p q ∧ zeroExtend (keepSeparated r) q = Q := by
  apply zeroExtend_moves
  · exact (show ∀ r : Fin 6, ∀ a b : Fin 4,
      keepSeparated r a = keepSeparated r b → a = b by decide) r
  · exact (show ∀ r : Fin 6, ∀ a b : Fin 4, AdjProblemThree a b →
      ∃ i j, AdjCycle i j ∧ (keepSeparated r a = i ∨ keepSeparated r a = j) ∧
        (keepSeparated r b = i ∨ keepSeparated r b = j) by decide) r
  · exact (show ∀ r : Fin 6, ∀ i j : Fin 6, AdjCycle i j →
      ∃ a b : Fin 4, AdjProblemThree a b ∧
        ∀ k, (keepSeparated r k = i ∨ keepSeparated r k = j) → k = a ∨ k = b by decide) r

theorem cycle_separated_zeros_sg (r : Fin 6) (p : Position 4) :
    (cycle 6).sg (zeroExtend (keepSeparated r) p) = problemThree.sg p :=
  problemThree.sg_eq_of_embedding (cycle 6) (zeroExtend (keepSeparated r))
    (cycle_separated_zeros_moves r) p

theorem cycle_separated_zeros_p_iff (x : Position 6) (r : Fin 6)
    (h3 : x (3 + r) = 0) (h5 : x (5 + r) = 0) :
    (cycle 6).IsP x ↔ x (4 + r) =
      (path 3).sg (fun i => x (i.castLE (by decide) + r)) := by
  let p : Position 4 := fun i => x (keepSeparated r i)
  have repr : zeroExtend (keepSeparated r) p = x := by
    apply zeroExtend_restrict
    intro i outside
    have cover := (show ∀ r i : Fin 6, (∀ k : Fin 4, keepSeparated r k ≠ i) →
      i = 3 + r ∨ i = 5 + r by decide) r i outside
    exact cover.elim (fun e => e.symm ▸ h3) (fun e => e.symm ▸ h5)
  have same : (cycle 6).IsP x ↔ problemThree.IsP p := by
    unfold Game.IsP
    rw [← cycle_separated_zeros_sg r, repr]
  have coords (i : Fin 3) : keepSeparated r i.castSucc = i.castLE (by decide) + r := by
    have ne : i.castSucc ≠ (3 : Fin 4) := by
      intro h
      have e : i.val = 3 := congrArg Fin.val h
      omega
    simp [keepSeparated, ne]
    rfl
  have last : keepSeparated r 3 = 4 + r := rfl
  simpa only [p, coords, last] using same.trans (problemThree_p_iff p)

/-- Embed (a,b,c,d) as the path (d,0,a,b,c). -/
def keepInPathFive (i : Fin 4) : Fin 5 :=
  Fin.cases 2 (Fin.cases 3 (Fin.cases 4 (Fin.cases 0 Fin.elim0))) i

theorem path_five_second_zero_moves (p : Position 4) (Q : Position 5) :
    (path 5).Move (zeroExtend keepInPathFive p) Q ↔
      ∃ q, problemThree.Move p q ∧ zeroExtend keepInPathFive q = Q := by
  apply zeroExtend_moves
  · exact (show ∀ a b : Fin 4, keepInPathFive a = keepInPathFive b → a = b by decide)
  · exact (show ∀ a b : Fin 4, AdjProblemThree a b →
      ∃ i j, AdjPath i j ∧ (keepInPathFive a = i ∨ keepInPathFive a = j) ∧
        (keepInPathFive b = i ∨ keepInPathFive b = j) by decide)
  · exact (show ∀ i j : Fin 5, AdjPath i j →
      ∃ a b : Fin 4, AdjProblemThree a b ∧
        ∀ k, (keepInPathFive k = i ∨ keepInPathFive k = j) → k = a ∨ k = b by decide)

theorem path_five_second_zero_sg (p : Position 4) :
    (path 5).sg (zeroExtend keepInPathFive p) = problemThree.sg p :=
  problemThree.sg_eq_of_embedding (path 5) (zeroExtend keepInPathFive)
    path_five_second_zero_moves p

/-- A complete P-classifier for the five-pile path must determine the
three-pile path's SG via the positions (d,0,a,b,c). -/
theorem path_five_second_zero_p_iff (x : Position 5) (h : x 1 = 0) :
    (path 5).IsP x ↔ x 0 = (path 3).sg (fun i => x (i.natAdd 2)) := by
  let p : Position 4 := fun i => x (keepInPathFive i)
  have repr : zeroExtend keepInPathFive p = x := by
    apply zeroExtend_restrict
    intro i outside
    have e := (show ∀ i : Fin 5, (∀ k : Fin 4, keepInPathFive k ≠ i) → i = 1 by decide)
      i outside
    exact e.symm ▸ h
  have same : (path 5).IsP x ↔ problemThree.IsP p := by
    unfold Game.IsP
    rw [← path_five_second_zero_sg, repr]
  have coords := (show ∀ i : Fin 3, keepInPathFive i.castSucc = i.natAdd 2 by decide)
  have last : keepInPathFive 3 = 0 := rfl
  simpa only [p, coords, last] using same.trans (problemThree_p_iff p)

end CircularNim.Regular
