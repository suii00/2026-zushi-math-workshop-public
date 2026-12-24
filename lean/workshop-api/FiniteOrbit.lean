import Std

namespace FiniteOrbit

/-- The trajectory of a deterministic step function, starting at index zero. -/
def orbit (step : α → α) (seed : α) : Nat → α
  | 0 => seed
  | n + 1 => step (orbit step seed n)

/-- A positive period is valid from some index onward. -/
def EventuallyPeriodic (x : Nat → α) : Prop :=
  ∃ i p, 0 < p ∧ ∀ n, x (i + p + n) = x (i + n)

/-- Equal states have equal futures under the same deterministic step. -/
theorem repeat_implies_period (step : α → α) (seed : α) {i j : Nat}
    (h : orbit step seed j = orbit step seed i) :
    ∀ n, orbit step seed (j + n) = orbit step seed (i + n) := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact congrArg step ih

theorem eventuallyPeriodic_of_repeat (step : α → α) (seed : α) {i j : Nat}
    (hij : i < j) (h : orbit step seed j = orbit step seed i) :
    EventuallyPeriodic (orbit step seed) := by
  have hdiff : i + (j - i) = j := by omega
  exact ⟨i, j - i, by omega, by simpa only [hdiff] using repeat_implies_period step seed h⟩

theorem repeat_of_eventuallyPeriodic (step : α → α) (seed : α)
    (h : EventuallyPeriodic (orbit step seed)) :
    ∃ i j, i < j ∧ orbit step seed j = orbit step seed i := by
  obtain ⟨i, p, hp, hperiod⟩ := h
  exact ⟨i, i + p, by omega, hperiod 0⟩

theorem EventuallyPeriodic.map {x : Nat → α} (h : EventuallyPeriodic x) (observe : α → β) :
    EventuallyPeriodic (fun n => observe (x n)) := by
  obtain ⟨i, p, hp, hperiod⟩ := h
  exact ⟨i, p, hp, fun n => congrArg observe (hperiod n)⟩

private theorem nodup_length_le_of_subset [DecidableEq α] {xs : List α} (distinct : xs.Nodup)
    (states : List α) (covered : xs ⊆ states) : xs.length ≤ states.length := by
  induction xs generalizing states with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨headNotInTail, tailDistinct⟩ := List.nodup_cons.mp distinct
    have headCovered : x ∈ states := covered List.mem_cons_self
    have tailCovered : xs ⊆ states.erase x := by
      intro y hy
      have different : y ≠ x := fun same => headNotInTail (same ▸ hy)
      exact (List.mem_erase_of_ne different).2 (covered (List.mem_cons_of_mem x hy))
    have shorter := ih tailDistinct (states.erase x) tailCovered
    rw [List.length_erase_of_mem headCovered] at shorter
    have nonempty := List.length_pos_of_mem headCovered
    simp only [List.length_cons]
    omega

/-- A list of possible states forces a repeat within one more sample than its length. -/
theorem repeat_of_finite_cover (step : α → α) (seed : α) (states : List α)
    (covered : ∀ n ≤ states.length, orbit step seed n ∈ states) :
    ∃ i j, i < j ∧ j ≤ states.length ∧ orbit step seed j = orbit step seed i := by
  classical
  apply Classical.byContradiction
  intro noRepeat
  let samples := List.ofFn (fun i : Fin (states.length + 1) => orbit step seed i.val)
  have distinct : samples.Nodup := by
    refine List.nodup_iff_eq_of_getElem_eq.2 ?_
    intro i j hi hj same
    have lengthSamples : samples.length = states.length + 1 := by simp [samples]
    have sameOrbit : orbit step seed i = orbit step seed j := by
      simpa only [samples, List.getElem_ofFn] using same
    rcases Nat.lt_trichotomy i j with before | sameIndex | after
    · exact False.elim (noRepeat ⟨i, j, before, by omega, sameOrbit.symm⟩)
    · exact sameIndex
    · exact False.elim (noRepeat ⟨j, i, after, by omega, sameOrbit⟩)
  have sampleCovered : samples ⊆ states := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact covered i.val (Nat.le_of_lt_succ i.isLt)
  have impossible : states.length + 1 ≤ states.length := by
    simpa only [samples, List.length_ofFn] using
      nodup_length_le_of_subset distinct states sampleCovered
  omega

#print axioms repeat_implies_period
#print axioms repeat_of_finite_cover

end FiniteOrbit
