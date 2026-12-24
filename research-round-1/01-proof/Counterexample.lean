import Finite
import Period

namespace CircularNim

/-- The proposed table satisfies the mex rule of the game at every right height. -/
theorem candidate_is_grundy : IsGrundy value := by
  intro s hs i hi c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    by_cases h : c < 768
    · exact finite_mex hs hi h
    · have smaller := ih (c-96) (by omega)
      have large : 672 ≤ c-96 := by omega
      have lifted := mex_shift hs hi large smaller
      have eq : c-96+96 = c := by omega
      simpa [eq] using lifted

/-- Deficit in the notation of Boros et al., with central heap one. -/
def deficit (f : Nat → Nat → Nat → Nat) (i c : Nat) : Nat :=
  1+i+c-f 1 i c

private theorem values_at_witnesses :
    value 1 24 508 = 531 ∧ value 1 24 540 = 559 := by decide +kernel

private theorem shifted_value (s i c t : Nat) (hc : 480 ≤ c) :
    value s i (c+96*t) = value s i c + 96*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ←Nat.add_assoc, value_shift _ _ _ (by omega), ih]
    omega

/-- No choice of mex function can alter these two infinite families of values. -/
theorem infinite_witness {f : Nat → Nat → Nat → Nat} (hf : IsGrundy f) (t : Nat) :
    deficit f 24 (508+96*t) = 2 ∧ deficit f 24 (540+96*t) = 6 := by
  have a := grundy_unique hf candidate_is_grundy 1 24 (508+96*t) (by decide) (by decide)
  have b := grundy_unique hf candidate_is_grundy 1 24 (540+96*t) (by decide) (by decide)
  rw [shifted_value _ _ 508 t (by decide)] at a
  rw [shifted_value _ _ 540 t (by decide)] at b
  obtain ⟨x,y⟩ := values_at_witnesses
  unfold deficit
  omega

theorem no_eventual_period_32 {f : Nat → Nat → Nat → Nat} (hf : IsGrundy f) :
    ¬ ∃ threshold, ∀ c ≥ threshold, deficit f 24 (c+32) = deficit f 24 c := by
  rintro ⟨threshold,h⟩
  have ⟨x,y⟩ := infinite_witness hf threshold
  have e := h (508+96*threshold) (by omega)
  have eq : 508+96*threshold+32 = 540+96*threshold := by omega
  rw [eq,y,x] at e
  contradiction

/-- Nonvacuous failure of the predicted period for even endpoint 24,
where 2^4 < 24 < 2^5 and the predicted period is 2^5. -/
theorem boros_period_counterexample :
    2^4 < 24 ∧ 24 < 2^5 ∧ 24%2 = 0 ∧
    ∃ f, IsGrundy f ∧
      ¬ ∃ threshold, ∀ c ≥ threshold, deficit f 24 (c+2^5) = deficit f 24 c := by
  exact ⟨by decide,by decide,by decide,value,candidate_is_grundy,no_eventual_period_32 candidate_is_grundy⟩

#print axioms infinite_witness
#print axioms boros_period_counterexample

end CircularNim
