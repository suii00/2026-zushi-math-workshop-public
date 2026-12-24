import Counterexample

namespace CircularNim

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem first_period_block :
    allBelow (fun offset =>
      decide (value 1 24 (410 + offset + 96) = value 1 24 (410 + offset) + 96))
      70 = true := by
  decide +kernel

theorem additive_period_from_410 {f : Nat → Nat → Nat → Nat}
    (hf : IsGrundy f) {c : Nat} (hc : 410 ≤ c) :
    f 1 24 (c + 96) = f 1 24 c + 96 := by
  rw [grundy_unique hf candidate_is_grundy 1 24 (c + 96) (by decide) (by decide),
      grundy_unique hf candidate_is_grundy 1 24 c (by decide) (by decide)]
  by_cases h : 480 ≤ c
  · exact value_shift 1 24 c h
  · have hcell := of_decide_eq_true (allBelow_spec.mp first_period_block (c - 410) (by omega))
    have eq : 410 + (c - 410) = c := by omega
    simpa [eq] using hcell

private theorem failed_predecessor : value 1 24 (409 + 96) ≠ value 1 24 409 + 96 := by
  decide +kernel

theorem additive_period_fails_at_409 {f : Nat → Nat → Nat → Nat}
    (hf : IsGrundy f) : f 1 24 (409 + 96) ≠ f 1 24 409 + 96 := by
  rw [grundy_unique hf candidate_is_grundy 1 24 (409 + 96) (by decide) (by decide),
      grundy_unique hf candidate_is_grundy 1 24 409 (by decide) (by decide)]
  exact failed_predecessor

private theorem no_rotation : allBelow (fun p =>
    if p = 0 then true else
      !(allBelow (fun offset =>
        decide (value 1 24 (480 + offset + p) = value 1 24 (480 + offset) + p)) 96))
    96 = true := by
  decide +kernel

private theorem repeat_period {f : Nat → Nat → Nat → Nat} (hf : IsGrundy f)
    {c : Nat} (hc : 410 ≤ c) (t : Nat) :
    f 1 24 (c + 96 * t) = f 1 24 c + 96 * t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, additive_period_from_410 hf (by omega), ih]
      omega

/-- Any eventual additive period is a multiple of 96. -/
theorem eventual_additive_period_multiple {f : Nat → Nat → Nat → Nat}
    (hf : IsGrundy f) {p threshold : Nat}
    (hp : ∀ c ≥ threshold, f 1 24 (c + p) = f 1 24 c + p) : 96 ∣ p := by
  let r := p % 96
  have hr : r < 96 := Nat.mod_lt _ (by decide)
  have eq : p = r + 96 * (p / 96) := by
    exact (Nat.mod_add_div p 96).symm
  suffices hz : r = 0 from Nat.dvd_of_mod_eq_zero hz
  by_cases hz : r = 0
  · exact hz
  exfalso
  have hcheck := allBelow_spec.mp no_rotation r hr
  simp [hz] at hcheck
  have hall : allBelow (fun offset =>
      decide (value 1 24 (480 + offset + r) = value 1 24 (480 + offset) + r)) 96 = true := by
    apply allBelow_spec.mpr
    intro offset _
    apply decide_eq_true
    let c := 480 + offset
    have h := hp (c + 96 * threshold) (by dsimp [c]; omega)
    have hbase := repeat_period hf (c := c) (by dsimp [c]; omega) threshold
    have hres := repeat_period hf (c := c + r) (by dsimp [c]; omega) (threshold + p / 96)
    have hpos : c + 96 * threshold + p = c + r + 96 * (threshold + p / 96) := by
      omega
    rw [hpos, hres, hbase] at h
    have a := grundy_unique hf candidate_is_grundy 1 24 (c + r) (by decide) (by decide)
    have b := grundy_unique hf candidate_is_grundy 1 24 c (by decide) (by decide)
    change value 1 24 (c + r) = value 1 24 c + r
    omega
  rw [hall] at hcheck
  contradiction

#print axioms additive_period_from_410
#print axioms additive_period_fails_at_409
#print axioms eventual_additive_period_multiple

end CircularNim
