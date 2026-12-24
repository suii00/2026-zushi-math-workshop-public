import PassAllWitnesses
import GameBox
import Mathlib.Data.Fintype.Card

namespace PassNim

/-- Every finite-state classifier correct on all nonempty, zero-padded,
MSB-first binary triples requires at least 14,286 states. -/
theorem state_bound (m : Machine) [Fintype m.State] (h : Correct m) :
    14286 ≤ Fintype.card m.State := by
  let state (i : Fin 14286) := m.run (encode 7 (unpackPrefix (witnesses.code i)))
  have inj : Function.Injective state := by
    intro i j eqv
    exact prefix_state_injective allWitnesses completeTable origin m h eqv
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective state inj

#check state_bound
#print axioms state_bound
end PassNim
