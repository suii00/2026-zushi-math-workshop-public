import LargeBox
import LargeAllWitnesses
import Mathlib.Data.Fintype.Card

namespace PassNim.Large
open PassNim

/-- Every finite classifier of the pass-available losing positions, on
nonempty MSB-first, zero-padded fixed-order triples, needs 137,116 states. -/
theorem state_bound (m : Machine) [Fintype m.State] (correct : Correct m) :
    137116 ≤ Fintype.card m.State := by
  let state (i : Fin 137116) := m.run (encode 8 (wordHead (family.code i)))
  have inj : Function.Injective state := by
    intro i j same
    exact injective completeFamily largeComplete largeOrigin m correct same
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective state inj

#check state_bound
#print axioms state_bound
end PassNim.Large
