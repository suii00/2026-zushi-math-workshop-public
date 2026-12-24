import CubeBound
import CubeRecords
import WideBox

namespace PassNim.Large
open PassNim

def cubeWitnesses : Replacement := ⟨cubeGroup, cubeOldIndex, cubeCode, cubeValue⟩

/-- A finite DFA correctly recognizing pass-Nim losing positions needs at
    least 149,423 states, by the 2,048 table and the round-10 cube certificate. -/
theorem bound149423 (m : Machine) [Fintype m.State] (correct : Correct m) :
    149423 ≤ Fintype.card m.State := by
  have bound := cube_bound wideComplete wideOrigin (w := cubeWitnesses)
    (g := 1963) (n := 14270) cubeRecords m correct
  omega

#print axioms bound149423
end PassNim.Large
