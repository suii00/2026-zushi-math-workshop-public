import WideWitness2216447
import WideBox

namespace PassNim.Large
open PassNim

theorem bound2216447 (m : Machine) [Fintype m.State] (correct : Correct m) :
    2216447 ≤ Fintype.card m.State :=
  bound2216447FromWide wideComplete m correct

#print axioms bound2216447
end PassNim.Large
