import RowTile
import RowArray31

namespace Gale
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def checkCell31 (c d : Nat) : Bool :=
  let x : Pos := ⟨0,15,c,d⟩
  RowClassifier rowData31 x == (if terminal x then true else (sortedMoves x).all (fun y => !RowClassifier rowData31 y))
theorem cell_15_15 : checkCell31 15 15 = true := by decide +kernel
#print axioms cell_15_15
end Gale
