import CliqueBound
import RowArray15
import RowTile

namespace Gale.OSComparison

def slice (a : Nat) : Bool :=
  (List.range 16).all fun b => (tileCandidates 15 a b).all fun x =>
    RowClassifier rowData15 x == Clique75.accepted x

theorem full : (List.range 16).all slice = true := by decide +kernel

/-- Independently connect the OS row data to the game using the local B=23
bitmask certificate. No OS B=15 tile theorem is imported here. -/
theorem independent_row15 (x : Pos) (hx : InBox 15 x) (hs : Sorted x) :
    RowClassifier rowData15 x = true ↔ Losing x := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  have row := List.all_eq_true.mp full x.a (List.mem_range.mpr (by omega))
  have col := List.all_eq_true.mp row x.b (List.mem_range.mpr (by omega))
  have candidate := mem_tileCandidates (a:=x.a) (b:=x.b) x ⟨ha,hb,hc,hd⟩ hs rfl rfl
  have equal := beq_iff_eq.mp (List.all_eq_true.mp col x candidate)
  rw [equal]
  exact Clique75.accepted_iff x ⟨by omega,by omega,by omega,by omega⟩

#print axioms independent_row15
end Gale.OSComparison
