import DeletionGeometry15
import Lean

namespace SixNew
open Lean Elab Term

-- Store a literal once. The following theorem verifies its value by kernel reduction.
deriving instance ToExpr for Row
elab "sixNewRows%" : term => return toExpr coordinateRows
def rows : List Row := sixNewRows%

set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem rows_correct : rows = coordinateRows := by decide +kernel

def tailCheck (a b : Nat) : Bool :=
  indices.all fun c => decide (c ≤ b) || check rows ⟨a,b,c⟩

def Range (P : Nat → Prop) (lo hi : Nat) : Prop := ∀ i, lo ≤ i → i < hi → P i

theorem one {P : Nat → Prop} {i : Nat} (h : P i) : Range P i (i+1) := by
  intro k lo hi
  have : k=i := by omega
  exact this ▸ h

theorem join {P : Nat → Prop} {lo mid hi : Nat} (l : Range P lo mid)
    (r : Range P mid hi) : Range P lo hi := by
  intro k h₁ h₂
  by_cases h : k < mid
  · exact l k h₁ h
  · exact r k (by omega) h₂

def AllTails : Prop := Range (fun a => Range (fun b => tailCheck a b = true) (a+1) 21) 0 21

theorem all_checked (all : AllTails) (a b c : Fin 21) (ab : a < b) (bc : b < c) :
    check coordinateRows ⟨a.val,b.val,c.val⟩ = true := by
  rw [← rows_correct]
  have tail := all a.val (Nat.zero_le _) a.isLt b.val (Nat.succ_le_of_lt ab) b.isLt
  have result := List.all_eq_true.mp tail c.val (List.mem_range.mpr c.isLt)
  simpa [Nat.not_le_of_gt (show b.val < c.val from bc)] using result

end SixNew
