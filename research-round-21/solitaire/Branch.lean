/- The local inequalities in Section 4. Lean 4.36.0, no Mathlib.
   The number of leaf holes j can be arbitrary, including in a larger branch.
   Graph classification of jumps and the path and core estimates are on paper. -/
import Std

namespace EdgeLoss

def w (p : Bool) (j : Nat) : Int :=
  if j = 0 then 1 - (p.toNat : Int) else -(j : Int) - 1 + p.toNat

/-- Triples in the order (leaf,root,leaf'), (leaf,root,hub), (hub,root,leaf),
    (root,hub,root'), (root,hub,d), (d,hub,root), (hub,d,hub').
    For a landing on a leaf there must be a hole on a leaf. -/
theorem local_jumps (j k : Nat) :
    (0 < j → w false j = w true j - 1) ∧
    w false (j+1) + 2 = w true j ∧
    (0 < j → w false (j-1) ≤ w true j + 2) ∧
    w false j + w true k ≤ w true j + w false k + 2 ∧
    w false j + 1 ≤ w true j + 2 ∧
    w true j ≤ w false j + 2 + 1 - 2 ∧
    (2 : Int) = 2 + 1 - 1 := by
  cases j with
  | zero => cases k <;> simp [w] <;> omega
  | succ j => cases j <;> cases k <;> simp [w] <;> omega

theorem branch_terminal (p : Bool) (j : Nat) (hind : p = true → 2 ≤ j) :
    1 + 3 * ((p.toNat : Int) - j) ≤ w p j := by
  cases p <;> cases j <;> simp [w] at * <;> omega

theorem trunk_terminal (a b z : Nat)
    (ha' : a + z ≤ 1) (hb' : b + z ≤ 1) :
    3 * (a+b+z) ≤ 2 + 2*(a+b) + z := by omega

theorem loss (q leaves k m : Int) (hm : 3*k+8 ≤ 2*m)
    (hw : 2*m + 3*(q-leaves) < 11) : q ≤ leaves-k := by omega

#print axioms local_jumps
#print axioms branch_terminal
#print axioms trunk_terminal
#print axioms loss
end EdgeLoss
