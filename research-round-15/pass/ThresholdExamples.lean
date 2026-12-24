import Std

namespace SubtractionPass

def mex (options : List Nat) : Nat :=
  ((List.range (options.length + 1)).find? (fun g => !options.contains g)).getD 0

-- false forbids a pass when no subtraction is legal; true permits it at every x>0.
def table (moves : List Nat) (positivePass : Bool) (bound : Nat) : Array (Nat × Nat) :=
  (List.range (bound + 1)).foldl (init := #[]) fun previous x =>
    let available := moves.filter (fun s => s ≤ x)
    let targets := available.map fun s => previous[x - s]?.getD (0, 0)
    let withoutPass := mex (targets.map Prod.fst)
    let afterMoves := targets.map Prod.snd
    let withPass := if x > 0 && (positivePass || !available.isEmpty)
      then mex (withoutPass :: afterMoves) else mex afterMoves
    previous.push (withoutPass, withPass)

def inspect (moves : List Nat) (positivePass : Bool) (x : Nat) : Nat × Nat × Nat :=
  let values := table moves positivePass (x + moves.foldl max 0)
  let value (k : Nat) := (values[k]?.getD (0, 0)).2
  (value x,
    mex ((moves.filter fun s => s ≤ x).map fun s => value (x-s)),
    mex (moves.map fun s => value (x+s)))

theorem conjecture3_a : inspect [1,4,5] false 18 = (4,0,3) := by decide +kernel
theorem conjecture3_b : inspect [1,3,5] false 6 = (1,0,1) := by decide +kernel
theorem conjecture3_iii : inspect [1,5,9] false 10 = (1,0,1) := by decide +kernel

theorem at45_terminal : inspect [2,12,14] false 45 = (4,2,3) := by decide +kernel
theorem at45_positive : inspect [2,12,14] true 45 = (3,3,3) := by decide +kernel
theorem at19_terminal : inspect [2,14,18] false 19 = (2,2,0) := by decide +kernel
theorem at19_positive : inspect [2,14,18] true 19 = (0,0,0) := by decide +kernel
theorem at23_terminal : inspect [2,14,22] false 23 = (2,2,0) := by decide +kernel
theorem at23_positive : inspect [2,14,22] true 23 = (0,0,0) := by decide +kernel

#print axioms conjecture3_a
#print axioms conjecture3_b
#print axioms conjecture3_iii
#print axioms at45_terminal
#print axioms at45_positive
#print axioms at19_terminal
#print axioms at19_positive
#print axioms at23_terminal
#print axioms at23_positive
end SubtractionPass
