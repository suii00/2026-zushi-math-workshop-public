import Std

namespace Broom13
def neighbors (p q v : Nat) : List Nat :=
  match v with
  | 0 => [1,5,7] | 1 => [0,2] | 2 => [1,3] | 3 => [2,4] | 4 => [3]
  | 5 => [0,6] | 6 => 5 :: List.range' 9 p
  | 7 => [0,8] | 8 => 7 :: List.range' (9+p) q
  | i => if i < 9+p then [6] else [8]

def jumps (p q : Nat) : List (Nat × Nat × Nat) :=
  (List.range (9+p+q)).flatMap fun j =>
    let row := neighbors p q j
    row.flatMap fun i => (row.filter fun k => i != k).map fun k => (i,j,k)

def reachesInitial (moves : List (Nat × Nat × Nat)) (n : Nat) : Nat → Nat → Bool
  | 0, s => ((List.range n).filter s.testBit).length == n-1
  | d+1, s => moves.any fun (i,j,k) =>
    !s.testBit i && !s.testBit j && s.testBit k &&
      reachesInitial moves n d (s ^^^ (1 <<< i) ^^^ (1 <<< j) ^^^ (1 <<< k))

def checkCore (p q : Nat) (moves : List (Nat × Nat × Nat)) (s : Nat) : Bool :=
  let core := (List.range 9).filter s.testBit
  let inA := !s.testBit 6
  let inB := !s.testBit 8
  let count := core.length + (if inA then p else 0) + (if inB then q else 0)
  let invalid := core.any fun v => (neighbors p q v).any (fun w => s.testBit w)
  let maskA := if inA then ((1 <<< p)-1) <<< 9 else 0
  let maskB := if inB then ((1 <<< q)-1) <<< (9+p) else 0
  invalid || (count ≤ p+q+4 &&
    (count != p+q+4 || !reachesInitial moves (9+p+q) 4 (s ||| maskA ||| maskB)))

def noFourJumpMaximum (p q : Nat) : Bool :=
  (List.range 512).all (checkCore p q (jumps p q))

set_option maxHeartbeats 1000000 in
theorem finiteObstruction (p q : Fin 5) : noFourJumpMaximum (p.val+1) (q.val+1) = true := by
  have t : (List.range 5).all (fun i =>
        (List.range 5).all (fun j => noFourJumpMaximum (i+1) (j+1))) = true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp t p.val (List.mem_range.mpr p.isLt))
    q.val (List.mem_range.mpr q.isLt)

#print axioms finiteObstruction
end Broom13
