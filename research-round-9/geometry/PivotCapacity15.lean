import OldLines15

namespace FivePoints
open OldLines15

-- These old points need a pivot line containing at least two new points.
def forced : List Nat := [1,2,3,5,6,7,8,10,11,12,13,14,17,18,20]

def orient (a b c : Point) : Int :=
  (a.y*b.z-a.z*b.y)*c.x + (a.z*b.x-a.x*b.z)*c.y + (a.x*b.y-a.y*b.x)*c.z

def bound (r : Nat) : Nat := if r≤1 then 0 else if r=4 then 3 else 2

def feasible (n d r t : Nat) : Bool :=
  let off := 5-r
  let ray := ((2*(t:Int)-(n:Int)+1).natAbs)+r
  (List.range (off+1)).any fun j =>
    let diff := ((d:Int)+2*(j:Int)-off).natAbs
    3≤diff && diff<ray

def check (i j : Nat) : Bool :=
  let orientations := (List.range 21).map fun k => orient points[i]! points[j]! points[k]!
  let idx := (List.range 21).filter fun k => orientations[k]! == 0
  let d := (orientations.foldl (fun (sum x : Int) => sum+x.sign) (0:Int)).natAbs
  (List.range 6).all fun r =>
    ((List.range idx.length).filter fun t => forced.contains idx[t]! &&
      feasible idx.length d r t).length ≤ bound r

set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem capacityTable : (List.range 21).all (fun i => (List.range 21).all fun j =>
    decide (j≤i) || check i j) = true := by decide +kernel

theorem capacity (i j : Fin 21) (o : i<j) : check i.val j.val = true := by
  have row := List.all_eq_true.mp capacityTable i.val (List.mem_range.mpr i.isLt)
  have entry := List.all_eq_true.mp row j.val (List.mem_range.mpr j.isLt)
  simpa [Nat.not_le_of_lt (show i.val < j.val from o)] using entry

#print axioms capacity
end FivePoints
