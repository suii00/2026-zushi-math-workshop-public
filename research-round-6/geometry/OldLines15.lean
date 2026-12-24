import Std

namespace OldLines15
structure Point where
  x : Int
  y : Int
  z : Int
deriving Inhabited

-- Homogeneous integer coordinates in the same lexicographic order as rich15.py.
def points : Array Point := #[
  ⟨-3,1,1⟩, ⟨-28,44,11⟩, ⟨-2,1,1⟩, ⟨-961,961,520⟩, ⟨-1,1,1⟩,
  ⟨-35,13,40⟩, ⟨-8,-64,11⟩, ⟨-1,-1,2⟩, ⟨0,-961,260⟩, ⟨0,-2,1⟩,
  ⟨0,1,1⟩, ⟨11,-59,40⟩, ⟨1,-7,2⟩, ⟨1,-1,2⟩, ⟨12,23,20⟩, ⟨1,-5,1⟩,
  ⟨1,1,1⟩, ⟨3,5,2⟩, ⟨961,961,520⟩, ⟨2,4,1⟩, ⟨36,20,11⟩]

def onLine (a b c : Point) : Bool :=
  (a.y*b.z-a.z*b.y)*c.x + (a.z*b.x-a.x*b.z)*c.y + (a.x*b.y-a.y*b.x)*c.z == 0

def required : List Nat := [1,3,5,6,8,11,14,18,20]
def crowded : List Nat := [3,5,8,11,14,18]

def checkLine (i j : Nat) : Bool :=
  let line := (List.range 21).filter (fun k => onLine points[i]! points[j]! points[k]!)
  let hits := line.filter required.contains
  hits.isEmpty ||
    (line.length ≤ 3 && (hits.length < 3 || hits.all crowded.contains))

set_option maxHeartbeats 1200000 in
theorem oldLineCertificate (i j : Fin 21) (o : i < j) : checkLine i.val j.val = true := by
  have table : (List.range 21).all (fun u =>
       (List.range 21).all (fun v => decide (v ≤ u) || checkLine u v)) = true := by decide +kernel
  have row := List.all_eq_true.mp table i.val (List.mem_range.mpr i.isLt)
  have entry := List.all_eq_true.mp row j.val (List.mem_range.mpr j.isLt)
  simpa [Nat.not_le_of_lt (show i.val < j.val from o)] using entry

#print axioms oldLineCertificate
end OldLines15
