import Incidence15

namespace SixNew.Incidence

def freshMeet (l m : Vec) : Option Vec :=
  let p := canon (cross l m)
  if p.z != 0 && !old.contains p then some p else none

def central : List Vec := through rich origin

def fiveOld : List Vec :=
  (coordinateRows.filter fun row => row.onLine.length == 5).map lineFor

def radialCoordinate (p : Vec) : Int := if p.x == 0 then p.y else p.x

set_option maxHeartbeats 0
set_option maxRecDepth 500000

/-- The origin is between old points on each of its three old multi-point lines. -/
theorem central_rays : central.length = 3 ∧
    (central.all fun l =>
      let onLine := old.filter fun p => dot l p == 0
      onLine.length == 3 &&
        onLine.any (fun p => radialCoordinate p < 0) &&
        onLine.any (fun p => radialCoordinate p > 0)) = true := by
  decide +kernel

/-- No outside finite point belongs to a central line and a five-old line. -/
theorem central_five : fiveOld.length = 3 ∧
    (central.all fun l => fiveOld.all fun m => (freshMeet l m).isNone) = true := by
  unfold fiveOld
  rw [← rows_correct]
  decide +kernel

/-- An ordinary line through an outside intersection of two rich lines
    has no outside intersection on a rich line with another ordinary line. -/
theorem ordinary_intersections :
    (ordinarySupport.all fun l => ordinary.all fun m =>
      match freshMeet l m with
      | none => true
      | some p => (through rich p).isEmpty) = true := by
  decide +kernel

/-- The nine ordinary lines in `ordinarySupport` have 30 unordered pairs
    that intersect at finite points outside the old set. -/
theorem rare_pair_count :
    (ordinarySupport.flatMap fun l => ordinarySupport.filterMap (freshMeet l)).length = 60 := by
  decide +kernel

/-- No three of the nine ordinary supports concur at an outside finite point. -/
theorem rare_no_concurrency :
    (ordinarySupport.all fun l => ordinarySupport.all fun m =>
      match freshMeet l m with
      | none => true
      | some p => (through ordinarySupport p).length == 2) = true := by
  decide +kernel

#print axioms central_rays
#print axioms central_five
#print axioms ordinary_intersections
#print axioms rare_pair_count
#print axioms rare_no_concurrency
end SixNew.Incidence
