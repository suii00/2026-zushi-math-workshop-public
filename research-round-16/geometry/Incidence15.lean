import DeletionTable15

namespace SixNew.Incidence
open OldLines15 Lean Elab Term

structure Vec where
  x : Int
  y : Int
  z : Int
deriving DecidableEq, BEq, Repr, ToExpr, Inhabited

def fromPoint (p : Point) : Vec := ⟨p.x,p.y,p.z⟩
def cross (a b : Vec) : Vec :=
  ⟨a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x⟩
def dot (a b : Vec) : Int := a.x*b.x + a.y*b.y + a.z*b.z

def canon (v : Vec) : Vec :=
  let g : Int := v.x.natAbs.gcd (v.y.natAbs.gcd v.z.natAbs)
  let k := if v.z < 0 || (v.z == 0 && (v.y < 0 || (v.y == 0 && v.x < 0))) then -g else g
  ⟨v.x/k,v.y/k,v.z/k⟩

def old := points.toList.map (canon ∘ fromPoint)
def origin : Vec := ⟨0,0,1⟩
def lineFor (row : Row) := canon (cross (fromPoint points[row.onLine[0]!]!)
                                        (fromPoint points[row.onLine[1]!]!))

def through (lines : List Vec) (p : Vec) := lines.filter fun l => dot l p == 0

def intersections (ls : List Vec) : List Vec :=
  ((ls.flatMap fun l => ls.map fun m => canon (cross l m)).filter
    fun p => p.z != 0 && !old.contains p).eraseDups

-- These literal lists are computational shortcuts; the equalities below check
-- each one against its coordinate construction.
elab "allOldLines15%" : term => return toExpr (rows.map lineFor)
elab "richOldLines15%" : term => return toExpr ((rows.filter fun r => 3 ≤ r.onLine.length).map lineFor)
def allLines : List Vec := allOldLines15%
def rich : List Vec := richOldLines15%
elab "outside15%" : term => return toExpr (intersections rich)
def outside : List Vec := outside15%

def ordinary : List Vec := allLines.filter fun l => !rich.contains l
def exceptional : List Vec := outside.filter fun p => !(through ordinary p).isEmpty
def ordinarySupport : List Vec := exceptional.flatMap (through ordinary)

set_option maxHeartbeats 0
set_option maxRecDepth 500000

theorem list_sources : allLines = coordinateRows.map lineFor ∧
    rich = ((coordinateRows.filter fun r => 3 ≤ r.onLine.length).map lineFor) ∧
    outside = intersections rich := by
  rw [← rows_correct]
  decide +kernel

/-- The equation obtained from each pair vanishes at exactly the stored old indices. -/
theorem equations_agree :
    (coordinateRows.all fun r => (lineFor r).x != 0 || (lineFor r).y != 0) = true ∧
    (coordinateRows.all fun r => indices.all fun j =>
      (dot (lineFor r) (fromPoint points[j]!) == 0) == r.onLine.contains j) = true := by
  rw [← rows_correct]
  decide +kernel

/-- Complete classification of finite intersections of two old rich lines
    outside the published configuration, and of ordinary old lines through them. -/
theorem census :
    allLines.length = 153 ∧ allLines.eraseDups = allLines ∧
    rich.length = 18 ∧ rich.eraseDups = rich ∧ outside.length = 76 ∧
    outside.countP (fun p => (through rich p).length == 2) = 75 ∧
    outside.filter (fun p => 3 ≤ (through rich p).length) = [origin] ∧
    (through rich origin).length = 3 ∧ through ordinary origin = [] ∧
    exceptional.length = 9 ∧ ordinarySupport.eraseDups.length = 9 ∧
    (exceptional.all fun p => (through ordinary p).length == 1 &&
       (through rich p).all fun l => dot l origin != 0) = true := by
  decide +kernel

#print axioms list_sources
#print axioms equations_agree
#print axioms census
end SixNew.Incidence
