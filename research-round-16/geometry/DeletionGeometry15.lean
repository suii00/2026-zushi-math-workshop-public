import PivotCapacity15

namespace SixNew
open OldLines15

structure Row where
  onLine : List Nat
  positiveMask : Nat
  positiveCount : Nat
deriving DecidableEq, BEq, Repr

def indices := List.range 21

def mask (xs : List Nat) : Nat := xs.foldl (fun n i => n ||| 2^i) 0

def coordinateRow (i j : Nat) : Row :=
  let signs := indices.map fun k => (FivePoints.orient points[i]! points[j]! points[k]!).sign
  let pos := indices.filter fun k => signs[k]! == 1
  ⟨indices.filter (fun k => signs[k]! == 0), mask pos, pos.length⟩

def coordinateRows : List Row :=
  (indices.flatMap fun i => (indices.filter fun j => i < j).map (coordinateRow i)).eraseDups

def affineLex (p q : Point) : Bool :=
  p.x*q.z < q.x*p.z || (p.x*q.z == q.x*p.z && p.y*q.z < q.y*p.z)

theorem pointOrder : points.size = 21 ∧
    (indices.all fun i => 0 < points[i]!.z &&
      indices.all fun j => decide (j ≤ i) || affineLex points[i]! points[j]!) = true := by
  decide +kernel

structure Deletion where
  a : Nat
  b : Nat
  c : Nat
deriving Inhabited, Repr

def retained (d : Deletion) (i : Nat) : Bool := i != d.a && i != d.b && i != d.c

def gap (x y : Nat) : Nat := (x-y) + (y-x)

/-- The maximum absolute jump at a pivot of rank t in a line of m old
    points is |2t+1-m|+r. The other 6-r new points control its off-line score. -/
def possible (m delta r t : Nat) : Bool :=
  let off := 6-r
  let jump := gap (2*t+1) m + r
  (List.range (off+1)).any fun j =>
    let score := gap (delta+2*j) off
    3 ≤ score && score < jump

structure ActiveRow where
  order : List Nat
  delta : Nat

def restrictRow (d : Deletion) (line : Row) : ActiveRow :=
  let order := line.onLine.filter (retained d)
  let removedPos := (line.positiveMask.testBit d.a).toNat +
                    (line.positiveMask.testBit d.b).toNat + (line.positiveMask.testBit d.c).toNat
  let pos := line.positiveCount - removedPos
  ⟨order, gap (2*pos+order.length) 18⟩

def possiblePivots (line : ActiveRow) (r : Nat) : List Nat :=
  (line.order.zipIdx.filter fun entry => possible line.order.length line.delta r entry.2).map Prod.fst

def activeRows (rows : List Row) (d : Deletion) : List ActiveRow :=
  (rows.map (restrictRow d)).filter fun line => 2 ≤ line.order.length

def easyMask (active : List ActiveRow) : Nat :=
  active.foldl (fun acc line => acc ||| mask (possiblePivots line 0) ||| mask (possiblePivots line 1)) 0

def hardMask (active : List ActiveRow) (d : Deletion) : Nat :=
  mask (indices.filter (retained d)) &&& (2^21-1 ^^^ easyMask active)

def hardCount (h : Nat) : Nat := indices.countP h.testBit

def capacity (h : Nat) (line : ActiveRow) (r : Nat) : Nat :=
  (possiblePivots line r).countP h.testBit

def rowOK (h : Nat) (line : ActiveRow) : Bool :=
  capacity h line 2 ≤ 2 && capacity h line 3 ≤ 2 && capacity h line 4 ≤ 3

def checkHard (active : List ActiveRow) (h : Nat) : Bool :=
  12 ≤ hardCount h && active.all (rowOK h)

/-- Forcing the numeric hard mask shares the result of the first scan during kernel reduction. -/
def force (n : Nat) (f : Nat → Bool) : Bool :=
  match n/1 with
  | 0 => f 0
  | m+1 => f (m+1)

theorem force_eq (n : Nat) (f : Nat → Bool) : force n f = f n := by
  simp [force]
  cases n <;> rfl

def check (rows : List Row) (d : Deletion) : Bool :=
  let active := activeRows rows d
  force (hardMask active d) (checkHard active)

theorem bounds_of_checked {rows : List Row} {d : Deletion} (h : check rows d = true) :
    let active := activeRows rows d
    let required := hardMask active d
    12 ≤ hardCount required ∧ ∀ line ∈ active,
      capacity required line 2 ≤ 2 ∧ capacity required line 3 ≤ 2 ∧ capacity required line 4 ≤ 3 := by
  simp only [check, force_eq, checkHard, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  intro line hl
  have ok := List.all_eq_true.mp h.2 line hl
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.1, ok.1.2, ok.2⟩

end SixNew
