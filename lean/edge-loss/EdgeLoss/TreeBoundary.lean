module

public import EdgeLoss.TreeReplay

@[expose] public section

/-!
# Kernel checks at the twelve-point boundary

The three path targets and the fork from Rigidity §4 are verified at
the TreeWords bounds. These are witnesses, not a proof of optimality.
-/

namespace EdgeLoss.TreeReplay.Boundary

open TreeWords

/-- A path 0 to 7 and arms 7–8–9, 7–10–11. -/
abbrev fork := SimpleGraph.fromRel fun x y : Fin 12 =>
  (x.val = 10 ∧ y.val = 7) ∨ (x.val ≠ 10 ∧ x.val = y.val + 1)

abbrev Trace := List (Move (Fin 12))

/-- Repeated parts of the four full-start traces. -/
def first : Trace :=
  [.emit,.jump 2 1 0,.send 1,.jump 4 3 2,.jump 1 2 3,
   .jump 6 5 4,.jump 3 4 5,.jump 8 7 6,.jump 5 6 7]

def toTwo : Trace := [.fill,.send 1,.fill,.jump 0 1 2]
def toThree : Trace := toTwo ++ [.fill,.send 1,.jump 1 2 3]
def toFour : Trace := toThree ++ toTwo ++ [.jump 2 3 4]
def toFive : Trace := toFour ++ toThree ++ [.jump 3 4 5]

/-- For each alternative start the hole is at 6. -/
def initial : Trace := [.jump 8 7 6,.jump 5 6 7,.jump 3 4 5,.jump 1 2 3,.send 1]

/-- Two different ways to reach the same local configuration below 8. -/
def common (middle : Trace) : Cert (Fin 12) :=
  let last := toThree ++ [.fill,.send 1]
  ⟨first ++ middle ++ toFive ++ [.jump 5 6 7] ++ toFive ++ last,
   some 6,
   initial ++ middle ++ [.jump 5 6 7,.fill,.jump 0 1 2,.jump 2 3 4] ++
     toThree ++ [.jump 3 4 5] ++ last⟩

def pathA := common [.jump 10 9 8,.jump 8 7 6]
def forkA := common [.jump 10 7 6]

def pathB : Cert (Fin 12) :=
  let middle : Trace := [.jump 10 9 8,.jump 7 8 9]
  let last := [.jump 4 5 6] ++ toFour ++ toTwo
  ⟨first ++ middle ++ toFive ++ toFour ++ last,
   some 6,
   initial ++ middle ++ [.fill,.jump 0 1 2,.jump 2 3 4] ++ last⟩

def pathC : Cert (Fin 12) := ⟨pathB.full ++ [.fill],some 6,pathB.alt ++ [.fill]⟩

def cost (c : Cert (Fin 12)) := (pairs (word c.alt), singles (word c.alt))

theorem checked :
    verify (SimpleGraph.pathGraph 12) 0 {1,3,5,7,11} pathA = true ∧
    verify (SimpleGraph.pathGraph 12) 0 {2,4,6,9,11} pathB = true ∧
    verify (SimpleGraph.pathGraph 12) 0 {0,2,4,6,9,11} pathC = true ∧
    verify fork 0 {1,3,5,7,9,11} forkA = true ∧
    cost pathA = (8,6) ∧ cost pathB = (8,5) ∧ cost pathC = (9,5) ∧ cost forkA = (8,6) := by
  decide +kernel

end EdgeLoss.TreeReplay.Boundary
