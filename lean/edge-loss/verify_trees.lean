import EdgeLoss.TreeCoverage

/-!
Replay every pair of traces sent by replay_trees.cpp --certificates.
Generate the expected input sequence separately by sorted child forests.
This is a computation. See TreeCertificates.md for the proof boundary.
-/

open EdgeLoss.TreeReplay

namespace ReplayTrees

/-- Each forest is a nondecreasing list of codes of rooted trees.
Wrap one forest in parentheses to get a tree one vertex larger. -/
def shapes (limit : Nat) : Array (Array String) := Id.run do
  let mut trees : Array (Array String) := #[#[]]
  let mut forests : Array (Array (List String)) := #[#[[]]]
  for n in [1:limit+1] do
    let layer := forests[n-1]!.map fun f => "(" ++ String.join f ++ ")"
    trees := trees.push (layer.qsort (· < ·))
    if n < limit then
      let mut here := #[]
      for i in [1:n+1] do
        for s in trees[i]! do
          for f in forests[n-i]! do
            if f.head?.all (s ≤ ·) then here := here.push (s :: f)
      forests := forests.push here
  return trees

/-- Preorder numbering. Vertex 0 is its own sentinel parent. -/
def parents (s : String) : Array Nat := Id.run do
  let mut path := []
  let mut p : Array Nat := #[]
  for c in s.toList do
    if c == '(' then
      let k := p.size
      p := p.push (path.headD 0)
      path := k :: path
    else
      path := path.tail
  return p

def vertex (n : Nat) (c : Char) : Option (Fin n) := do
  guard ('a' ≤ c)
  let k := c.toNat - 'a'.toNat
  if h : k < n then some ⟨k,h⟩ else none

def moves (n : Nat) : List Char → Option (List (Move (Fin n)))
  | [] => some []
  | 'J' :: a :: b :: c :: t => do
      return .jump (← vertex n a) (← vertex n b) (← vertex n c) :: (← moves n t)
  | 'F' :: t => do return .fill :: (← moves n t)
  | 'E' :: t => do return .emit :: (← moves n t)
  | 'S' :: c :: t => do return .send (← vertex n c) :: (← moves n t)
  | 'R' :: c :: t => do return .receive (← vertex n c) :: (← moves n t)
  | _ => none

def traceOf (n : Nat) (s : String) : Option (List (Move (Fin n))) :=
  if s == "-" then some [] else moves n s.toList

/-- The input is one row per target. Compare shape and target with
the local enumeration before decoding the hole and both traces. -/
def row (k : Nat) (code : String) (mask : Nat) (s : String) :
    Option (Cert (Fin (k+1))) := do
  let [shape, goal, h, left, right] := s.trimAscii.toString.splitOn " " | none
  guard (shape == code && goal == toString mask)
  let i ← h.toNat?
  guard (i ≤ k+1)
  let hole := if lt : i < k+1 then some (⟨i,lt⟩ : Fin (k+1)) else none
  return ⟨← traceOf (k+1) left, hole, ← traceOf (k+1) right⟩

def audit (input : IO.FS.Stream) : IO Unit := do
  let catalog := shapes 12
  let mut total := 0
  let mut holes := 0
  let mut steps := 0
  for k in [0:12] do
    let mut checked := 0
    for code in catalog[k+1]! do
      let p := parents code
      unless p.size == k+1 do throw <| IO.userError s!"wrong size: {code}"
      let R := fun x y : Fin (k+1) => p[x.val]? = some y.val
      let H := SimpleGraph.fromRel R
      let goals := leafTargets R
      if goals.isEmpty then throw <| IO.userError s!"no goal: {code}"
      let mut traces := #[]
      for Q in goals do
        let mask : Nat := ∑ x ∈ Q, 2^x.val
        let line ← input.getLine
        let some c := row k code mask line
          | throw <| IO.userError s!"expected {code} {mask} and a well-formed certificate"
        traces := traces.push c
        checked := checked + 1
        holes := holes + c.hole.isSome.toNat
        steps := steps + c.full.length + c.alt.length
      unless batch H 0 goals traces.toList do
        throw <| IO.userError s!"invalid batch for {code}"
    total := total + checked
    IO.println s!"{k+1} trees {catalog[k+1]!.size} targets {checked}"
  unless (← input.getLine).isEmpty do throw <| IO.userError "unexpected trailing input"
  IO.println s!"certificates {total} internal-holes {holes} moves {steps}"

end ReplayTrees

def main : IO Unit := do ReplayTrees.audit (← IO.getStdin)
