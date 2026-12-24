import GPFTribonacci
import VanEckReturn
import Lean.Data.Json
import Std.Data.HashMap

open Lean GPFTribonacci

namespace WorkshopExchange

def schema : String := "zushi-workshop.orbit/v1"
def maxTerms : Nat := 2048
def maxSeed : Nat := 1000000

inductive Problem where
  | gpf (seed : State)
  | vanEck

structure CycleWitness where
  start : Nat
  period : Nat
  deriving FromJson, ToJson

def parseProblem (input : Json) : Except String Problem := do
  unless (← input.getObjValAs? String "schema") == schema do
    throw "unsupported orbit schema"
  let problem ← input.getObjValAs? String "problem"
  let seed ← input.getObjValAs? (List Nat) "seed"
  match problem, seed with
  | "10", [a, b, c] =>
    let state : State := ⟨a, b, c⟩
    if a ≤ maxSeed && b ≤ maxSeed && c ≤ maxSeed && state.primeB then
      return .gpf state
    throw "problem 10 requires three primes up to 1000000"
  | "10", _ => throw "problem 10 requires three primes up to 1000000"
  | "12", [0] => return .vanEck
  | "12", _ => throw "problem 12 requires seed [0]"
  | _, _ => throw "unsupported problem"

def Problem.seed : Problem → Array Nat
  | .gpf s => #[s.a, s.b, s.c]
  | .vanEck => #[0]

def Problem.id : Problem → String
  | .gpf _ => "10"
  | .vanEck => "12"

def checkLength (problem : Problem) (length : Nat) : Except String Unit := do
  unless problem.seed.size ≤ length && length ≤ maxTerms do
    throw "length must cover the seed and be at most 2048"

private def vanEckPrefix (length : Nat) : Array Nat := Id.run do
  let mut terms := #[0]
  for _ in [1:length] do
    let previous := VanEckReturn.last (fun index => terms[index]!) terms.back! (terms.size - 1)
    terms := terms.push (if previous == 0 then 0 else terms.size - previous)
  return terms

private def gpfPrefix (seed : State) (length : Nat) : Array Nat := Id.run do
  let mut terms := #[seed.a, seed.b, seed.c]
  let mut state := seed
  for _ in [3:length] do
    state := step state
    terms := terms.push state.c
  return terms

private def firstCycle (terms : Array Nat) : Option CycleWitness := Id.run do
  let mut seen : Std.HashMap (Nat × Nat × Nat) Nat := {}
  for index in [:terms.size - 2] do
    let state := (terms[index]!, terms[index + 1]!, terms[index + 2]!)
    if let some start := seen[state]? then
      return some ⟨start, index - start⟩
    seen := seen.insert state index
  return none

def generate (input : Json) : Except String Json := do
  let problem ← parseProblem input
  let length ← input.getObjValAs? Nat "length"
  checkLength problem length
  let (terms, cycle) := match problem with
    | .gpf seed =>
      let terms := gpfPrefix seed length
      (terms, firstCycle terms)
    | .vanEck => (vanEckPrefix length, none)
  return Json.mkObj [("schema", toJson schema), ("problem", toJson problem.id),
    ("seed", toJson problem.seed), ("terms", toJson terms), ("cycle", toJson cycle)]

def verify (input : Json) : Except String Json := do
  let problem ← parseProblem input
  let terms ← input.getObjValAs? (Array Nat) "terms"
  checkLength problem terms.size
  let cycle ← input.getObjValAs? (Option CycleWitness) "cycle"
  match problem with
  | .gpf seed =>
    unless terms[:3].toArray == problem.seed && checkPath seed (terms.toList.drop 3) do
      throw "terms do not follow the recurrence"
    if let some witness := cycle then
      unless witness.start + witness.period + 3 ≤ terms.size &&
          checkRepeat seed witness.start witness.period do
        throw "cycle does not repeat an observed state"
  | .vanEck =>
    unless terms == vanEckPrefix terms.size do
      throw "terms do not follow the recurrence"
    if cycle.isSome then
      throw "only problem 10 accepts a cycle witness"
  return Json.mkObj [("ok", toJson true), ("terms", toJson terms.size), ("cycle", toJson cycle.isSome)]

end WorkshopExchange

def main (args : List String) : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  let result := do
    let json ← Json.parse input
    match args with
    | ["generate"] => WorkshopExchange.generate json
    | ["verify"] => WorkshopExchange.verify json
    | _ => throw "expected generate or verify"
  match result with
  | .ok value =>
    IO.println value.compress
    return 0
  | .error message =>
    IO.println (Json.mkObj [("ok", toJson false), ("error", toJson message)]).compress
    return 1
