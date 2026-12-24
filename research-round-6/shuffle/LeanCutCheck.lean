import Std

namespace Shuffle.CutCheck

abbrev Word := List Nat

def shift (x d : Nat) := (x+4-d)%4

def meetsDeadline : Word → Word → Nat → Bool
  | q, [], _ => q.isEmpty
  | q, b::s, slack => match q with
    | [] => true
    | a::rest =>
      if a=b then meetsDeadline rest s (slack+1)
      else match slack with
        | 0 => false
        | k+1 => meetsDeadline q s k
termination_by structural _ w _ => w

def pack : Word → Nat
  | [] => 1
  | a::q => a + 4 * pack q

def digits (n code : Nat) : Word :=
  match n with
  | 0 => []
  | k+1 => code%4 :: digits k (code/4)

structure Row where
  words : List Nat
  paths : List Word

/-- Per-edge design. A full verifier checks all outgoing edges at every
vertex, with the same row definition reused wherever that vertex occurs.
When depth<W only the incoming transitions with target length ≤depth
are certified; the source may therefore have length depth+1. -/
def checkArc (W depth : Nat) (prune : Bool) (c d : Nat) (src tgt : Row) : Bool :=
  let accepted := fun (q : Word) =>
    q.length>depth || tgt.words.contains (pack q) ||
      (prune && !tgt.paths.any (fun path => meetsDeadline q path (W-q.length)))
  let validFutures := fun (paths : List Word) =>
    !paths.isEmpty && paths.all (fun p => p.length=2*W-1 && p.all (·<4))
  let futuresCovered := !prune ||
    (validFutures src.paths && validFutures tgt.paths &&
     tgt.paths.all fun p => src.paths.contains (((c :: p.map (fun x => (x+d)%4)).take (2*W-1))))
  c<4 && d<4 && depth>0 && depth≤W && futuresCovered &&
    accepted [shift c d] && src.words.all (fun code =>
      let n := code.log2/2
      let q := digits n code
      let move := fun (r : Word) => accepted (r.map (shift · d))
      match q with
      | [] => false
      | a::rest => n≤W && n≤depth+1 && pack q=code &&
        (a != c || (!rest.isEmpty && move rest)) &&
        (n≥W || n≥depth || move (q++[c])))

end Shuffle.CutCheck
