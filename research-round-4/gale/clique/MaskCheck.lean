import Std

namespace Gale.BoxMasks

abbrev Rows := Nat → Nat → Nat → Nat

def union (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => union f n ||| f n

def options (r : Rows) (s a b c : Nat) : Nat :=
  union (fun i => r i b c) a ||| union (fun j => r a j c) b |||
    union (fun k => r a b k) c ||| union (fun t => r a b c <<< (t+1)) s

def terminalMask (s a b c : Nat) :=
  if a+b+c=0 then 2^s-1 else if (a=0 ∧ b=0) ∨ (a=0 ∧ c=0) ∨ (b=0 ∧ c=0) then 1 else 0

def valid (r : Rows) (s a b c : Nat) :=
  let full := 2^s-1
  r a b c == terminalMask s a b c ||| (full ^^^ ((options r s a b c) &&& full))

end Gale.BoxMasks
