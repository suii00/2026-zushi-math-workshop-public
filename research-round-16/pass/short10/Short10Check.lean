import Short9Check

namespace PassNim.Large
open PassNim

def head10 (code : Nat) : Heaps := ⟨code / 1048576, (code / 1024) % 1024, code % 1024⟩

def head10Fits (side code : Nat) : Bool :=
  let h := head10 code
  h.a < side && h.b < side && h.c < side

/-- The archive orders the low 64 reply bits first, then the upper nine. -/
def archiveRank (key : Nat) : Nat := (key % 2^64)*512 + key / 2^64

def short10Key (t : Certificate) (code : Nat) : Nat :=
  let h := head10 code
  archiveRank (short9Profile t h 0 + 2 * short9Profile t h 1 + 512 * short9Profile t h 2)

def short10Code (entry : Nat) : Nat := entry % 2^30
def short10Rank (entry : Nat) : Nat := entry / 2^30

def short10Check (t : Certificate) (entries : Nat → Nat) (count i : Nat) : Bool :=
  forceNat (entries i) fun entry =>
  forceNat (short10Code entry) fun code =>
  head10Fits 1024 code && (short10Key t code == short10Rank entry) &&
    (i+1 >= count || short10Rank entry < short10Rank (entries (i+1)))

end PassNim.Large
