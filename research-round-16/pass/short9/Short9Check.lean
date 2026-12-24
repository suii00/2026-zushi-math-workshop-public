import LargeChecks

namespace PassNim.Large
open PassNim

def head9 (code : Nat) : Heaps := ⟨code / 262144, (code / 512) % 512, code % 512⟩

def head9Fits (code : Nat) : Bool :=
  let h := head9 code
  h.a < 512 && h.b < 512 && h.c < 512

def short9Profile (t : Certificate) (h : Heaps) (d : Nat) : Nat :=
  let r := 2^d
  forceNat (h.a*r) fun a =>
  forceNat (h.b*r) fun b =>
  forceNat (h.c*r) fun c =>
  digits (2^r) (fun i => digit c r (t.value true (a+i/r) (b+i%r))) (r*r)

def short9Key (t : Certificate) (code : Nat) : Nat :=
  let h := head9 code
  short9Profile t h 0 + 2 * short9Profile t h 1 + 512 * short9Profile t h 2

def short9Code (entry : Nat) : Nat := entry % 2^27
def short9Mask (entry : Nat) : Nat := entry / 2^27

/-- A record contains 27 bits for the prefix and 73 bits for its replies.
The next record is compared even at shard boundaries. -/
def short9Check (t : Certificate) (entries : Nat → Nat) (count i : Nat) : Bool :=
  forceNat (entries i) fun entry =>
  forceNat (short9Code entry) fun code =>
  head9Fits code && (short9Key t code == short9Mask entry) &&
    (i+1 >= count || short9Mask entry < short9Mask (entries (i+1)))

end PassNim.Large
