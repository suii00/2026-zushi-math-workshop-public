import Short10Check

namespace PassNim.Large
open PassNim

structure Three10Family where
  oldIndex : Nat → Nat
  records : Nat → Nat

def Three10Family.group (w : Three10Family) (i : Nat) := w.records i % 2^16
def Three10Family.owner (w : Three10Family) (i : Nat) := w.oldIndex (w.group i)
def Three10Family.code (w : Three10Family) (i : Nat) := (w.records i / 2^16) % 2^30
def Three10Family.value (w : Three10Family) (i : Nat) := w.records i / 2^46
def Three10Family.rank (w : Three10Family) (i : Nat) := w.owner i * 2^512 + w.value i

/-- Compare the eight 64-bit lanes in the same order used for archived parent IDs. -/
def archiveRank512 (key : Nat) := digits (2^64) (fun i => field 64 key i) 8

def three10Check (t : Certificate) (base : Nat → Nat) (baseCount : Nat)
    (w : Three10Family) (groups total i : Nat) : Bool :=
  forceNat (w.group i) fun g =>
  forceNat (w.oldIndex g) fun k =>
  forceNat (w.code i) fun q =>
  g < groups && k < baseCount && head10Fits 512 q &&
    (short10Key t q == short10Rank (base k)) &&
    (archiveRank512 (short9Profile t (head10 q) 3) == w.value i) &&
    (i+1 >= total || k * 2^512 + w.value i < w.rank (i+1))

end PassNim.Large
