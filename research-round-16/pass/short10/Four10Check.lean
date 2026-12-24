import Three10Check
import Four10Profile

namespace PassNim.Large
open PassNim

structure Four10Family where
  parentIndex : Nat → Nat
  records : Nat → Nat

def Four10Family.group (w : Four10Family) (i : Nat) := w.records i % 2^14
def Four10Family.parent (w : Four10Family) (i : Nat) := w.parentIndex (w.group i)
def Four10Family.code (w : Four10Family) (i : Nat) := (w.records i / 2^14) % 2^30
def Four10Family.value (w : Four10Family) (i : Nat) := w.records i / 2^44
def Four10Family.rank (w : Four10Family) (i : Nat) := w.parent i * 2^4096 + w.value i

def parentOwner (three : Three10Family) (baseCount parent : Nat) : Nat :=
  if parent < baseCount then parent else three.owner (parent-baseCount)

def parentCode (base : Nat → Nat) (three : Three10Family) (baseCount parent : Nat) : Nat :=
  if parent < baseCount then short10Code (base parent) else three.code (parent-baseCount)

def splitOwnerCheck (three : Three10Family) (used : Nat → Bool) (group : Nat) := used (three.oldIndex group)

def four10Check (t : Certificate) (base : Nat → Nat) (baseCount : Nat)
    (three : Three10Family) (threeCount : Nat) (used : Nat → Bool)
    (w : Four10Family) (groups total i : Nat) : Bool :=
  forceNat (w.group i) fun g =>
  forceNat (w.parentIndex g) fun p =>
  forceNat (w.code i) fun q =>
  g < groups && p < baseCount+threeCount && quadFits q &&
    (short10Key t q == short10Rank (base (parentOwner three baseCount p))) &&
    (if p < baseCount then !used p
      else archiveRank512 (short9Profile t (head10 q) 3) == three.value (p-baseCount)) &&
    (quadProfile t q == w.value i) &&
    (i+1 >= total || p * 2^4096 + w.value i < w.rank (i+1))

end PassNim.Large
