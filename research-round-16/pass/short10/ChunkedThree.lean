import ChunkedProfile
import Three10Check

namespace PassNim.Large
open PassNim

def fasterThree10Check (base : Nat → Nat) (baseCount : Nat)
    (w : Three10Family) (groups total i : Nat) : Bool :=
  forceNat (w.group i) fun g =>
  forceNat (w.oldIndex g) fun k =>
  forceNat (w.code i) fun q =>
  g < groups && k < baseCount && head10Fits 512 q &&
    (chunkedShort10Key q == short10Rank (base k)) &&
    (archiveRank512 (chunkedProfile (head10 q) 3) == w.value i) &&
    (i+1 >= total || k * 2^512 + w.value i < w.rank (i+1))

theorem fasterThree10Check_eq (base : Nat → Nat) (baseCount : Nat)
    (w : Three10Family) (groups total : Nat) :
    fasterThree10Check base baseCount w groups total =
      three10Check projectedData base baseCount w groups total := by
  funext i
  simp only [fasterThree10Check, three10Check, chunkedProfile_eq, chunkedShort10Key_eq]

end PassNim.Large
