import LargeBound
import LargeChecks
namespace PassNim.Large
open PassNim

structure Replacement where
  group : Nat → Nat
  oldIndex : Nat → Nat
  code : Nat → Nat
  value : Nat → Nat

def Replacement.owner (w : Replacement) (i : Nat) := w.oldIndex (w.group i)
def Replacement.rank (w : Replacement) (i : Nat) := w.owner i * 2^4096 + w.value i

def replacementCheck (w : Replacement) (g n i : Nat) : Bool :=
  forceNat (w.owner i) fun k =>
  forceNat (family.short k) fun s =>
  forceNat (w.code i) fun q =>
  (w.group i < g) && (k < 137116) && prefixFits 64 q &&
  ((fastProfile largeData q 0 + 2*fastProfile largeData q 1 + 512*fastProfile largeData q 2) == s) &&
  (if family.split s then fastProfile largeData q 3 == family.long k else family.long k == 0) &&
  (fastProfile largeData q 4 == w.value i) &&
  (i+1 >= n || w.rank i < w.rank (i+1))

end PassNim.Large
