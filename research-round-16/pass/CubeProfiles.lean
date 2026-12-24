import LargeChecks
import LargeData
import LargeFamily

namespace PassNim.Large
open PassNim

/-- Check one widening witness against the original key and the 2,048 table.
The ordinary data definitions suffice for elaboration and reduction. The proofs
that both game tables are correct are used when interpreting the checked row. -/
def cubeCheck (wide : Certificate) (owner group code value : Nat → Nat)
    (groups count i : Nat) : Bool :=
  forceNat (owner i) fun k =>
  forceNat (family.short k) fun s =>
  forceNat (code i) fun q =>
  (group i < groups) && (k < 137116) && prefixFits 128 q &&
  ((fastProfile largeData q 0 + 2 * fastProfile largeData q 1 +
    512 * fastProfile largeData q 2) == s) &&
  (if family.split s then fastProfile largeData q 3 == family.long k
    else family.long k == 0) &&
  (fastProfile wide q 4 == value i) &&
  (i + 1 >= count || k * 2^4096 + value i < owner (i+1) * 2^4096 + value (i+1))

end PassNim.Large
