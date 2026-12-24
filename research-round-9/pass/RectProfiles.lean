import MultiProfiles
namespace PassNim.Large
open PassNim

/-- Only the first two heaps index the certified table.
The third may use all eight fixed-width prefix bits. -/
def rectFits (q : Nat) : Bool :=
  (wordHead q).a < 64 && (wordHead q).b < 64 && (wordHead q).c < 128

def rectCheck (w : Replacement) (g n i : Nat) : Bool :=
  forceNat (w.owner i) fun k =>
  forceNat (family.short k) fun s =>
  forceNat (w.code i) fun q =>
  (w.group i < g) && (k < 137116) && rectFits q &&
  ((fastProfile largeData q 0 + 2*fastProfile largeData q 1 + 512*fastProfile largeData q 2) == s) &&
  (if family.split s then fastProfile largeData q 3 == family.long k else family.long k == 0) &&
  (fastProfile largeData q 4 == w.value i) &&
  (i+1 >= n || w.rank i < w.rank (i+1))

end PassNim.Large
