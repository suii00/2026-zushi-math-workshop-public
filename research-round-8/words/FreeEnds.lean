import Std
namespace EndRuns

/-- Number of available starts in the central periodic window, up to one period. -/
def rot3 (a b s t : Nat) := min (a+b) (b+min s a+min t a+1)
def unary (a b s t : Nat) := (max a (max s t))/2 + b/2

theorem free_ends (a b s t : Nat) (ha : 0<a) (hb : 0<b) (hs : 0<s) (ht : 0<t) :
    (2*a+3*b+s+t)/4+1 ≤ rot3 a b s t + unary a b s t := by
  unfold rot3 unary
  omega

#print axioms free_ends
end EndRuns
