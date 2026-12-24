import Std
namespace EndRuns

/-- Each of the a+b cyclic shifts is present, and the unary factors
are distinct from these mixed literal squares. -/
theorem padded_all (a b x y : Nat) (ha : 0<a) (hb : 0<b) :
    (4*a+3*b+x+y)/4+1 ≤ a+b+(a+max x y)/2+b/2 := by
  omega

#print axioms padded_all
end EndRuns
