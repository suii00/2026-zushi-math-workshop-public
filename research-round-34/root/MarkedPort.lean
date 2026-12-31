import Mathlib.Tactic.Linarith

namespace MarkedPort

/-- The two procedures protect u+j and v+k pegs as well as the fixed reserve m.
    j,k count the occupied endpoints, including those on forward edges. -/
theorem scores {α c r s δ n m z b e t u v j k F M d : ℤ}
    (indep : α = c+r+δ) (extra : m = r+n)
    (gain : z = 2*n+max b (e+t))
    (sum : -4 ≤ 4*(u+j-δ)-2*s-2*(e+t) + (4*(v+k-δ)-2*s-2*(e+t)))
    (first : u+j+m ≤ F) (both : v+k+m ≤ M)
    (previous : 2*δ+s+2*m+b-1 ≤ F+M)
    (one : d ≤ α-F) (two : d ≤ α-1-M) :
    2*δ+2*r+s+z-1 ≤ F+M ∧ 2*d ≤ 2*c-s-z := by
  omega

/-- The exits to a third port have already been counted when charging one point. -/
theorem count {r a s b e j q z t : ℤ}
    (ports : 6*(r-a) ≤ 3*(t-r)+2*(s+e+q)+6*j)
    (gain : z = 2*j+max b (e+q))
    (nn : 0 ≤ j) (other : 0 ≤ b) :
    9*r-3*t-2*s-3*z ≤ 6*a ∧ b ≤ z := by
  omega

theorem bound {α τ c d t r s a b z : ℤ}
    (cover : τ = c+2*t) (gap : r ≤ t)
    (small : 2*d ≤ c+3*t-a+4*b)
    (counted : 9*r-3*t-2*s-3*z ≤ 6*a) (matched : b ≤ z)
    (marks : 2*d ≤ 2*c-s-z)
    (leaves : 2*d ≤ c+r+2*s-1)
    (odd : 2*d ≤ c+3*t) (half : 2*d+1 ≤ α) :
    332*d+13 ≤ 193*τ ∧ 718*d+206 ≤ 193*(α+τ) ∧
    (2*d+2 ≤ α → 718*d+399 ≤ 193*(α+τ)) ∧
    (2*d ≤ c+r+s-1 → 191*d+13 ≤ 109*τ ∧ 409*d+122 ≤ 109*(α+τ)) := by
  have step : 12*d ≤ 6*c+21*t-9*r+2*s+27*z := by linarith
  have twice : 182*d ≤ 145*c+49*t-25 := by linarith
  have total : 664*d+25 ≤ 386*τ := by linarith
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro stronger
  have once : 116*d ≤ 85*c+37*t-25 := by linarith
  have improved : 382*d+25 ≤ 218*τ := by linarith
  omega

#print axioms scores
#print axioms count
#print axioms bound

end MarkedPort
