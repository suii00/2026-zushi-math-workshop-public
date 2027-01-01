import Mathlib.Tactic.Linarith

namespace Round36.Twelve

-- A is the independence number of the residual graph, N its order.
-- b=0, K=r and L=0 leave only singletons and free triangles.
theorem count {A N t r B : ℤ}
    (deficit : N - 2*A = 2*t - r)
    (size : N = 2*B + 3*r)
    (independent : B+r ≤ A) (gap : r ≤ t) : t = r := by
  omega

-- Three estimates on z. The term g uses a second estimate on the same
-- F+M; that estimate need not use the same two plays.
theorem tight {ν t r z s K β L g b : ℤ}
    (nonneg : 0 ≤ L ∧ 0 ≤ β ∧ 0 ≤ b ∧ K ≤ r)
    (one : z ≤ ν + 2*t - 2*K + β - 3*L)
    (two : g = 2*(ν-t) - s - z)
    (forward : β + 2*(r-K) ≤ g) (matched : b ≤ g)
    (three : z + 1 ≤ ν - t + r + s)
    (parts : b = 0 → K = r → L = 0 → t = r) :
    5*z+2+g+3*L ≤ 7*ν-4*t ∧
    (5*z+2 = 7*ν-4*t → t = r ∧ z = ν ∧ ν = 2*t+1 ∧ s = 1) := by
  have est : 5*z+2+g+3*L ≤ 7*ν-4*t := by omega
  refine ⟨est, ?_⟩
  intro h
  have tr := parts (by omega) (by omega) (by omega)
  omega

theorem strict {ν t z d : ℤ}
    (cost : 2*d ≤ z) (upper : 5*z+2 ≤ 7*ν-4*t)
    (parity : 5*z+2 = 7*ν-4*t → z = 2*t+1) :
    10*d+3 ≤ 7*ν-4*t := by
  by_contra h
  have eqn := parity (by omega)
  omega

theorem twelve {d t : ℤ}
    (cover : 2*d ≤ 12+t) (positive : 0 < t → 2*d < 12+t)
    (upper : 10*d+3 ≤ 7*12-4*t) : d ≤ 6 := by
  omega

#print axioms count
#print axioms tight
#print axioms strict
#print axioms twelve

end Round36.Twelve
