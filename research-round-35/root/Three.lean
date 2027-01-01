import Mathlib.Tactic.Linarith

namespace Round35.Three

-- n = 10 was excluded by the small-board equality classification.
theorem reduce {n d τ α : ℤ} (large : 7 ≤ n) (size : n = α+τ)
    (cover : 2*d ≤ τ) (indep : 2*d+2 ≤ α)
    (small : n ≤ 18 → 5*d ≤ n) (ten : n = 10 → d ≤ 1)
    (fails : ¬ 4*d+3 ≤ n) :
    n = 4*d+2 ∧ τ = 2*d ∧ α = τ+2 ∧ 10 ≤ τ := by
  omega

-- D and U on the first arm, then on the second. A and B denote
-- independence numbers. w and v denote the corresponding white counts.
theorem arms {A B M F₁ U₁ F₂ U₂ w₁ v₁ w₂ v₂ : ℤ}
    (limit : 2*M ≤ A+B+2)
    (one : A ≤ w₁+v₁) (two : B ≤ w₂+v₂)
    (f₁ : A ≤ 2*F₁) (u₁ : A-1 ≤ 2*U₁)
    (f₂ : B ≤ 2*F₂) (u₂ : B-1 ≤ 2*U₂)
    (mix₁ : 1+F₁+v₂ ≤ M) (mix₂ : 1+U₁+w₂ ≤ M)
    (mix₃ : 1+F₂+v₁ ≤ M) (mix₄ : 1+U₂+w₁ ≤ M) :
    F₁ = (A+1)/2 ∧ U₁ = A/2 ∧ F₂ = (B+1)/2 ∧ U₂ = B/2 ∧
    w₁ = F₁ ∧ v₁ = U₁ ∧ w₂ = F₂ ∧ v₂ = U₂ := by
  omega

-- Translate the two individual scores and their sum to the tests in fits.
theorem cutoff {a w v c D U S : ℤ}
    (d : w = (a+2)/2) (u : v = (a+1)/2)
    (sd : D ≤ 2*a+c+4*(w-(a+1)))
    (su : U ≤ 2*a+c+4*(v-(a+1)))
    (ss : S ≤ 4*a+2*c+4*(w+v-2*(a+1))) :
    D ≤ c-2*(a%2) ∧ U ≤ c-4+2*(a%2) ∧ S ≤ 2*c-4 := by
  omega

#print axioms reduce
#print axioms arms
#print axioms cutoff

end Round35.Three
