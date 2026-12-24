import Std

namespace MonotoneRuns

/-- Counting lemma for the four windows when both run subsequences increase. -/
theorem both_increase (a b c d e f g : Nat)
    (ha : 0 < a) (hb : 0 < b)
    (h₁ : a < c) (_h₂ : c < e) (h₃ : e < g) (h₄ : b < d) (h₅ : d < f) :
    (a+b+c+d+e+f+g)/4 ≤ a/2+b/2+c/2+d/2+f/2+g/2 := by omega

/-- Counting lemma for the two windows when one subsequence decreases. -/
theorem opposite (a b c d e f g : Nat)
    (ha : 0 < a) (hf : 0 < f)
    (h₁ : a < c) (h₂ : c < e) (h₃ : e < g) (h₄ : f < d) (h₅ : d < b) :
    (a+b+c+d+e+f+g)/4 + 2 ≤
      g/2+b/2+(c+1)/2+(d+1)/2+(e+1)/2+(f+1)/2 := by omega

#print axioms both_increase
#print axioms opposite
end MonotoneRuns
