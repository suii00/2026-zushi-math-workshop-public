module

public import Init

@[expose] public section

namespace EdgeLoss.CombStem

/-- The four bridge letters X,Y,Z,W stand for U,C,D,L at the centre.
b is the number of expensive arms, y the number of other arms
that have no jump from their first point over the centre. -/
theorem accounts {p b y m d u v r X Y Z W : Int}
    (nonnegative : 0 ≤ r)
    (arms : p = b + m + y)
    (out : u ≤ 2*b)
    (second : u ≤ b + v)
    (centre : d + r + Z + W ≤ 1 + u + Y)
    (starts : m ≤ d)
    (used : y + v + X ≤ d + W + r) :
    p ≤ 4*b + 2*(1+Y-Z) - X - W ∧
    p - 3*b - (1+Y-Z) + W ≤ y := by omega

/-- For either first letter the two potential estimates give the price
of covering h excess arms. B is 1+Y-Z, A is 2B-X-W.
E includes the cost on the path and Y+Z+W. -/
theorem prices {p b y A B E t c : Int}
    (slope : 1 ≤ c)
    (available : p ≤ 4*b + A)
    (second : p-3*b-B ≤ y)
    (small : 2*t+c*(A-3) ≤ E)
    (large : 2*t+c*(B-2) ≤ E)
    (two : 2 ≤ A → 2*t ≤ E)
    (h : 2 ≤ p-4*b) :
    b+2*t+(if 3 ≤ p-4*b then 1+c*(p-4*b-3) else 0) ≤ y+E := by
  have rate (i j : Int) (ord : i ≤ j) : c*i + (j-i) ≤ c*j := by
    have h1 := Int.mul_le_mul_of_nonneg_right slope (show 0 ≤ j-i by omega)
    rw [Int.one_mul, Int.mul_sub] at h1
    omega
  split
  · by_cases cap : p-4*b ≤ B
    · have hz := rate (p-4*b-3) (B-2) (by omega)
      omega
    · have hz := rate (p-4*b-3) (A-3) (by omega)
      omega
  · by_cases cap : B ≤ 2
    · have hz := two (by omega)
      omega
    · have hz := rate 0 (B-2) (by omega)
      rw [Int.mul_zero] at hz
      omega

/-- Linear combinations for the two exceptional numbers of arms. -/
theorem three {d S s e : Int}
    (lo : 0 ≤ s) (bit : e ≤ 1)
    (few : 3*d ≤ S) (many : d ≤ s + 2*e) :
    10*d + 6 ≤ 3*S + 7 + 2*s + e := by omega

theorem six {d S s e : Int}
    (bit : e ≤ 1)
    (few : 3*d ≤ S) (many : 6*d ≤ S + 6*s + 12*e) :
    10*d + 10 ≤ 3*S + 13 + 2*s + e := by omega

/-- For every other number of arms p ≥ 3, the chosen number b
of quadruples or smaller groups is at most 3p/10. -/
theorem counts {p b : Int}
    (size : 3 ≤ p) (ex₁ : p ≠ 3) (ex₂ : p ≠ 6)
    (ceil₁ : p-1 ≤ 4*b) (ceil₂ : 4*b < p+3) :
    10*b ≤ 3*p ∧
    10*(b + max 0 (p-1-3*b)) + 6 ≤ 5*p + 1 := by omega

end EdgeLoss.CombStem
