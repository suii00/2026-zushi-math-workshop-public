import EdgeLoss.CombStars

namespace NoMoveDual29

/-- 櫛の束を葉 x から操作するとき、各枝に対する費用下界と
    中心 q の収支から L 回数と有料手数の下界を得る。
    P が手数、t が被覆数、J が選んだ枝の歯数の和。 -/
theorem quota {N b r y s v w A B K d u l P t J : Nat}
    (arms : N + 1 = b + r + y)
    (degrees : s ≤ 2*b) (refills : s ≤ b + v)
    (centre : A + B + K + u + w ≤ 1 + l + s)
    (starts : r ≤ A + K)
    (ends : y + v ≤ B + K + w)
    (initial : 1 ≤ d + u) (first : 1 ≤ 2*u + A)
    (cost : t + J + y + d + u + l + B ≤ P + 1) :
    N ≤ 4*b + 2*l ∧ t + J + (N - 3*b) ≤ P := by omega

/-- 残り N 本、代表 b 本を選び、N が 4b を超える分を
    一、二本ずつ L で処理して必要回数を達成する。 -/
theorem pack {N b h : Nat}
    (large : 2*b ≤ N) (feasible : N ≤ 4*b + 2*h) :
    ∃ i j k z w : Nat,
      i+j+k = b ∧ 2*i+3*j+4*k+2*z+w = N ∧
      k+2*z+w = N-3*b ∧ z+w = (N-4*b+1)/2 ∧ z+w ≤ h ∧ w ≤ 1 := by
  by_cases h4 : N ≤ 4*b
  · obtain ⟨i, j, k, hi, hj, hk⟩ := EdgeLoss.CombStars.packing large h4
    exact ⟨i, j, k, 0, 0, hi, by omega⟩
  · exact ⟨0, 0, b, (N-4*b)/2, (N-4*b)%2, by omega⟩

/-- 二本の櫛に対する二価格の証明で使う三つの不等式。
    C は根 x の補給、s は正の流出の和、w は負の流出の絶対値の和。 -/
theorem prices {b r y s v w A B K d u l C : Nat}
    (arms : 2 = b + r + y)
    (degrees : s ≤ 2*b) (refills : s ≤ b + v)
    (centre : A + B + K + u + w ≤ 1 + l + s)
    (root : d + u + l + B ≤ 1 + C + A)
    (starts : r ≤ A + K)
    (ends : y + v ≤ B + K + w)
    (initial : 1 ≤ d + u) (first : 1 ≤ 2*u + A) :
    1 + u ≤ 2*b + l + C ∧
    6 ≤ 5*b + 2*y + 2*B + 3*(d + l) + u ∧
    8 ≤ 6*b + 3*y + 3*B + 4*(d + l) + 2*u := by
  have feasible : 1 ≤ 4*b + 2*l := by omega
  have uB : A + u ≤ 1 + l + b := by omega
  by_cases hb : b = 0
  · by_cases hl : l = 1 <;> omega
  · by_cases h1 : b = 1 <;> omega

/-- L 禁止時に η=3/4, θ=1/4 と取る。
    R は枝の超過費用、q' は終点での中心の占有。 -/
theorem noLift {b r y s w A B K d u R q' : Nat}
    (positive : 1 ≤ b)
    (arms : 2 = b + r + y)
    (centre : A + B + K + u + w + q' = 1 + s)
    (initial : 1 ≤ d + u)
    (extra : y = 0 → A + K + w ≤ r + R)
    (zero : s = 0 → 1 ≤ R)
    (terminal : 0 < r → R = 0 → q' = 0) :
    5 ≤ 2*(b + y + B + R) + d + 3*u := by omega

end NoMoveDual29

#print axioms NoMoveDual29.quota
#print axioms NoMoveDual29.pack
#print axioms NoMoveDual29.prices
#print axioms NoMoveDual29.noLift
