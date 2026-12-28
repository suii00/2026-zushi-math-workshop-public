import Init

namespace DiameterDual29

/-- Z を除いた一成分の点数、独立数、P との共通点数、
    奇数点かどうか、P に会うかどうかを足す。 -/
inductive Forest : Nat → Nat → Nat → Nat → Nat → Prop
  | empty : Forest 0 0 0 0 0
  | add {n a h o r m u t k w l : Nat}
      (rest : Forest n a h o r)
      (active : 1 ≤ u)
      (size : t ≤ m)
      (stable : t ≤ 2*u)
      (parity : m = 2*k+w)
      (bit : w ≤ 1)
      (contact : l = 0 → t = 0) :
      Forest (n+m) (a+u) (h+t) (o+w) (r+l)

/-- 同一の記録から三種類の不等式を得る。 -/
theorem sumBound {n a h o r : Nat} (f : Forest n a h o r) :
    o ≤ a ∧ h + 3*o ≤ 3*a + 2*r ∧ 2*h + 3*o ≤ 2*a + n + 2*r := by
  induction f with
  | empty => omega
  | @add _ _ _ _ _ m u t k w l rest active size stable parity bit contact ih =>
    have step : w ≤ u ∧ t + 3*w ≤ 3*u + 2*l ∧ 2*t + 3*w ≤ 2*u + m + 2*l := by
      by_cases hl : l = 0
      · have := contact hl
        omega
      · omega
    omega

/-- P は d 辺の誘導道。z は Z の点数、b はそのうち P 上にある点数。 -/
theorem induced {d n a h o r z b α x y e : Nat}
    (f : Forest n a h o r) (path : d+1 = h+b) (cut : b ≤ z)
    (meet : r ≤ b+1) (stable : a ≤ α)
    (eqX : o = x+z) (eqA : α = x+e) (order : n+z = x+2*y+2*e)
    (twice : d+1 ≤ 2*α) :
    z ≤ e ∧ d ≤ 3*e+1 ∧ d ≤ 2*e+y ∧ d+1 ≤ 2*e+2*x := by
  have := sumBound f
  omega

/-- 最短路では二色から一部の Z 点を捨て、
    P と交わらない奇成分を加えられる。 -/
theorem shortest {d b m removed outside o z α x e : Nat}
    (runs : removed+m ≤ b) (cut : b ≤ z) (parts : o ≤ outside+m+1)
    (two : d+1+outside ≤ 2*α+removed)
    (eqX : o = x+z) (eqA : α = x+e) : d ≤ 2*e+x := by omega

/-- 誘導道に必要な葉の共有は、後ろの区切り点だけで足りる。 -/
theorem shared {b x : Nat} (pos : 1 ≤ b) (count : b+1 ≤ 2*x) :
    2*(b-x) ≤ b-1 ∧ b+(x-b) = x+(b-x) := by omega

end DiameterDual29

#print axioms DiameterDual29.sumBound
#print axioms DiameterDual29.induced
#print axioms DiameterDual29.shortest
#print axioms DiameterDual29.shared
