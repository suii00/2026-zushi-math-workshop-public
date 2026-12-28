module

public import Init

@[expose] public section

namespace EdgeLoss.TwoStars

/-- h is the net supply including the correction for the first vacancy.
    Each hub with a full star needs an outgoing move. At the side of
    the initial hole the first change at the junction is incoming. -/
theorem account {δ w u b c d h D : Int}
    (base : δ + 2*u - 1 + w + 2*d - c + b ≤ D)
    (outgoing : 1-δ ≤ d+b)
    (incoming : δ ≤ c+b)
    (flow : h = d-c+2*δ) :
    h + w ≤ D + 2*(δ-u) ∧ 2*h - 1 + w ≤ D + 2*(δ-u) := by
  omega

/-- The two inequalities obtained from the maximum of t and 2t−1. -/
theorem combine {A B h k : Int}
    (hx : h ≤ A ∧ 2*h-1 ≤ A)
    (hy : k ≤ B ∧ 2*k-1 ≤ B) (tot : h+k = 2) :
    2*A+B ≥ 3 ∧ A+2*B ≥ 3 := by omega

/-- Version with both hubs empty. v is final occupation of the junction,
    z indicates that the first hole was at the junction.
    i and j are the corrections to the numbers of full-arm gains. -/
theorem empty {A B h k x y u t v z q : Int}
    (hx : h ≤ A + 2*(x-u) ∧ 2*h-1 ≤ A + 2*(x-u))
    (hy : k ≤ B + 2*(y-t) ∧ 2*k-1 ≤ B + 2*(y-t))
    (sum : h+k = 1+v-z) (ini : x+y+z = 1)
    (ex : x ≥ u) (ey : y ≥ t) (ev : v ≤ 1) (ez : z ≥ 0)
    (hq : q ≥ 2) :
    ∃ i j : Int, i+j = 2-u-t-v ∧
      2*(A+q*i)+(B+q*j) ≥ 3 ∧ A+q*i+2*(B+q*j) ≥ 3 := by
  let i := x-u+1+z-v
  let j := y-t
  have hi : 2*i ≤ q*i := Int.mul_le_mul_of_nonneg_right hq (by unfold i; omega)
  have hj : 2*j ≤ q*j := Int.mul_le_mul_of_nonneg_right hq (by unfold j; omega)
  refine ⟨i,j,?_,combine (h := h+1+z-v) (k := k) ?_ ?_ ?_⟩
  all_goals unfold i j at * <;> omega

/-- The first hub is occupied at the end. An initially full star
    with an occupied hub either has no net export or has strict slack. -/
theorem occupied {A B h k x y t z q : Int}
    (size : A ≥ 3) (hx : 2*h ≤ A+2*x)
    (strict : x = 0 → h ≤ 0 ∨ 2*h+1 ≤ A)
    (hy : k ≤ B+2*(y-t))
    (sum : h+k = 1-z) (ini : x+y+z = 1)
    (ex : x ≥ 0) (ey : y ≥ t) (ez : z ≥ 0)
    (hq : q ≥ 2) :
    2*A+(B+q*(1-t)) ≥ 3 ∧ A+2*(B+q*(1-t)) ≥ 3 := by
  have ht : 2*(1-t) ≤ q*(1-t) := Int.mul_le_mul_of_nonneg_right hq (by omega)
  omega

/-- After subtracting each quotient, at most one more gain remains.
    Even that gain needs enough remainders on the two sides. -/
theorem residues {a b q r s : Int}
    (h : q ≥ 2) (hr : r < q) (hs : s < q)
    (left : 2*(1+r-q*a)+(1+s-q*b) ≥ 3)
    (right : (1+r-q*a)+2*(1+s-q*b) ≥ 3) :
    a+b ≤ 1 ∧ (1 ≤ a+b → 2*r+s ≥ 2*q ∨ r+2*s ≥ 2*q) := by
  have hq : 0 ≤ q := by omega
  have bound : 2 ≤ a+b → 2*q ≤ q*a+q*b := by
    intro big
    have hle := Int.mul_le_mul_of_nonneg_left big hq
    rw [Int.mul_add, Int.mul_comm q 2] at hle
    exact hle
  have strong : 1 ≤ a+b → q ≤ q*a+q*b := by
    intro big
    have hle := Int.mul_le_mul_of_nonneg_left big hq
    rw [Int.mul_add, Int.mul_one] at hle
    exact hle
  have ha : 1 ≤ a → q ≤ q*a := by
    intro big
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left big hq
  have hb : 1 ≤ b → q ≤ q*b := by
    intro big
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left big hq
  omega

theorem slots {q r s y : Int}
    (hs : s ≤ r) (hr : r < q) (h : 2*q ≤ 2*r+s) (hy : q ≤ 3*y) :
    1 ≤ q-r ∧ 2*(q-r) ≤ s ∧ q-r ≤ y := by omega

end EdgeLoss.TwoStars
