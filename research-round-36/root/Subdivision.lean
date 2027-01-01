import Mathlib.Tactic.Linarith

namespace Round36.Subdivision

abbrev Jump := ℕ × ℕ × ℕ

-- In the fork the spine is 0,...,10 and the side path is 4,11,12,13,14.
def adj (i j : ℕ) : Bool :=
  let a := min i j
  let b := max i j
  (a + 1 == b && b ≤ 10) || (a == 4 && b == 11) ||
    (11 ≤ a && a + 1 == b && b ≤ 14)

def replay (p : List ℕ) : List Jump → Option (List ℕ)
  | [] => some p
  | (a,b,c) :: xs =>
    if adj a b && adj b c && p.contains a && p.contains b && !p.contains c
    then replay (c :: ((p.erase a).erase b)) xs
    else none

-- The argument is the occupancy after the initial D at vertex zero.
theorem line :
    replay [1,2,3,4,5,6]
      [(2,1,0), (4,3,2), (6,5,4)] = some [4,2,0] := by
  decide

theorem fork :
    replay [1,2,3,4,5,6,7,8,9,10,11,12,13,14]
      [(2,1,0), (4,3,2), (6,5,4), (11,4,3), (2,3,4),
       (8,7,6), (10,9,8), (13,12,11), (4,11,12)] =
       some [12,8,6,0,14] := by
  decide

theorem suffix {d j f : ℤ} (length : j = 3 ∨ j = 7)
    (mandatory : 2*f ≥ 2*d+2-j) :
    (j+3)/2 + f ≥ d+3 := by
  omega

theorem gap {n d k a : ℤ}
    (order : n = k + a) (excess : n = 4*d+3)
    (white : a = 2*d+2)
    (normal : n ≥ 31)
    (strict : k ≥ 15 → k%2 = 1 → k+1 = a → 2*d+3 ≤ k) : False := by
  have h := strict (by omega) (by omega) (by omega)
  omega

#print axioms line
#print axioms fork
#print axioms suffix
#print axioms gap

end Round36.Subdivision
