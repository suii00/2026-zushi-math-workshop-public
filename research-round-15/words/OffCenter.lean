import Lean

namespace OffCenter

/-- Count of the distinct mixed squares selected from q entire periods. -/
def phases (p q : Nat) := (q-1)/2*p + (if q%2=0 then 1 else 0)

theorem bound (p q m a b s t n : Nat)
    (ha : 0 < a) (hb : 0 < b) (hlen : n+a=m*p+s+t+1)
    (far : if q%2=0 then m+4≤2*q else m+2≤2*q) :
    n/4+1 ≤ phases p q + max a (max s t)/2 + (b+1)/2 := by
  have hq : m ≤ 4*((q-1)/2) := by split at far <;> omega
  have hmul := Nat.mul_le_mul_right p hq
  rw [Nat.mul_assoc] at hmul
  have hs : s ≤ max a (max s t) := Nat.le_trans (Nat.le_max_left s t) (Nat.le_max_right a _)
  have ht : t ≤ max a (max s t) := Nat.le_trans (Nat.le_max_right s t) (Nat.le_max_right a _)
  unfold phases
  split <;> omega

#print axioms bound
end OffCenter
