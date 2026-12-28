module

public import Init

@[expose] public section

namespace EdgeLoss.CombStars

/-- Counts read from the centre towards the tip of one comb.
    a and b count the outward and inward jumps over the first gap;
    c counts refills of that gap from the centre side.
    j is the number of teeth; w is the total number of jumps centred
    on the arm. This is a relaxation, not a definition of a legal play. -/
inductive Counts : Nat → Nat → Nat → Nat → Nat → Prop
  | tip {a b c : Nat}
      (supply : a + b ≤ 1 + c)
      (endBit : a ≤ b + 1) :
      Counts a b c 0 (a + b)
  | tooth {a b c j w k r δ x y : Nat}
      (right : r ≤ k)
      (supply : a + b + r ≤ 1 + c + k)
      (flow : x + b + 1 = y + a + k + δ)
      (single : b < a → b = 0 → k = 0 → δ = 0)
      (cross : (b < a ∨ (a = b ∧ 0 < a ∧ c = 0)) → x = y → 0 < x)
      (tail : Counts x y r j w) :
      Counts a b c (j + 1) (a + b + k + w)

/-- Net export is at most two. A second unit needs a refill.
    The proof does not require the hypotheses single or cross. -/
theorem capacity {a b c j w : Nat} (h : Counts a b c j w) :
    a ≤ b + 2 ∧ a ≤ b + c + 1 := by
  induction h with
  | tip => omega
  | tooth => omega

/-- A positive net export, or a balanced crossing without a refill,
    propagates a lower bound all the way down the arm. -/
theorem cost {a b c j w : Nat} (h : Counts a b c j w) :
    (b < a → 2*j+1 ≤ w) ∧
    (a = b → 0 < a → c = 0 → 2*j+2 ≤ w) := by
  induction h with
  | tip => omega
  | @tooth a b c j w k r δ x y right supply flow single cross tail ih =>
    have step (p : b < a ∨ (a = b ∧ 0 < a ∧ c = 0)) :
        2*j+1 ≤ w ∧ (x = y → 2*j+2 ≤ w) := by
      rcases Nat.lt_or_ge y x with g | g
      · exact ⟨ih.1 g, by omega⟩
      have eq : x = y := by omega
      have er : r = 0 := by omega
      have z := ih.2 eq (cross p eq) er
      omega
    constructor
    · intro ha
      have z := step (.inl ha)
      have d := single ha
      omega
    · intro eq pos none
      have z := step (.inr ⟨eq, pos, none⟩)
      omega

/-- From a count of expensive arms, their net exports,
    and the numbers of other arms, recover the group-size and cost bounds.
    z = 0 for a central hole and 1 for an initial hole inside an arm.
    If the arm of the hole is not expensive, it absorbs one input
    or has strictly negative net export. This is charged in 'used'. -/
theorem groups {p e z s d m u v t y f g : Nat}
    (arms : p = e + s + m + y)
    (special : s ≤ z)
    (out : u ≤ 2*e)
    (second : u ≤ e + v)
    (centre : d + t ≤ z + u)
    (starts : m ≤ d)
    (used : y + v + s ≤ d + t)
    (price : g + y ≤ f) :
    p ≤ 4*e + 2*z ∧ g + (p - 2*z - 3*e) ≤ f := by omega

/-- The minimum over the number e of expensive arms only needs
    group sizes 2, 3 and 4 for n ≥ 2. If n > 3e take triples and
    quadruples, otherwise doubles and triples. -/
theorem packing {n e : Nat} (size : 2*e ≤ n) (bound : n ≤ 4*e) :
    ∃ i j k : Nat, i+j+k = e ∧ 2*i+3*j+4*k = n ∧ k = n - 3*e := by
  by_cases z : n ≤ 3*e
  · exact ⟨3*e-n, n-2*e, 0, by omega⟩
  · exact ⟨0, 4*e-n, n-3*e, by omega⟩

end EdgeLoss.CombStars
