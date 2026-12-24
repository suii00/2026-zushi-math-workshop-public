module

public import EdgeLoss.Game

@[expose] public section

/-! Pagoda functions for jumps in either direction on a graph. -/

namespace EdgeLoss.Delivery

/-- A nonnegative vertex weight whose total cannot increase in a jump. -/
def Pagoda {V : Type} (H : SimpleGraph V) (w : V → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧
    ∀ x y z, H.Adj x y → H.Adj y z → x ≠ z → w z ≤ w x + w y

end EdgeLoss.Delivery
