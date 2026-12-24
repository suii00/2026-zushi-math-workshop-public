import Mathlib

/-!
# Local peg-solitaire moves on a generalized banana tree

An arm has `k` leaves.  Its leaf configuration is compressed to the number `s`
of occupied leaves, with `s ≤ k`.  trunk `a`, midpoint `b`, and the root `r`
are Boolean occupancies.  All arithmetic weights use `bit : Bool → ℕ`.
-/

namespace BananaLocal

/-- Boolean occupancy as a natural number. -/
def bit : Bool → ℕ
  | false => 0
  | true => 1

@[simp] theorem bit_false : bit false = 0 := rfl
@[simp] theorem bit_true : bit true = 1 := rfl

/-- `f` from the statement, with `(a,b)` ordered `00,10,01,11`. -/
def f (k s : ℕ) (a b : Bool) : ℕ :=
  match a, b with
  | false, false => 0
  | true, false => 2
  | false, true => if 0 < k ∧ s = k then 0 else 2
  | true, true => if 0 < k ∧ s = k then 1 else 3

/-- A compressed arm, including its validity invariant. -/
structure Arm (k : ℕ) where
  s : ℕ
  a : Bool
  b : Bool
  s_le : s ≤ k

/-- One arm together with the root. -/
structure Local (k : ℕ) where
  r : Bool
  arm : Arm k

namespace Local

variable {k : ℕ}

/-- The contribution of one arm to `S`. -/
def armS (x : Arm k) : ℕ := 2 * x.s + f k x.s x.a x.b

/-- The contribution of one arm to `H`. -/
def armH (x : Arm k) : ℕ := max (bit x.a + x.s) (bit x.b)

/-- The root-plus-one-arm version of `S`. -/
def S (x : Local k) : ℕ := bit x.r + armS x.arm

/-- The root-plus-one-arm version of `H`. -/
def H (x : Local k) : ℕ := bit x.r + armH x.arm

/-- Number of pegs on the trunk and midpoint (the root is excluded). -/
def interior (x : Local k) : ℕ := bit x.arm.a + bit x.arm.b

/-- `b-a-r`: pegged midpoint and trunk, empty root. -/
def jumpBAR (x : Local k) : Local k where
  r := true
  arm := { x.arm with a := false, b := false }

/-- `r-a-b`: pegged root and trunk, empty midpoint. -/
def jumpRAB (x : Local k) : Local k where
  r := false
  arm := { x.arm with a := false, b := true }

/-- `a-b-leaf`: jump into one empty leaf. -/
def jumpABLeaf (x : Local k) (hs : x.arm.s < k) : Local k where
  r := x.r
  arm := { s := x.arm.s + 1, a := false, b := false, s_le := by omega }

/-- `leaf-b-a`: remove one pegged leaf and fill the trunk. -/
def jumpLeafBA (x : Local k) : Local k where
  r := x.r
  arm := Arm.mk (x.arm.s - 1) true false
    (Nat.le_trans (Nat.sub_le _ _) x.arm.s_le)

/-- `(leaf)-b-(leaf)`: jump between distinct leaves of the same midpoint. -/
def jumpLeafLeaf (x : Local k) : Local k where
  r := x.r
  arm := { x.arm with b := false }

/-- All five legal one-arm jumps. -/
inductive Step : Local k → Local k → Type where
  | bar (x : Local k) (hr : x.r = false) (ha : x.arm.a = true)
      (hb : x.arm.b = true) : Step x (jumpBAR x)
  | rab (x : Local k) (hr : x.r = true) (ha : x.arm.a = true)
      (hb : x.arm.b = false) : Step x (jumpRAB x)
  | abLeaf (x : Local k) (ha : x.arm.a = true) (hb : x.arm.b = true)
      (hs : x.arm.s < k) : Step x (jumpABLeaf x hs)
  | leafBA (x : Local k) (ha : x.arm.a = false) (hb : x.arm.b = true)
      (hs : 0 < x.arm.s) : Step x (jumpLeafBA x)
  | leafLeaf (x : Local k) (hb : x.arm.b = true)
      (hs0 : 0 < x.arm.s) (hsk : x.arm.s < k) : Step x (jumpLeafLeaf x)

lemma jumpBAR_S (x : Local k) (hr : x.r = false)
    (ha : x.arm.a = true) (hb : x.arm.b = true) :
    S (jumpBAR x) ≤ S x := by
  by_cases hf : 0 < k ∧ x.arm.s = k <;>
    simp [jumpBAR, S, armS, f, hr, ha, hb, hf] <;> omega

lemma jumpBAR_H (x : Local k) (hr : x.r = false)
    (ha : x.arm.a = true) (hb : x.arm.b = true) :
    H (jumpBAR x) ≤ H x := by
  simp [jumpBAR, H, armH, hr, ha, hb]

lemma jumpBAR_parity (x : Local k) (_hr : x.r = false)
    (ha : x.arm.a = true) (hb : x.arm.b = true) :
    interior (jumpBAR x) % 2 = interior x % 2 := by
  simp [jumpBAR, interior, ha, hb]

lemma jumpRAB_S (x : Local k) (hr : x.r = true)
    (ha : x.arm.a = true) (hb : x.arm.b = false) :
    S (jumpRAB x) < S x := by
  by_cases hf : 0 < k ∧ x.arm.s = k <;>
    simp [jumpRAB, S, armS, f, hr, ha, hb, hf]
  all_goals omega

lemma jumpRAB_H (x : Local k) (hr : x.r = true)
    (ha : x.arm.a = true) (hb : x.arm.b = false) :
    H (jumpRAB x) ≤ H x := by
  simp [jumpRAB, H, armH, hr, ha, hb]
  omega

lemma jumpRAB_parity (x : Local k) (_hr : x.r = true)
    (ha : x.arm.a = true) (hb : x.arm.b = false) :
    interior (jumpRAB x) % 2 = interior x % 2 := by
  simp [jumpRAB, interior, ha, hb]


lemma jumpABLeaf_S (x : Local k) (ha : x.arm.a = true)
    (hb : x.arm.b = true) (hs : x.arm.s < k) :
    S (jumpABLeaf x hs) ≤ S x := by
  have hnot : ¬ (0 < k ∧ x.arm.s = k) := by omega
  simp [jumpABLeaf, S, armS, f, ha, hb, hnot]
  omega

lemma jumpABLeaf_H (x : Local k) (ha : x.arm.a = true)
    (hb : x.arm.b = true) (hs : x.arm.s < k) :
    H (jumpABLeaf x hs) ≤ H x := by
  simp [jumpABLeaf, H, armH, ha, hb]

lemma jumpABLeaf_parity (x : Local k) (ha : x.arm.a = true)
    (hb : x.arm.b = true) (hs : x.arm.s < k) :
    interior (jumpABLeaf x hs) % 2 = interior x % 2 := by
  simp [jumpABLeaf, interior, ha, hb]

lemma jumpLeafBA_S (x : Local k) (ha : x.arm.a = false)
    (hb : x.arm.b = true) (hs : 0 < x.arm.s) :
    S (jumpLeafBA x) ≤ S x := by
  by_cases hf : 0 < k ∧ x.arm.s = k <;>
    simp [jumpLeafBA, S, armS, f, ha, hb, hf]
  all_goals omega

lemma jumpLeafBA_H (x : Local k) (ha : x.arm.a = false)
    (hb : x.arm.b = true) (hs : 0 < x.arm.s) :
    H (jumpLeafBA x) ≤ H x := by
  have hmax : max x.arm.s 1 = x.arm.s := max_eq_left (by omega)
  have hsub : 1 + (x.arm.s - 1) = x.arm.s := by omega
  simp [jumpLeafBA, H, armH, ha, hb, hmax, hsub]

lemma jumpLeafBA_parity (x : Local k) (ha : x.arm.a = false)
    (hb : x.arm.b = true) (_hs : 0 < x.arm.s) :
    interior (jumpLeafBA x) % 2 = interior x % 2 := by
  simp [jumpLeafBA, interior, ha, hb]

lemma jumpLeafLeaf_S (x : Local k) (hb : x.arm.b = true)
    (_hs0 : 0 < x.arm.s) (hsk : x.arm.s < k) :
    S (jumpLeafLeaf x) ≤ S x := by
  have hnot : ¬ (0 < k ∧ x.arm.s = k) := by omega
  cases ha : x.arm.a <;>
    simp [jumpLeafLeaf, S, armS, f, ha, hb, hnot]

lemma jumpLeafLeaf_H (x : Local k) (hb : x.arm.b = true)
    (_hs0 : 0 < x.arm.s) (_hsk : x.arm.s < k) :
    H (jumpLeafLeaf x) ≤ H x := by
  simp [jumpLeafLeaf, H, armH, hb]

/-- The exceptional jump flips, rather than preserves, interior parity. -/
lemma jumpLeafLeaf_parity_flip (x : Local k) (hb : x.arm.b = true)
    (_hs0 : 0 < x.arm.s) (_hsk : x.arm.s < k) :
    interior (jumpLeafLeaf x) % 2 = (interior x + 1) % 2 := by
  cases ha : x.arm.a <;> simp [jumpLeafLeaf, interior, ha, hb]

/-- `S` is nonincreasing for every legal one-arm move. -/
theorem Step_S {x y : Local k} (h : Step x y) : S y ≤ S x := by
  cases h with
  | bar hr ha hb => exact jumpBAR_S _ hr ha hb
  | rab hr ha hb => exact (jumpRAB_S _ hr ha hb).le
  | abLeaf ha hb hs => exact jumpABLeaf_S _ ha hb hs
  | leafBA ha hb hs => exact jumpLeafBA_S _ ha hb hs
  | leafLeaf hb hs0 hsk => exact jumpLeafLeaf_S _ hb hs0 hsk

/-- `H` is nonincreasing for every legal one-arm move. -/
theorem Step_H {x y : Local k} (h : Step x y) : H y ≤ H x := by
  cases h with
  | bar hr ha hb => exact jumpBAR_H _ hr ha hb
  | rab hr ha hb => exact jumpRAB_H _ hr ha hb
  | abLeaf ha hb hs => exact jumpABLeaf_H _ ha hb hs
  | leafBA ha hb hs => exact jumpLeafBA_H _ ha hb hs
  | leafLeaf hb hs0 hsk => exact jumpLeafLeaf_H _ hb hs0 hsk

/-- One for a leaf-to-leaf jump, and zero for every other constructor. -/
def Step.flip {x y : Local k} : Step x y → ℕ
  | .bar .. => 0
  | .rab .. => 0
  | .abLeaf .. => 0
  | .leafBA .. => 0
  | .leafLeaf .. => 1

/-- One-step invariance after charging the leaf-to-leaf jump to the counter. -/
theorem Step_augmented_parity {x y : Local k} (h : Step x y) (c : ℕ) :
    (interior y + (c + h.flip)) % 2 = (interior x + c) % 2 := by
  cases h with
  | bar hr ha hb =>
      have hp := jumpBAR_parity _ hr ha hb
      dsimp [Step.flip]
      omega
  | rab hr ha hb =>
      have hp := jumpRAB_parity _ hr ha hb
      dsimp [Step.flip]
      omega
  | abLeaf ha hb hs =>
      have hp := jumpABLeaf_parity _ ha hb hs
      dsimp [Step.flip]
      omega
  | leafBA ha hb hs =>
      have hp := jumpLeafBA_parity _ ha hb hs
      dsimp [Step.flip]
      omega
  | leafLeaf hb hs0 hsk =>
      have hp := jumpLeafLeaf_parity_flip _ hb hs0 hsk
      dsimp [Step.flip]
      omega

/-- A run, augmented by its total number of leaf-to-leaf jumps. -/
inductive Run : Local k → Local k → ℕ → Prop where
  | nil (x : Local k) : Run x x 0
  | cons {x y z : Local k} {c : ℕ} (h : Step x y) (t : Run y z c) :
      Run x z (h.flip + c)

theorem Run_S {x y : Local k} {c : ℕ} (h : Run x y c) : S y ≤ S x := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hstep _ ih => exact Nat.le_trans ih (Step_S hstep)

theorem Run_H {x y : Local k} {c : ℕ} (h : Run x y c) : H y ≤ H x := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hstep _ ih => exact Nat.le_trans ih (Step_H hstep)

/-- `F = trunk/midpoint count + accumulated leaf-to-leaf jumps` is invariant mod 2. -/
theorem Run_augmented_parity {x y : Local k} {c : ℕ} (h : Run x y c) :
    (interior y + c) % 2 = interior x % 2 := by
  induction h with
  | nil => rfl
  | cons hstep t ih =>
      have hs := Step_augmented_parity hstep 0
      -- The induction conclusion is exactly the two one-step equations composed.
      omega

/-- A run syntactically containing no leaf-to-leaf jump. -/
inductive SafeRun : Local k → Local k → Prop where
  | nil (x : Local k) : SafeRun x x
  | cons {x y z : Local k} (h : Step x y) (hn : h.flip = 0)
      (t : SafeRun y z) : SafeRun x z

/-- Embed a leaf-to-leaf-free run as a run with counter zero. -/
theorem SafeRun.toRun {x y : Local k} : SafeRun x y → Run x y 0
  | .nil x => .nil x
  | .cons h hn t => hn ▸ Run.cons h (SafeRun.toRun t)

/-- In particular, a run without leaf-to-leaf jumps preserves interior parity. -/
theorem SafeRun_parity {x y : Local k} (h : SafeRun x y) :
    interior y % 2 = interior x % 2 := by
  simpa using Run_augmented_parity (SafeRun.toRun h)

/-- Full except for one midpoint hole: all leaves, root, and trunk are occupied. -/
def FullExceptMid (x : Local k) : Prop :=
  x.r = true ∧ x.arm.a = true ∧ x.arm.b = false ∧ x.arm.s = k

/-- In this local state, every legal one-arm move is the forced `r-a-b`. -/
theorem FullExceptMid.forced {x y : Local k} (hx : FullExceptMid x)
    (h : Step x y) : y = jumpRAB x := by
  rcases hx with ⟨hr, ha, hb, hs⟩
  cases h <;> simp_all

/-- Reusable forced-move lemma, including strict decrease of `S`. -/
theorem FullExceptMid.forced_S_decrease {x y : Local k} (hx : FullExceptMid x)
    (h : Step x y) : y = jumpRAB x ∧ S y < S x := by
  rcases hx with ⟨hr, ha, hb, hs⟩
  have heq : y = jumpRAB x := FullExceptMid.forced ⟨hr, ha, hb, hs⟩ h
  refine ⟨heq, ?_⟩
  rw [heq]
  exact jumpRAB_S x hr ha hb

/-- More precisely, the full-state `r-a-b` decreases `S` by one (`k=0`) or three. -/
theorem FullExceptMid.rab_S_drop {x : Local k} (hx : FullExceptMid x) :
    S (jumpRAB x) + 1 = S x ∨ S (jumpRAB x) + 3 = S x := by
  rcases hx with ⟨hr, ha, hb, hs⟩
  by_cases hk : k = 0
  · left
    simp [jumpRAB, S, armS, f, hr, ha, hb, hs, hk]
  · right
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    simp [jumpRAB, S, armS, f, hr, ha, hb, hs, hkpos]
    omega

/-- A concrete `k=2, s=1, a=0, b=1` leaf-jump parity witness. -/
def parityCounterexample : Local 2 where
  r := false
  arm := { s := 1, a := false, b := true, s_le := by decide }

theorem leafLeaf_parity_is_not_invariant :
    ∃ x y : Local 2, Nonempty (Step x y) ∧ interior y % 2 ≠ interior x % 2 := by
  refine ⟨parityCounterexample, jumpLeafLeaf parityCounterexample, ⟨?_⟩, ?_⟩
  · exact Step.leafLeaf _ rfl (by decide) (by decide)
  · decide

end Local

/- Two distinct arms, represented by separate left and right fields. -/
namespace Pair

variable {k₁ k₂ : ℕ}

structure State (k₁ k₂ : ℕ) where
  r : Bool
  left : Arm k₁
  right : Arm k₂

/-- The root plus the two affected arms' contribution to `S`. -/
def S (x : State k₁ k₂) : ℕ :=
  bit x.r + Local.armS x.left + Local.armS x.right

/-- The root plus the two affected arms' contribution to `H`. -/
def H (x : State k₁ k₂) : ℕ :=
  bit x.r + Local.armH x.left + Local.armH x.right

/-- Combined trunk/midpoint occupancy of both arms. -/
def interior (x : State k₁ k₂) : ℕ :=
  bit x.left.a + bit x.left.b + (bit x.right.a + bit x.right.b)

/-- `a₁-r-a₂`: the root and left trunk are occupied and the right trunk is empty. -/
def jumpTrunks (x : State k₁ k₂) : State k₁ k₂ where
  r := false
  left := { x.left with a := false }
  right := { x.right with a := true }

lemma jumpTrunks_S (x : State k₁ k₂) (hr : x.r = true)
    (ha₁ : x.left.a = true) (ha₂ : x.right.a = false) :
    S (jumpTrunks x) ≤ S x := by
  by_cases hf₁ : 0 < k₁ ∧ x.left.s = k₁ <;>
  by_cases hf₂ : 0 < k₂ ∧ x.right.s = k₂ <;>
  cases hb₁ : x.left.b <;> cases hb₂ : x.right.b <;>
    simp [jumpTrunks, S, Local.armS, f, hr, ha₁, ha₂, hb₁, hb₂, hf₁, hf₂] <;>
    omega

lemma bit_le_one (b : Bool) : bit b ≤ 1 := by
  cases b <;> simp

lemma jumpTrunks_H (x : State k₁ k₂) (hr : x.r = true)
    (ha₁ : x.left.a = true) (ha₂ : x.right.a = false) :
    H (jumpTrunks x) ≤ H x := by
  have hleft : max (1 + x.left.s) (bit x.left.b) = 1 + x.left.s := by
    apply max_eq_left
    have := bit_le_one x.left.b
    omega
  have hright : max (1 + x.right.s) (bit x.right.b) = 1 + x.right.s := by
    apply max_eq_left
    have := bit_le_one x.right.b
    omega
  have hsource : max x.left.s (bit x.left.b) ≤ 1 + x.left.s := by
    apply Nat.max_le.mpr
    constructor <;> omega
  have hdest : x.right.s ≤ max x.right.s (bit x.right.b) := Nat.le_max_left _ _
  simp only [jumpTrunks, H, Local.armH, hr, ha₁, ha₂, bit_false, bit_true]
  rw [hleft, hright]
  omega

lemma jumpTrunks_parity (x : State k₁ k₂)
    (ha₁ : x.left.a = true) (ha₂ : x.right.a = false) :
    interior (jumpTrunks x) % 2 = interior x % 2 := by
  simp [jumpTrunks, interior, ha₁, ha₂]
  omega

end Pair
end BananaLocal

namespace BananaLocal

/- Finite-arm configurations and the global forced-move consequence. -/
namespace Global

open scoped BigOperators

variable {n : ℕ} {k : Fin n → ℕ}

/-- A finite family of valid compressed arms with possibly different capacities. -/
structure State (k : Fin n → ℕ) where
  r : Bool
  arms : (i : Fin n) → Arm (k i)

/-- Replace the root and one arm according to a local target state. -/
def setLocal (x : State k) (i : Fin n) (y : Local (k i)) : State k where
  r := y.r
  arms := Function.update x.arms i y.arm

/-- Replace the root and two arms according to a pair target state. -/
def setPair (x : State k) (i j : Fin n) (y : Pair.State (k i) (k j)) : State k where
  r := y.r
  arms := Function.update (Function.update x.arms i y.left) j y.right

/-- All legal finite-arm moves, grouped as one-arm or cross-arm transitions. -/
inductive Step : State k → State k → Type where
  | one (x : State k) (i : Fin n) (y : Local (k i))
      (h : Local.Step ⟨x.r, x.arms i⟩ y) : Step x (setLocal x i y)
  | two (x : State k) (i j : Fin n) (hij : i ≠ j)
      (hr : x.r = true) (hai : (x.arms i).a = true) (haj : (x.arms j).a = false) :
      Step x (setPair x i j (Pair.jumpTrunks ⟨x.r, x.arms i, x.arms j⟩))

/-- The target of `r-a-b` at the distinguished arm. -/
def rabTarget (x : State k) (hole : Fin n) : State k :=
  setLocal x hole (Local.jumpRAB ⟨x.r, x.arms hole⟩)

/-- Global `S`: the root plus all per-arm weights. -/
def S (x : State k) : ℕ := bit x.r + ∑ i, Local.armS (x.arms i)

/-- Every arm is full, except that precisely `hole` has an empty midpoint. -/
def FullExceptOneMid (x : State k) (hole : Fin n) : Prop :=
  x.r = true ∧ (x.arms hole).a = true ∧ (x.arms hole).b = false ∧
    (x.arms hole).s = k hole ∧
    ∀ j, j ≠ hole → (x.arms j).a = true ∧ (x.arms j).b = true ∧
      (x.arms j).s = k j

lemma noStep_of_fullArm {capacity : ℕ} (x : Local capacity)
    (hr : x.r = true) (ha : x.arm.a = true) (hb : x.arm.b = true)
    (hs : x.arm.s = capacity) {y : Local capacity} (h : Local.Step x y) : False := by
  cases h <;> simp_all

/-- From a full configuration with only one midpoint hole, every legal global
move is the forced `r-a-b` at that midpoint. -/
theorem FullExceptOneMid.forced {x y : State k} {hole : Fin n}
    (hx : FullExceptOneMid x hole) (h : Step x y) : y = rabTarget x hole := by
  rcases hx with ⟨hr, hha, hhb, hhs, hother⟩
  cases h with
  | one i z hstep =>
      by_cases hi : i = hole
      · subst i
        have hy := Local.FullExceptMid.forced ⟨hr, hha, hhb, hhs⟩ hstep
        dsimp [rabTarget]
        rw [hy]
      · exfalso
        rcases hother i hi with ⟨hai, hbi, hsi⟩
        exact noStep_of_fullArm ⟨x.r, x.arms i⟩ hr hai hbi hsi hstep
  | two i j hij hr1 hai haj =>
      have ht : (x.arms j).a = true := by
        by_cases hj : j = hole
        · subst j
          exact hha
        · exact (hother j hj).1
      simp [ht] at haj

/-- Global strict `S` decrease of that forced move. -/
theorem FullExceptOneMid.rabTarget_S_decrease {x : State k} {hole : Fin n}
    (hx : FullExceptOneMid x hole) : S (rabTarget x hole) < S x := by
  rcases hx with ⟨hr, hha, hhb, hhs, hother⟩
  have hlt := Local.jumpRAB_S ⟨x.r, x.arms hole⟩ hr hha hhb
  have hlocal : Local.armS ((rabTarget x hole).arms hole) ≤
      Local.armS (x.arms hole) := by
    simp only [rabTarget, setLocal, Function.update_self, hr]
    simp [Local.S, hr] at hlt
    omega
  have hsum : (∑ j, Local.armS ((rabTarget x hole).arms j)) ≤
      ∑ j, Local.armS (x.arms j) := by
    apply Finset.sum_le_sum
    intro j hj
    by_cases hjh : j = hole
    · subst j
      exact hlocal
    · simp [rabTarget, setLocal, Function.update_of_ne hjh]
  have hrab : (rabTarget x hole).r = false := rfl
  simp only [S, hr, hrab, bit_false, bit_true]
  omega

/-- Any legal move out of this full state is that forced, strictly decreasing move. -/
theorem FullExceptOneMid.forced_S_decrease {x y : State k} {hole : Fin n}
    (hx : FullExceptOneMid x hole) (h : Step x y) :
    y = rabTarget x hole ∧ S y < S x := by
  have heq := FullExceptOneMid.forced hx h
  exact ⟨heq, heq ▸ FullExceptOneMid.rabTarget_S_decrease hx⟩

end Global
end BananaLocal

#print axioms BananaLocal.Local.Step_S
#print axioms BananaLocal.Local.Step_H
#print axioms BananaLocal.Local.Step_augmented_parity
#print axioms BananaLocal.Local.Run_augmented_parity
#print axioms BananaLocal.Local.SafeRun_parity
#print axioms BananaLocal.Local.FullExceptMid.forced
#print axioms BananaLocal.Local.FullExceptMid.forced_S_decrease
#print axioms BananaLocal.Local.FullExceptMid.rab_S_drop
#print axioms BananaLocal.Local.leafLeaf_parity_is_not_invariant
#print axioms BananaLocal.Pair.jumpTrunks_S
#print axioms BananaLocal.Pair.jumpTrunks_H
#print axioms BananaLocal.Pair.jumpTrunks_parity
#print axioms BananaLocal.Global.FullExceptOneMid.forced
#print axioms BananaLocal.Global.FullExceptOneMid.rabTarget_S_decrease
#print axioms BananaLocal.Global.FullExceptOneMid.forced_S_decrease
