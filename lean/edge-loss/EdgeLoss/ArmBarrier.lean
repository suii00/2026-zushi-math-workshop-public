module

public import Mathlib

@[expose] public section

/-!
# Obstructions to preserving a prescribed independent set

A seven-vertex branch meets the hub only at its first vertex, which
has one child. Two score tables control all local moves, including the
first opening of the hub when the initial hole lies in this branch.
Accounting for the exterior path and assembling the plays are separate.
-/

namespace EdgeLoss.ArmBarrier

structure Arm where
  n : ℕ
  edges : List (ℕ × ℕ)
  selected : ℕ
  alpha : ℕ
  demand : ℤ
  discount : ℤ
  starts : List ℕ
  scores : Array ℤ

def opening : List ℕ :=
   [3,4,5,9,13,17,18,19,20,22,23,24,25,29,31,33,37,48,49,51,52,57,63,65,66,
    67,68,70,71,72,73,75,76,80,82,88,90,91,92,95,96,97,101,103,105,111,112,
    114,115,116,119,121,123,124,125,126]

def branch (first : Bool) : Arm :=
  ⟨7,[(0,1),(1,2),(2,3),(3,4),(2,5),(5,6)],85,4,
   if first then 4 else 6, if first then 1 else 3,
   if first then opening else [],
   if first then
   #[-1,0,0,3,-2,0,0,3,-1,0,0,3,0,3,0,3,
    -3,-2,-2,-1,-1,1,-2,1,-2,0,0,3,-2,-1,0,3,
    -1,0,0,3,0,3,0,3,0,3,5,8,8,11,13,16,
    -2,-1,0,3,0,1,3,6,0,3,0,3,3,6,8,11,
    -3,-2,-2,-1,-1,1,-2,1,-2,-1,0,3,0,1,3,6,
    -1,1,0,1,1,4,6,9,-1,1,-2,1,0,1,3,6,
    -2,0,0,3,-2,-1,0,3,0,3,0,3,3,6,8,11,
    -1,1,-2,1,0,1,3,6,-2,-1,0,3,-2,1,-1,0]
   else
   #[2,3,1,4,-2,1,3,6,1,4,6,9,1,4,6,9,
    -3,-2,-2,-1,-1,2,-2,1,-2,1,3,6,-2,-1,1,4,
    1,4,6,9,1,4,6,9,6,9,11,14,14,17,19,22,
    -2,-1,1,4,4,7,9,12,1,4,6,9,9,12,14,17,
    -3,-2,-2,-1,-1,2,-2,1,-2,-1,1,4,4,7,9,12,
    2,5,1,4,4,7,9,12,-1,2,-2,1,1,4,6,9,
    -2,1,3,6,-2,-1,1,4,1,4,6,9,9,12,14,17,
    -1,2,-2,1,1,4,6,9,-2,-1,1,4,-2,1,-1,0]⟩

def Arm.full (A : Arm) := 2^A.n - 1

def Arm.score (A : Arm) (s : ℕ) : ℤ := A.scores[s]?.getD 0

def Arm.occupied (A : Arm) (s : ℕ) : ℕ :=
  ((List.range A.n).filter fun i => s.testBit i).length

def Arm.indep (A : Arm) (s : ℕ) : Bool :=
  A.edges.all fun (x,y) => !(s.testBit x && s.testBit y)

/-- A jump is encoded by its three-bit mask and the two bits occupied
before it. Generate both directions of every two-edge path. -/
def Arm.jumps (A : Arm) : List (ℕ × ℕ) :=
  let oriented := A.edges ++ A.edges.map Prod.swap
  oriented.flatMap fun (x,y) =>
    oriented.filterMap fun (u,z) =>
      if y = u ∧ x ≠ z then some (2^x+2^y+2^z,2^x+2^y) else none

def Arm.localOK (A : Arm) (s : ℕ) : Bool :=
  let d := A.score s
  let first := A.starts.contains s
  let size := A.occupied s
  let changed := if s &&& A.selected == s then 0 else A.discount
  (A.jumps.all fun (m,take) =>
    if s &&& m == take then
      A.score (s ^^^ m) ≤ d && (!first || A.starts.contains (s ^^^ m))
    else true) &&
  (if s.testBit 0 then decide (A.score (s ^^^ 1) ≤ d-1)
   else A.score (s ^^^ 1) ≤ d+3 && (!first || A.score (s ^^^ 1) ≤ 1)) &&
  (if s % 4 == 1 then A.score (s ^^^ 3) ≤ d+2 && (!first || A.score (s ^^^ 3) ≤ 0)
   else s % 4 != 3 || A.score (s ^^^ 3) ≤ d-2) &&
  (!A.indep s ||
    (size ≤ A.alpha && (size != A.alpha || s == A.selected) &&
     A.demand ≤ d + 4*((A.alpha : ℤ) - size) + changed))

def Arm.valid (A : Arm) : Bool :=
  A.scores.size == A.full + 1 &&
  A.score A.full == 0 && A.score (A.full - 1) ≤ -1 &&
  A.indep A.selected && A.occupied A.selected == A.alpha &&
  (A.starts.isEmpty || (List.range A.n).all fun i => A.starts.contains (A.full - 2^i)) &&
  (List.range (A.full+1)).all A.localOK

set_option maxHeartbeats 2000000 in
theorem checked : (branch false).valid = true ∧ (branch true).valid = true ∧
    ((List.range 7).all fun i => opening.contains (127 - 2^i)) = true := by
  decide +kernel

/-- Project any accepted table to one local state. -/
theorem Arm.at_state {A : Arm} (h : A.valid = true) {s : ℕ} (hs : s ≤ A.full) :
    A.localOK s = true := by
  unfold Arm.valid at h
  rw [Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2 s (List.mem_range.mpr (by omega))

/-- On an independent target the price for a fork can fall
only when a new vertex is used in that fork. -/
theorem Arm.final_bound {A : Arm} (h : A.valid = true) {s : ℕ} (hs : s ≤ A.full)
    (ind : A.indep s = true) :
    A.demand ≤ A.score s + 4*((A.alpha : ℤ) - A.occupied s) +
      (if s &&& A.selected == s then 0 else A.discount) := by
  have ok := Arm.at_state h hs
  unfold Arm.localOK at ok
  simp only [Bool.and_eq_true] at ok
  have q := ok.2
  simp only [ind, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at q
  exact q.2

open Real
open scoped goldenRatio

/-- Bits of the path are read starting at the hub. -/
def separated : Bool → List Bool → Prop
  | _, [] => True
  | b, c :: p => (b = true → c = false) ∧ separated c p

noncomputable def vacancy : List Bool → ℝ
  | [] => 0
  | c :: p => (if c then 0 else 1) + φ⁻¹ * vacancy p

/-- A missing path peg can release at most one unit of weight.
An occupied hub costs at least one missing path peg. -/
theorem vacancy_bound {n : ℕ} {b : Bool} {p : List Bool}
    (len : p.length = 2*n+1) (sep : separated b p) :
    p.count true + b.toNat ≤ n+1 ∧
    vacancy p ≤ 1 - (φ⁻¹ ^ 2)^n + (n+1 - (p.count true : ℝ)) := by
  induction n generalizing p b with
  | zero =>
    match p with
    | [] | _ :: _ :: _ => simp at len
    | [c] =>
      cases b <;> cases c <;>
        simp [separated, vacancy] at sep ⊢
  | succ n ih =>
    match p with
    | [] | [_] => simp at len
    | a :: c :: t =>
      obtain ⟨ba, ac, tail⟩ := sep
      obtain ⟨cnt, wt⟩ := ih (p := t) (by simp at len; omega) tail
      have f : φ⁻¹ + φ⁻¹ ^ 2 = 1 := by
        rw [inv_goldenRatio, neg_sq, goldenConj_sq]
        ring
      have pos := inv_pos.mpr goldenRatio_pos
      have small := inv_lt_one_of_one_lt₀ one_lt_goldenRatio
      have prev : (t.count true : ℝ) + c.toNat ≤ n+1 := by exact_mod_cast cnt
      have gain := mul_le_mul_of_nonneg_left wt (sq_nonneg (φ⁻¹))
      have slack := mul_nonneg pos.le (sub_nonneg.mpr prev)
      constructor
      · cases b <;> cases a <;> cases c <;>
          simp at ba ac cnt ⊢ <;> omega
      · rw [vacancy, vacancy, pow_succ]
        have twice : 1 ≤ 2*φ⁻¹ := by nlinarith
        have diff := congrArg (fun r : ℝ => r * (n+1 - (t.count true : ℝ))) f
        generalize φ⁻¹ = r at *
        cases a <;> cases c <;>
          simp at ac prev slack ⊢ <;>
          linarith

/-- The initial branch may lose two score units. The very first
contact with the exterior path restores at least one of them. -/
theorem sum_bound {r s k x z e : ℕ} {score path budget : ℝ}
    (inv : 2*(e : ℝ) + score ≤ 2*(path + budget + 1) + 1)
    (forks : 6*(r : ℝ) ≤ score + 4*x + 3*s)
    (vacant : path ≤ z)
    (blocked : e ≤ z) (loss : x+z+1 ≤ k+e) :
    6*(r : ℝ) - 4*k + 1 - 3*s ≤ 2*budget := by
  have b : (e : ℝ) ≤ z := by exact_mod_cast blocked
  have c : (x : ℝ)+z+1 ≤ k+e := by exact_mod_cast loss
  linarith

def forks (k : ℕ) := (6*k-2)/7

def gap (k : ℕ) := 6*k-7*forks k-1

def minimum (k : ℕ) := (6*forks k + (if gap k = 1 then 0 else 1) + 2 - 4*k)/3

theorem gap_bounds {k : ℕ} (hk : 3 ≤ k) : 1 ≤ gap k ∧ gap k ≤ 7 := by
  unfold gap forks
  omega

theorem necessary {k s : ℕ} (hk : 3 ≤ k)
    (price : 6*(forks k : ℝ) - 4*k + 1 - 3*s ≤ 2/φ^(gap k)) : minimum k ≤ s := by
  have g := gap_bounds hk
  have f := one_lt_goldenRatio
  unfold minimum
  by_cases h : gap k = 1
  · rw [ite_eq_left h]
    rw [h,pow_one] at price
    have t : 2/φ < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    have x : 6*forks k + 1 < 4*k + 3*s + 2 := by
      exact_mod_cast (show 6*(forks k : ℝ) + 1 < 4*k + 3*s + 2 by linarith)
    omega
  · rw [ite_eq_right h]
    have t : 2/φ^(gap k) < 1 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [pow_le_pow_right₀ f.le (show 2 ≤ gap k by omega),goldenRatio_sq]
    have x : 6*forks k + 1 < 4*k + 3*s + 1 := by
      exact_mod_cast (show 6*(forks k : ℝ) + 1 < 4*k + 3*s + 1 by linarith)
    omega

/-- Positive for every k ≥ 3, with a uniform linear approximation. -/
theorem growth {k : ℕ} (hk : 3 ≤ k) :
    1 ≤ minimum k ∧ 8*k ≤ 21*minimum k + 41 ∧ 21*minimum k ≤ 8*k + 3 := by
  unfold minimum gap forks
  split <;> omega

/-- The four rows of the constructive proof. The two free counts are
the number of RFRF branches and the number of EF branches. -/
theorem allocation {k : ℕ} (hk : 3 ≤ k) :
    (∃ u q : ℕ, 1 ≤ u ∧ k = 3*(u+q) ∧ forks k = 3*u+2*q-1 ∧ minimum k = 2*u-1) ∨
    (∃ u q : ℕ, k = 3*(u+q)+4 ∧ forks k = 3*u+2*q+3 ∧ minimum k = 2*u+1) ∨
    (∃ u q : ℕ, k = 3*(u+q)+2 ∧ forks k = 3*u+2*q+1 ∧ minimum k = 2*u) ∨
    (gap k = 1 ∧ ∃ u q : ℕ, k = 3*(u+q)+3 ∧ forks k = 3*u+2*q+3 ∧
      minimum k = 2*u+2) := by
  unfold minimum gap forks
  by_cases hz : k%3 = 0
  · by_cases e : 6*k - 7*((6*k-2)/7) - 1 = 1
    · right; right; right
      exact ⟨e,(6*k-2)/7-2*(k/3)-1,3*(k/3)-(6*k-2)/7, by split <;> omega⟩
    · left
      exact ⟨(6*k-2)/7+1-2*(k/3),3*(k/3)-1-(6*k-2)/7,by split <;> omega⟩
  · by_cases ho : k%3 = 1
    · right; left
      exact ⟨(6*k-2)/7-2*(k/3)-1,3*(k/3)-(6*k-2)/7,by split <;> omega⟩
    · right; right; left
      exact ⟨(6*k-2)/7-2*(k/3)-1,3*(k/3)+1-(6*k-2)/7,by split <;> omega⟩

/-- The hub inequality (4) and the final word budget suffice. No
assumption on where the pegs of the path remain is needed. -/
theorem barrier {n k s x : ℕ} {b : Bool} {p : List Bool} {W : ℝ}
    (hk : 3 ≤ k) (len : p.length = 2*n+1) (sep : separated b p)
    (price : W - φ ≤ φ^(2*n+1-gap k)) (long : gap k ≤ 2*n+1)
    (score : 6*(forks k : ℝ) - 4*x - 3*s - 1 ≤
      2*(vacancy p + W / φ^(2*n+1)) - 2*b.toNat)
    (loss : x + (n+1 - p.count true) + 1 ≤ k + b.toNat) :
    minimum k ≤ s := by
  obtain ⟨cnt, wt⟩ := vacancy_bound len sep
  have z : b.toNat ≤ n+1 - p.count true := by omega
  have path : vacancy p - (1 - (φ⁻¹ ^ 2)^n) ≤ ((n+1 - p.count true : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linarith
  have pos := goldenRatio_pos
  have eq : (φ⁻¹ ^ 2)^n = φ / φ^(2*n+1) := by
    rw [← pow_mul, inv_pow, pow_succ]
    field_simp
  have gain : (W - φ) / φ^(2*n+1) ≤ 1 / φ^(gap k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ φ^(2*n+1-gap k)*φ^(gap k) := by gcongr
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel long]
  apply necessary hk
  rw [eq] at path
  rw [sub_div, one_div] at gain
  rw [div_eq_mul_inv]
  refine sum_bound (x := x) (score := 6*(forks k : ℝ) - 4*x - 3*s)
    ?_ (by linarith) path z loss
  linarith

end EdgeLoss.ArmBarrier
