module

public import EdgeLoss.Six

@[expose] public section

/-!
# The higher thresholds of the six-vertices-per-loss construction

The ordinary stock counts whole units of exterior weight. For each higher
target we keep the exact weight E as well. We prove the needed affine
inequalities at Y=0 and Y=Z and combine them with nonnegative coefficients.
-/

namespace EdgeLoss.Six

open Relation

def affineArm (y : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 2 + y
  | 3 => 3 + y
  | 4 => 1 - y
  | 5 => 3
  | 6 => 1
  | _ => 2

def affineOffset (s : Mask) (f : Bool) (y : ℤ) : ℤ :=
  if f then 2+y else
    5 + 2*y - (2+y)*bit s 0 - (1+y)*bit s 1 - affineArm y (s.val/4)

/-- The second path vertex is spent exactly in the jump onto d. -/
def extra (j : Fin 14) : ℤ := if j = 12 then 1 else 0

private def check (s : Mask) (f : Bool) (j : Fin 14) (y : ℤ) : Bool :=
  let r := rule s f j
  !r.ok || decide (affineOffset s f y + (2+y)*r.gain ≤
    affineOffset (r.next s) (f && !r.touch) y + if f then 0 else r.cost + y*extra j)

private theorem two_checks : ∀ (s : Mask) (f : Bool) (j : Fin 14),
    check s f j 0 = true ∧ check s f j 1 = true := by decide +kernel

private theorem endpoint : ∀ (s : Mask), independent s = true →
    affineOffset s false 0 + 4 * (count s : ℤ) ≤ 12 ∧
    affineOffset s false 1 + 6 * (count s : ℤ) ≤ 19 := by decide +kernel

def credit (Z Y : ℤ) (s : State) : ℤ :=
  (Z-Y)*affineOffset s.mask s.fresh 0 + Y*affineOffset s.mask s.fresh 1

structure ExactState extends State where
  holes : ℕ

/-- The stock component retains the ordinary local step conditions. This
refinement records a lower bound for the actual change in exterior hole
weight for the same move. -/
def ExactStep (Z Y : ℤ) (s t : ExactState) : Prop :=
  ∃ j : Fin 14,
    let r := rule s.mask s.fresh j
    r.ok = true ∧ 0 ≤ (s.stock : ℤ) + r.cost ∧
      t.mask = r.next s.mask ∧ t.fresh = (s.fresh && !r.touch) ∧
      t.score ≤ s.score + r.gain ∧ r.required s.stock ≤ t.stock ∧
      (s.holes : ℤ) + Z*r.cost + Y*extra j ≤ t.holes

def ExactSafe (Z Y : ℤ) (s : ExactState) : Prop :=
  (2*Z+Y)*s.score ≤ credit Z Y s.toState + if s.fresh then 0 else (s.holes : ℤ)

variable {s t : ExactState} {Z Y : ℤ}

theorem forget_exact (st : ExactStep Z Y s t) : Step s.toState t.toState := by
  obtain ⟨j,ho,hc,hm,hf,hr,hk,_⟩ := st
  exact ⟨j,ho,hc,hm,hf,hr,hk⟩

private theorem credit_step (hy : 0 ≤ Y) (hz : Y ≤ Z) (s : Mask) (f : Bool)
    (j : Fin 14) (ho : (rule s f j).ok = true) :
    let r := rule s f j
    (Z-Y)*affineOffset s f 0 + Y*affineOffset s f 1 + (2*Z+Y)*r.gain ≤
      (Z-Y)*affineOffset (r.next s) (f && !r.touch) 0 +
      Y*affineOffset (r.next s) (f && !r.touch) 1 +
      if f then 0 else Z*r.cost + Y*extra j := by
  obtain ⟨a,b⟩ := two_checks s f j
  simp [check,ho] at a b
  have p := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hz)
  have q := mul_le_mul_of_nonneg_left b hy
  cases f <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> linarith only [p,q]

private theorem exact_step_safe (hy : 0 ≤ Y) (hz : Y ≤ Z) (hs : ExactSafe Z Y s)
    (st : ExactStep Z Y s t) : ExactSafe Z Y t := by
  obtain ⟨j,ho,_,hm,hf,hr,_,he⟩ := st
  have h := credit_step hy hz s.mask s.fresh j ho
  have p := mul_le_mul_of_nonneg_left hr (by omega : 0 ≤ 2*Z+Y)
  unfold ExactSafe credit at *
  rw [hm,hf]
  cases e : s.fresh <;> simp only [e, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at *
  · linarith only [p,h,hs,he]
  split <;> linarith [Int.natCast_nonneg t.holes]

theorem exact_invariant (hy : 0 ≤ Y) (hz : Y ≤ Z) (hs : Start s.toState)
    (play : ReflTransGen (ExactStep Z Y) s t) : ExactSafe Z Y t := by
  induction play with
  | refl =>
    rcases hs with ⟨hf,hr,_⟩|⟨hf,hr,hm⟩
    · simp [ExactSafe,credit,hf,hr,affineOffset]
      linarith
    have c₀ : affineOffset 31 false 0 = 0 := by decide +kernel
    have c₁ : affineOffset 31 false 1 = 0 := by decide +kernel
    simp only [ExactSafe,credit,hf,hm,c₀,c₁,mul_zero,zero_add,Bool.false_eq_true,↓reduceIte]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by omega) hr) (by omega)
  | tail _ st ih => exact exact_step_safe hy hz ih st

theorem exact_bound {k g : ℤ} (hy : 0 ≤ Y) (hz : Y ≤ Z) (hs : Start s.toState)
    (play : ReflTransGen (ExactStep Z Y) s t) (ht : Finish k g t.toState) :
    2*Z + (2*(g-3*k)-1)*(2*Z+Y) ≤ (t.holes : ℤ) := by
  have h := exact_invariant hy hz hs play
  obtain ⟨a,b⟩ := endpoint t.mask ht.indep
  have p := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hz)
  have q := mul_le_mul_of_nonneg_left b hy
  simp only [ExactSafe,credit,ht.opened,ht.score,Bool.false_eq_true,↓reduceIte] at h
  linarith only [p,q,h]

/-- As in the first threshold, a missing path or core peg can only increase
the supply requirement. The quantity J is the packed path weight and
bonus is the extra weight forced by meeting the attachment set. -/
theorem higher_supply_bound {k g δ i j J bonus α pathTotal Q : ℤ} (hy : 0 ≤ Y)
    (hz : Y ≤ Z) (hz' : 0 < Z) (hs : Start s.toState)
    (play : ReflTransGen (ExactStep Z Y) s t) (ht : Finish k g t.toState)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (target : 3*k+δ+i+j ≤ g)
    (small : J+bonus < 2*Z)
    (budget : (t.holes : ℤ) + α-j + (if i+j = 0 then J+bonus else 0) ≤ pathTotal+Q) :
    2*Z + (2*δ-1)*(2*Z+Y) + J+bonus + α ≤ pathTotal+Q := by
  have h := exact_bound hy hz hs play ht
  have a := mul_le_mul_of_nonneg_right
    (show 2*(δ+i+j)-1 ≤ 2*(g-3*k)-1 by omega) (by omega : 0 ≤ 2*Z+Y)
  split at budget
  · have hi' : i = 0 := by omega
    have hj' : j = 0 := by omega
    subst i
    subst j
    linarith
  have b := mul_le_mul_of_nonneg_right (show 1 ≤ i+j by omega) hz'.le
  have c := mul_le_mul_of_nonneg_left (show 1 ≤ Z by omega) (show 0 ≤ i+j by omega)
  have d := mul_nonneg (show 0 ≤ i+j by omega) hy
  linarith

#print axioms exact_invariant
#print axioms exact_bound
#print axioms higher_supply_bound

end EdgeLoss.Six
