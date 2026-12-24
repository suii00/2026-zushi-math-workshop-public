import EvenThreshold

namespace EvenBlocks

/-- At heap a*y+r the first argument of f is the invariant residue r. -/
def lift (a : Nat) (f : Nat → Nat → Nat) (x : Nat) := f (x%a) (x/a)
def canPass (positive : Bool) (a x : Nat) : Prop := if positive then 0<x else a≤x
instance (p : Bool) (a x : Nat) : Decidable (canPass p a x) := by unfold canPass; split <;> infer_instance

def normalGame (a n : Nat) := lift a (fun _ => G n)
def withGame (p : Bool) (a n : Nat) := lift a (fun r => if p ∧ r≠0 then E n else H n)

def backStep (a x k : Nat) (v : Nat → Nat) := if a*k ≤ x then [v (x-a*k)] else []
def scaledBack (a L x : Nat) (v : Nat → Nat) := backStep a x 1 v ++ backStep a x L v ++ backStep a x (L+1) v
def scaledForward (a L x : Nat) (v : Nat → Nat) := [v (x+a*1),v (x+a*L),v (x+a*(L+1))]

private theorem lift_at {a r : Nat} (y : Nat) (hr : r<a) (f : Nat → Nat → Nat) :
    lift a f (a*y+r) = f r y := by
  simp [lift,Nat.mul_add_div (show 0<a by omega),Nat.mod_eq_of_lt hr,Nat.div_eq_of_lt hr]

private theorem legal_iff {a r : Nat} (k y : Nat) (hr : r<a) : a*k ≤ a*y+r ↔ k≤y := by
  constructor
  · intro h; by_contra bad
    have next := Nat.mul_le_mul_left a (show y+1≤k by omega)
    rw [Nat.mul_succ] at next
    omega
  · intro h; have := Nat.mul_le_mul_left a h; omega

private theorem subtract_eq {a k y r : Nat} (h : k≤y) :
    a*y+r-a*k = a*(y-k)+r := by
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left a h
  omega

private theorem back_at_residue {a r : Nat} (L y : Nat) (hr : r<a) (f : Nat → Nat → Nat) :
    scaledBack a L (a*y+r) (lift a f) = legalBack L y (f r) := by
  have step (k : Nat) :
      backStep a (a*y+r) k (lift a f) = (if k≤y then [f r (y-k)] else []) := by
    unfold backStep
    simp only [legal_iff _ _ hr]
    split
    · rename_i h; rw [subtract_eq h,lift_at _ hr]
    · rfl
  simp only [scaledBack,legalBack,step]

private theorem forward_at_residue {a r : Nat} (L y : Nat) (hr : r<a) (f : Nat → Nat → Nat) :
    scaledForward a L (a*y+r) (lift a f) = legalForward L y (f r) := by
  have step (k : Nat) : a*y+r+a*k=a*(y+k)+r := by rw [Nat.mul_add]; omega
  simp only [scaledForward,legalForward,step,lift_at _ hr]

/-- The explicit scaled functions satisfy the actual normal-play recurrences
    under either rule, with a pass move dropping the flag at the same heap. -/
theorem scaled_game (p : Bool) (a n x : Nat) (ha : 0<a) (hn : 0<n) :
    let g := normalGame a n
    let h := withGame p a n
    mex4 (scaledBack a (2*n) x g) = g x ∧
    mex4 (scaledForward a (2*n) x g) = g x ∧
    mex4 ((if canPass p a x then [g x] else []) ++ scaledBack a (2*n) x h) = h x := by
  generalize he : x/a = y
  generalize re : x%a = r
  have hr : r<a := re ▸ Nat.mod_lt x ha
  have decomp : a*y+r=x := by rw [←he,←re,Nat.div_add_mod]
  dsimp only
  rw [← decomp]
  simp only [normalGame,withGame,back_at_residue _ _ hr,forward_at_residue _ _ hr,lift_at _ hr]
  have law := normalized n y hn
  refine ⟨law.ordinaryGame,law.ordinaryForward,?_⟩
  have ok : a≤a*y+r ↔ 0<y := by simpa only [Nat.mul_one,Nat.succ_le_iff] using legal_iff 1 y hr
  have zero : a*y+r=0 ↔ (y=0 ∧ r=0) := by
    rw [Nat.add_eq_zero_iff,Nat.mul_eq_zero]
    simp [show a≠0 by omega]
  by_cases useE : p ∧ r≠0
  · obtain ⟨hp,h⟩ := useE
    simpa [canPass,hp,h,show 0<a*y+r by omega] using law.extraGame
  · simp only [ite_eq_right useE]
    have valid : canPass p a (a*y+r) ↔ y≠0 := by
      cases p <;> simp_all [canPass] <;> omega
    simp only [valid]
    by_cases z : y=0 <;> simpa [z] using law.blockedGame

def threshold (p : Bool) (a n : Nat) := if p then a*cutoff n+1 else a*(cutoff n+1)

def tailAt (p : Bool) (a n x : Nat) : Prop :=
  let h := withGame p a n
  mex4 (scaledBack a (2*n) x h) = h x ∧ mex4 (scaledForward a (2*n) x h) = h x

theorem scaled_tail (p : Bool) (a n x : Nat) (ha : 0<a) (hn : 0<n)
    (hx : threshold p a n ≤ x) : tailAt p a n x := by
  let y := x/a
  let r := x%a
  have hr : r<a := Nat.mod_lt x ha
  have decomp : a*y+r=x := Nat.div_add_mod x a
  rw [← decomp] at hx ⊢
  simp only [tailAt,withGame,back_at_residue _ _ hr,forward_at_residue _ _ hr,lift_at _ hr]
  have law := normalized n y hn
  cases p with
  | false =>
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    exact law.blockedTail ((legal_iff _ _ hr).mp hx)
  | true =>
    simp only [threshold,↓reduceIte] at hx
    by_cases eq : r=0
    · have strict : a*cutoff n<a*y := by omega
      simpa [eq] using law.blockedTail ((Nat.mul_lt_mul_left ha).mp strict)
    · simpa [eq] using law.extraTail ((legal_iff _ _ hr).mp (by omega))

theorem threshold_last (p : Bool) (a n : Nat) (ha : 0<a) (hn : 0<n) :
    ∃ x, x+1=threshold p a n ∧ ¬tailAt p a n x := by
  let r := if p then 0 else a-1
  have hr : r<a := by cases p <;> simp [r] <;> omega
  refine ⟨a*cutoff n+r,?_,?_⟩
  · cases p <;> simp [r,threshold,Nat.mul_succ]; omega
  · simp only [tailAt,withGame,back_at_residue _ _ hr,forward_at_residue _ _ hr,lift_at _ hr]
    have cond : ¬ (p ∧ r≠0) := by cases p <;> simp [r]
    simp only [ite_eq_right cond]
    exact fun h => normalized_failure n hn h.1

#print axioms scaled_game
#print axioms scaled_tail
#print axioms threshold_last
end EvenBlocks
