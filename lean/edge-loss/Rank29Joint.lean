import Std

/-!
The local potential inequalities and their sum in JointRepair.md.
Each Jump records values on the affected part of the graph. The variable
c is the sum of all contributions which the move does not change.
The enumeration of paths in the graph is in the mathematical proof.
-/

namespace Rank29Joint

def arm (m r : Nat) (z h : Bool) : Int :=
  (if h then 1 else 0) +
  (if z then if r = m then 4 else 2 else 0) -
  max 0 (3 - 2 * (r : Int))

theorem fullValue (m : Nat) (hm : 3 ≤ m) : arm m m true false = 4 := by
  unfold arm
  simp
  omega

theorem independentArm (m r : Nat) (z h : Bool) (hm : 3 ≤ m)
    (hi : r = 0 ∨ (z = false ∧ h = false)) : arm m r z h ≤ 0 := by
  cases z <;> cases h <;> simp [arm] at * <;> (repeat' first | split | omega)

theorem independentCentre (y g : Bool) (hi : y = false ∨ g = false) :
    (if y then 1 else 0 : Int) + (if g then 2 else 0) ≤ 2 := by
  cases y <;> cases g <;> simp at * <;> omega

/-- The first and last arguments are the values just before and after a jump. -/
inductive Jump (m : Nat) : Int → Int → Prop where
  | ygu (c : Int) : Jump m (c+3) c
  | ugy (c : Int) : Jump m (c+2) (c+1)
  | gyz (c : Int) (r : Nat) (h : Bool) :
      Jump m (c+3+arm m r false h) (c+arm m r true h)
  | zyg (c : Int) (r : Nat) (h : Bool) :
      Jump m (c+1+arm m r true h) (c+2+arm m r false h)
  | guh (c : Int) : Jump m (c+2) (c+1)
  | hug (c : Int) : Jump m (c+1) (c+2)
  | zyz (c : Int) (r s : Nat) (h k : Bool) :
      Jump m (c+1+arm m r true h+arm m s false k)
             (c+arm m r false h+arm m s true k)
  | huh (c : Int) : Jump m (c+1) (c+1)
  | yzp (c : Int) (r : Nat) (h : Bool) (hr : r < m) :
      Jump m (c+1+arm m r true h) (c+arm m (r+1) false h)
  | pzy (c : Int) (r : Nat) (h : Bool) (hr : 0 < r) :
      Jump m (c+arm m r true h) (c+1+arm m (r-1) false h)
  | zph (c : Int) (r : Nat) (hr : 0 < r) :
      Jump m (c+arm m r true false) (c+arm m (r-1) false true)
  | hpz (c : Int) (r : Nat) (hr : 0 < r) :
      Jump m (c+arm m r false true) (c+arm m (r-1) true false)
  | uhp (c : Int) (r : Nat) (z : Bool) (hr : r < m) :
      Jump m (c+arm m r z true) (c+arm m (r+1) z false)
  | phu (c : Int) (r : Nat) (z : Bool) (hr : 0 < r) :
      Jump m (c+arm m r z true) (c+arm m (r-1) z false)
  | pzp (c : Int) (r : Nat) (h : Bool) (hr : r < m) :
      Jump m (c+arm m r true h) (c+arm m r false h)
  | php (c : Int) : Jump m (c+1) c

theorem oneStep {m : Nat} (hm : 3 ≤ m) {a b : Int} (step : Jump m a b) :
    a ≤ b + 3 := by
  cases step <;> (try simp only [arm, Bool.false_eq_true, ↓reduceIte]) <;>
    (repeat' first | split | omega)

inductive Plays (m : Nat) : Nat → Int → Int → Prop where
  | stop (a : Int) : Plays m 0 a a
  | play {a b c : Int} {n : Nat} :
      Jump m a b → Plays m n b c → Plays m (n+1) a c

theorem lowerBound {m n k : Nat} {v : Int} (hm : 3 ≤ m)
    (path : Plays m n (2+4*(k : Int)) v) (finalValue : v ≤ 2) :
    (4*k + 2) / 3 ≤ n := by
  have steps {a b : Int} {t : Nat} (p : Plays m t a b) : a ≤ b + 3 * t := by
    induction p with
    | stop => omega
    | play j _ ih =>
      have := oneStep hm j
      omega
  have := steps path
  omega

abbrev State := Nat × Bool × Bool

def total (m : Nat) (y g : Bool) (arms : List State) : Int :=
  (if y then 1 else 0) + (if g then 2 else 0) +
    (arms.map (fun a => arm m a.1 a.2.1 a.2.2)).sum

theorem sharpObstruction {m n k : Nat} (hm : 3 ≤ m) {y g : Bool} {arms : List State}
    (hc : y = false ∨ g = false)
    (ha : ∀ a ∈ arms, a.1 = 0 ∨ (a.2.1 = false ∧ a.2.2 = false))
    (path : Plays m n (total m false true (List.replicate k (m, true, false)))
      (total m y g arms)) : (4*k + 2) / 3 ≤ n := by
  have initial : total m false true (List.replicate k (m, true, false)) = 2+4*(k : Int) := by
    clear path
    induction k with
    | zero => simp [total]
    | succ k ih =>
      simp [total, List.replicate_succ, fullValue m hm] at ih ⊢
      omega
  have endSum : (arms.map (fun a => arm m a.1 a.2.1 a.2.2)).sum ≤ 0 := by
    clear path
    induction arms with
    | nil => simp
    | cons a l ih =>
      have thisArm := independentArm m a.1 a.2.1 a.2.2 hm (ha a (by simp))
      have tail := ih (fun b hb => ha b (by simp [hb]))
      simp only [List.map_cons, List.sum_cons]
      omega
  rw [initial] at path
  apply lowerBound hm path
  have centre := independentCentre y g hc
  unfold total
  omega

end Rank29Joint

#print axioms Rank29Joint.fullValue
#print axioms Rank29Joint.independentArm
#print axioms Rank29Joint.independentCentre
#print axioms Rank29Joint.oneStep
#print axioms Rank29Joint.lowerBound

#print axioms Rank29Joint.sharpObstruction
