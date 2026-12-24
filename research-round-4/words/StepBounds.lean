import Std

namespace SevenRunSteps

abbrev Values := Nat → Int
abbrev Step := List Nat

inductive Term where
  | half (i : Nat) (par : Option Nat)
  | whenEven (i j : Nat)
  | minusOne
deriving Repr

def bump (x : Values) (s : Step) (i : Nat) : Int :=
  if i∈s then x i+2 else x i

def value (x : Values) : Term → Int
  | .half i none => x i / 2
  | .half i (some j) => (x i + x j%2)/2
  | .whenEven i j => if x j%2=0 then x i else 0
  | .minusOne => -1

def gain (x : Values) (s : Step) : Term → Int
  | .half i _ => if i∈s then 1 else 0
  | .whenEven i j => if i∈s ∧ x j%2=0 then 2 else 0
  | .minusOne => 0

theorem stable_parity (x : Values) (s : Step) (i : Nat) :
    (bump x s i)%2 = x i%2 := by unfold bump; split <;> omega

theorem value_bump (t : Term) (x : Values) (s : Step) :
    value (bump x s) t = value x t + gain x s t := by
  cases t with
  | half i p =>
    cases p with
    | none => simp only [value,gain,bump]; split <;> omega
    | some j =>
      simp only [value,gain]
      rw [stable_parity x s j]
      unfold bump
      split <;> omega
  | whenEven i j =>
    simp only [value,gain]
    rw [stable_parity x s j]
    by_cases hi : i∈s <;> by_cases hj : x j%2=0 <;> simp [bump,hi,hj]
  | minusOne => rfl

def total {α} (f : α→Int) (xs : List α) := (xs.map f).sum

private theorem total_add {α} (f g h : α → Int) (xs : List α)
    (eq : ∀ i, f i = g i+h i) : total f xs=total g xs+total h xs := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih => simp only [total,List.map_cons,List.sum_cons] at *; rw [eq,ih]; omega

def gap (ts : List Term) (x : Values) :=
  4 * total (value x) ts - total x (List.range 7)

def change (ts : List Term) (x : Values) (s : Step) :=
  4 * total (gain x s) ts - total (fun i => if i∈s then 2 else 0) (List.range 7)

theorem gap_bump (ts : List Term) (x : Values) (s : Step) :
    gap ts (bump x s)=gap ts x+change ts x s := by
  unfold gap change
  have h1 := total_add (value (bump x s)) (value x) (gain x s) ts (fun i => value_bump i x s)
  have h2 := total_add (bump x s) x (fun i => if i∈s then 2 else 0) (List.range 7)
    (fun i => by unfold bump; split <;> omega)
  omega

theorem change_parity (ts : List Term) (x y : Values) (s : Step)
    (eq : ∀ i, x i%2=y i%2) : change ts x s=change ts y s := by
  have same : gain x s=gain y s := by
    funext t
    cases t <;> simp [gain,eq]
  simp only [change,same]

inductive Generated (base : Values) (steps : List Step) : Values → Prop
  | base : Generated base steps base
  | bump {x} {s} : Generated base steps x → s ∈ steps →
      Generated base steps (SevenRunSteps.bump x s)

def lookup (xs : List Int) : Values := fun i => xs[i]?.getD 0

def check (xs : List Int) (steps : List Step) (ts : List Term) : Bool :=
  decide (0 < gap ts (lookup xs)) &&
    steps.all fun s => decide (0 ≤ change ts (lookup xs) s)

/-- The arithmetic certificate needs only the minimal representative of one
fixed order/parity type and one gain per allowed two-letter increment. -/
theorem certify (xs : List Int) (steps : List Step) (ts : List Term) (x : Values)
    (hc : check xs steps ts=true) (hx : Generated (lookup xs) steps x) :
    (total x (List.range 7))/4 + 1 ≤ total (value x) ts := by
  have checks := Bool.and_eq_true_iff.mp hc
  have h0 := of_decide_eq_true checks.1
  have hd : ∀ s ∈ steps, 0≤change ts (lookup xs) s := by
    intro s hs
    exact of_decide_eq_true ((List.all_eq_true.mp checks.2) s hs)
  have good : 0<gap ts x ∧ ∀ i, x i%2 = lookup xs i%2 := by
    induction hx with
    | base => exact ⟨h0,fun _ => rfl⟩
    | @bump y s _ hs ih =>
      rw [gap_bump, change_parity ts y (lookup xs) s ih.2]
      exact ⟨by have := hd s hs; omega,fun i => (stable_parity y s i).trans (ih.2 i)⟩
  unfold gap at good
  omega

#print axioms certify
end SevenRunSteps
