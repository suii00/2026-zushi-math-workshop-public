import Mathlib

namespace DyadicGossip

/-- Leaves retain destinations; a fork records one independent fair choice. -/
inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α

namespace Tree
variable {α : Type*}

def outcomes : Tree α → List α
  | leaf a => [a]
  | fork l r => outcomes l ++ outcomes r

def cost : Tree α → ℚ
  | leaf _ => 0
  | fork l r => 1 + (cost l + cost r) / 2

def IsLeaf : Tree α → Prop
  | leaf _ => True
  | fork _ _ => False

/-- Every leaf is at depth k or k+1. -/
def Balanced : Tree α → ℕ → Prop
  | leaf _, k => k = 0
  | fork l r, 0 => IsLeaf l ∧ IsLeaf r
  | fork l r, k+1 => Balanced l k ∧ Balanced r k

theorem outcomes_pos (t : Tree α) : 0 < t.outcomes.length := by
  induction t with
  | leaf a => simp [outcomes]
  | fork l r hl hr => simp only [outcomes, List.length_append]; omega

theorem outcomes_one (t : Tree α) : t.outcomes.length = 1 ↔ t.IsLeaf := by
  cases t with
  | leaf a => simp [outcomes, IsLeaf]
  | fork l r =>
    have := outcomes_pos l
    have := outcomes_pos r
    simp only [outcomes, List.length_append, IsLeaf, iff_false]
    omega

/-- The linear majorant at k=0, with its equality cases. -/
private theorem zero_bound (t : Tree α) :
    t.cost ≤ (t.outcomes.length : ℚ) - 1 ∧
    (t.cost = (t.outcomes.length : ℚ) - 1 ↔ t.Balanced 0) := by
  induction t with
  | leaf a => simp [cost, outcomes, Balanced]
  | fork l r hl hr =>
    have h₁ : (1:ℚ) ≤ l.outcomes.length := by exact_mod_cast outcomes_pos l
    have h₂ : (1:ℚ) ≤ r.outcomes.length := by exact_mod_cast outcomes_pos r
    simp only [outcomes, List.length_append, Nat.cast_add, cost, Balanced]
    constructor
    · linarith [hl.1, hr.1]
    · constructor
      · intro h
        have a : (l.outcomes.length : ℚ) = 1 := by linarith [hl.1, hr.1]
        have b : (r.outcomes.length : ℚ) = 1 := by linarith [hl.1, hr.1]
        exact ⟨(outcomes_one l).1 (by exact_mod_cast a), (outcomes_one r).1 (by exact_mod_cast b)⟩
      · rintro ⟨a,b⟩
        cases l <;> cases r <;> simp_all [IsLeaf, outcomes, cost]

/-- This bound holds for every k. Near log₂(number of leaves) it is sharp. -/
theorem slot_bound (t : Tree α) (k : ℕ) :
    t.cost * 2^k ≤ ((k:ℚ)-1)*2^k + t.outcomes.length ∧
    (t.cost * 2^k = ((k:ℚ)-1)*2^k + t.outcomes.length ↔ t.Balanced k) := by
  induction k generalizing t with
  | zero => simpa only [pow_zero, Nat.cast_zero, zero_sub, mul_one, neg_add_eq_sub] using zero_bound t
  | succ k ih =>
    cases t with
    | leaf a =>
      simp only [cost, zero_mul, Nat.cast_succ, add_sub_cancel_right, outcomes,
                 List.length_singleton, Balanced, Nat.succ_ne_zero, iff_false]
      have hn : (0:ℚ) ≤ k := by positivity
      have hp : (0:ℚ) ≤ 2^(k+1) := by positivity
      have := mul_nonneg hn hp
      constructor <;> linarith
    | fork l r =>
      obtain ⟨hl,el⟩ := ih l
      obtain ⟨hr,er⟩ := ih r
      simp only [cost, pow_succ, Nat.cast_succ, add_sub_cancel_right, outcomes,
                 List.length_append, Nat.cast_add, Balanced]
      constructor
      · linarith only [hl,hr]
      · rw [←el,←er]
        constructor
        · intro h
          constructor <;> linarith only [h,hl,hr]
        · rintro ⟨h₁,h₂⟩
          linarith only [h₁,h₂]

end Tree

section Schedule
variable {α : Type*} [DecidableEq α]

/-- At a call touching the current vertex, stay at one endpoint or move to the other. -/
def histories : List (α × α) → α → Tree α
  | [], x => .leaf x
  | (u,v) :: tail, x =>
      if x = u ∨ x = v then .fork (histories tail u) (histories tail v)
      else histories tail x

variable [Fintype α]

/-- Pairwise averaging preserves total mass; a charge c at both endpoints adds 2c. -/
theorem pair_sum (f : α → ℚ) (u v : α) (h : u ≠ v) (c : ℚ) :
    (∑ x, (if x = u ∨ x = v then c + (f u + f v)/2 else f x)) =
      (∑ x, f x) + 2*c := by
  let d := c + (f u + f v)/2
  calc
    _ = ∑ x, (f x + (if x = u then d-f u else 0) +
                     (if x = v then d-f v else 0)) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases a : x = u
      · subst x; simp [h,d]
      by_cases b : x = v
      · subst x; simp [Ne.symm h,d]
      simp [a,b]
    _ = _ := by simp [Finset.sum_add_distrib,d]; ring

/-- Twice the calls count is the sum of expected trajectory costs over all starts. -/
theorem cost_sum (calls : List (α × α)) (distinct : ∀ p ∈ calls, p.1 ≠ p.2) :
    (∑ x, (histories calls x).cost) = 2 * (calls.length : ℚ) := by
  induction calls with
  | nil => simp [histories, Tree.cost]
  | cons p tail ih =>
    obtain ⟨u,v⟩ := p
    have d : u ≠ v := distinct (u,v) (by simp)
    have t := ih (fun p hp => distinct p (by simp [hp]))
    have step : ∀ x, (histories ((u,v)::tail) x).cost =
        if x = u ∨ x = v then 1 + ((histories tail u).cost +
                                     (histories tail v).cost)/2
        else (histories tail x).cost := by
      intro x
      by_cases h : x = u ∨ x = v <;> simp [histories,h,Tree.cost]
    simp_rw [step]
    rw [pair_sum (fun x => (histories tail x).cost) u v d 1,t]
    simp only [List.length_cons, Nat.cast_add_one]
    ring

/-- Each lost reachable pair decreases the right-hand side by one, in these units. -/
theorem reachability_bound (calls : List (α × α)) (distinct : ∀ p ∈ calls, p.1 ≠ p.2)
    (k : ℕ) :
    (2 * (calls.length:ℚ)) * 2^k ≤
      (Fintype.card α : ℚ) * (((k:ℚ)-1)*2^k) +
      ∑ x, ((histories calls x).outcomes.length:ℚ) := by
  calc
    _ = ∑ x, (histories calls x).cost * 2^k := by rw [← Finset.sum_mul, cost_sum calls distinct]
    _ ≤ ∑ x, (((k:ℚ)-1)*2^k + (histories calls x).outcomes.length) :=
      Finset.sum_le_sum (fun x _ => (Tree.slot_bound _ k).1)
    _ = _ := by simp [Finset.sum_add_distrib]

/-- The edge bound for schedules in which no source has two trajectories to a destination. -/
theorem schedule_bound (calls : List (α × α)) (distinct : ∀ p ∈ calls, p.1 ≠ p.2)
    (unique : ∀ x, (histories calls x).outcomes.Nodup) (k : ℕ) :
    (2 * (calls.length:ℚ)) * 2^k ≤
      (Fintype.card α : ℚ) * (((k:ℚ)-1)*2^k + Fintype.card α) := by
  calc
    _ = ∑ x, (histories calls x).cost * 2^k := by rw [← Finset.sum_mul, cost_sum calls distinct]
    _ ≤ ∑ _ : α, (((k:ℚ)-1)*2^k + Fintype.card α) := by
      apply Finset.sum_le_sum
      intro x _
      have lengthBound : ((histories calls x).outcomes.length:ℚ) ≤ Fintype.card α := by
        exact_mod_cast (unique x).length_le_card
      exact ((Tree.slot_bound _ k).1).trans (by linarith)
    _ = _ := by simp; ring

/-- Exact equality requires every source to reach everyone with the two consecutive depths. -/
theorem schedule_equality (calls : List (α × α)) (distinct : ∀ p ∈ calls, p.1 ≠ p.2)
    (unique : ∀ x, (histories calls x).outcomes.Nodup) (k : ℕ) :
    (2 * (calls.length:ℚ)) * 2^k =
      (Fintype.card α : ℚ) * (((k:ℚ)-1)*2^k + Fintype.card α) ↔
    ∀ x, (histories calls x).Balanced k ∧
      (histories calls x).outcomes.length = Fintype.card α := by
  let b : ℚ := ((k:ℚ)-1)*2^k
  have count (x : α) : ((histories calls x).outcomes.length:ℚ) ≤ Fintype.card α := by
    exact_mod_cast (unique x).length_le_card
  have per (x : α) : (histories calls x).cost * 2^k ≤ b + Fintype.card α :=
    ((Tree.slot_bound _ k).1).trans (by dsimp [b]; linarith [count x])
  change (2 * (calls.length:ℚ)) * 2^k = (Fintype.card α : ℚ) * (b + Fintype.card α) ↔ _
  rw [←cost_sum calls distinct, Finset.sum_mul]
  have rhs : (Fintype.card α : ℚ) * (b + Fintype.card α) = ∑ _ : α, (b + Fintype.card α) := by
    simp; ring
  rw [rhs,Finset.sum_eq_sum_iff_of_le (fun i _ => per i)]
  simp only [Finset.mem_univ,true_implies]
  apply forall_congr'
  intro x
  obtain ⟨bound,eqv⟩ := Tree.slot_bound (histories calls x) k
  change _ ≤ b + _ at bound
  change (_ = b + _ ↔ _) at eqv
  constructor
  · intro eq
    have size : ((histories calls x).outcomes.length:ℚ) = Fintype.card α := by linarith [count x]
    exact ⟨eqv.1 (by linarith),by exact_mod_cast size⟩
  · rintro ⟨h,size⟩
    simpa [size] using eqv.2 h

end Schedule

#print axioms Tree.slot_bound
#print axioms cost_sum
#print axioms reachability_bound
#print axioms schedule_bound
#print axioms schedule_equality

end DyadicGossip
