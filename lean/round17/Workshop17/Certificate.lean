import Workshop17.Data
import Workshop17.Reflection

/-! All 49 ordered rows, six windows each. The zero check is performed in
both directions. Each subproof is evaluated by the Lean kernel. -/

namespace Workshop17.Zeckendorf

def line (a b : Nat) : Bool :=
  decide (initial a b ≤ 35) && rowOK dataTable active position a b

private theorem seven {p : Nat → Prop}
    (p0 : p 0) (p1 : p 1) (p2 : p 2) (p3 : p 3) (p4 : p 4) (p5 : p 5) (p6 : p 6) :
    ∀ a, a ≤ 6 → p a := by
  intro a ha
  have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem ok00 : line 0 0 = true := by decide +kernel
private theorem ok01 : line 0 1 = true := by decide +kernel
private theorem ok02 : line 0 2 = true := by decide +kernel
private theorem ok03 : line 0 3 = true := by decide +kernel
private theorem ok04 : line 0 4 = true := by decide +kernel
private theorem ok05 : line 0 5 = true := by decide +kernel
private theorem ok06 : line 0 6 = true := by decide +kernel
private theorem all0 : ∀ b, b ≤ 6 → line 0 b = true :=
  seven (p := fun b => line 0 b = true) ok00 ok01 ok02 ok03 ok04 ok05 ok06

private theorem ok10 : line 1 0 = true := by decide +kernel
private theorem ok11 : line 1 1 = true := by decide +kernel
private theorem ok12 : line 1 2 = true := by decide +kernel
private theorem ok13 : line 1 3 = true := by decide +kernel
private theorem ok14 : line 1 4 = true := by decide +kernel
private theorem ok15 : line 1 5 = true := by decide +kernel
private theorem ok16 : line 1 6 = true := by decide +kernel
private theorem all1 : ∀ b, b ≤ 6 → line 1 b = true :=
  seven (p := fun b => line 1 b = true) ok10 ok11 ok12 ok13 ok14 ok15 ok16

private theorem ok20 : line 2 0 = true := by decide +kernel
private theorem ok21 : line 2 1 = true := by decide +kernel
private theorem ok22 : line 2 2 = true := by decide +kernel
private theorem ok23 : line 2 3 = true := by decide +kernel
private theorem ok24 : line 2 4 = true := by decide +kernel
private theorem ok25 : line 2 5 = true := by decide +kernel
private theorem ok26 : line 2 6 = true := by decide +kernel
private theorem all2 : ∀ b, b ≤ 6 → line 2 b = true :=
  seven (p := fun b => line 2 b = true) ok20 ok21 ok22 ok23 ok24 ok25 ok26

private theorem ok30 : line 3 0 = true := by decide +kernel
private theorem ok31 : line 3 1 = true := by decide +kernel
private theorem ok32 : line 3 2 = true := by decide +kernel
private theorem ok33 : line 3 3 = true := by decide +kernel
private theorem ok34 : line 3 4 = true := by decide +kernel
private theorem ok35 : line 3 5 = true := by decide +kernel
private theorem ok36 : line 3 6 = true := by decide +kernel
private theorem all3 : ∀ b, b ≤ 6 → line 3 b = true :=
  seven (p := fun b => line 3 b = true) ok30 ok31 ok32 ok33 ok34 ok35 ok36

private theorem ok40 : line 4 0 = true := by decide +kernel
private theorem ok41 : line 4 1 = true := by decide +kernel
private theorem ok42 : line 4 2 = true := by decide +kernel
private theorem ok43 : line 4 3 = true := by decide +kernel
private theorem ok44 : line 4 4 = true := by decide +kernel
private theorem ok45 : line 4 5 = true := by decide +kernel
private theorem ok46 : line 4 6 = true := by decide +kernel
private theorem all4 : ∀ b, b ≤ 6 → line 4 b = true :=
  seven (p := fun b => line 4 b = true) ok40 ok41 ok42 ok43 ok44 ok45 ok46

private theorem ok50 : line 5 0 = true := by decide +kernel
private theorem ok51 : line 5 1 = true := by decide +kernel
private theorem ok52 : line 5 2 = true := by decide +kernel
private theorem ok53 : line 5 3 = true := by decide +kernel
private theorem ok54 : line 5 4 = true := by decide +kernel
private theorem ok55 : line 5 5 = true := by decide +kernel
private theorem ok56 : line 5 6 = true := by decide +kernel
private theorem all5 : ∀ b, b ≤ 6 → line 5 b = true :=
  seven (p := fun b => line 5 b = true) ok50 ok51 ok52 ok53 ok54 ok55 ok56

private theorem ok60 : line 6 0 = true := by decide +kernel
private theorem ok61 : line 6 1 = true := by decide +kernel
private theorem ok62 : line 6 2 = true := by decide +kernel
private theorem ok63 : line 6 3 = true := by decide +kernel
private theorem ok64 : line 6 4 = true := by decide +kernel
private theorem ok65 : line 6 5 = true := by decide +kernel
private theorem ok66 : line 6 6 = true := by decide +kernel
private theorem all6 : ∀ b, b ≤ 6 → line 6 b = true :=
  seven (p := fun b => line 6 b = true) ok60 ok61 ok62 ok63 ok64 ok65 ok66

theorem verified : Certificate dataTable active position := by
  have full : ∀ a, a ≤ 6 → ∀ b, b ≤ 6 → line a b = true :=
    seven (p := fun a => ∀ b, b ≤ 6 → line a b = true)
      all0 all1 all2 all3 all4 all5 all6
  simp only [line,Bool.and_eq_true,decide_eq_true_eq] at full
  constructor
  · intro a b ha hb
    exact layout_ok _ _ _ (full a ha b hb).1
  · intro a b ha hb t u hu
    obtain ⟨l,hw⟩ := left_exists t
    exact (of_row (full a ha b hb).2 l t hw u hu).1
  · intro a b ha hb l t hw u hu
    exact (of_row (full a ha b hb).2 l t hw u hu).2

#print axioms verified
end Workshop17.Zeckendorf
