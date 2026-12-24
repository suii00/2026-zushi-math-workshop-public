module

public import Mathlib

@[expose] public section

/-!
# Sharp consequences of the diameter-four formula

The input here is the numerical formula of Beeler and Walvoort,
Theorem 4.1. This file verifies its consequences, not the play theorem.
There are k nontrivial arms, w of them with exactly one leaf, s leaves
on the arms altogether, and c leaves attached directly to the centre.
-/

namespace EdgeLoss.DiameterFour

structure Data where
  k : ℕ
  c : ℕ
  w : ℕ
  s : ℕ
  arms : 2 ≤ k
  thin : w ≤ k
  leaves : 2*k ≤ s+w
  allThin : w = k → s = k

def alpha (d : Data) := d.s + d.c + if d.c = 0 then 1 else 0

def score (d : Data) :=
  d.s + d.c -
    if d.w = 0 then
      if d.c = 0 then d.k / 3 else (d.k+1) / 3
    else (d.k+1-2*min d.w (d.k/2)) / 3

def lower (a : ℕ) := a - 1 - (a-1)/6

theorem sharp (d : Data) :
    3 ≤ alpha d ∧ lower (alpha d) ≤ score d ∧ 5*alpha d ≤ 6*score d+5 ∧
    (5*alpha d = 6*score d+5 ↔ d.c = 0 ∧ d.w = 0 ∧ d.s = 2*d.k ∧ d.k%3 = 0) := by
  obtain ⟨k,c,w,s,hk,hw,hs,ha⟩ := d
  simp only [lower, alpha, score]
  split_ifs <;> omega

theorem ratios (d : Data) :
    2 * alpha d ≤ 3 * score d ∧
    (2 * alpha d = 3 * score d ↔ d.k = 2 ∧ d.c = 0 ∧ d.w = 2 ∧ d.s = 2) ∧
    (¬ (d.k = 2 ∧ d.c = 0 ∧ d.w = 2 ∧ d.s = 2) → 5 * alpha d ≤ 7 * score d) ∧
    (5 * alpha d = 7 * score d ↔ d.k = 3 ∧ d.c = 0 ∧ d.w = 0 ∧ d.s = 6) := by
  have h := sharp d
  obtain ⟨k,c,w,s,hk,hw,hs,ha⟩ := d
  simp only [lower, alpha, score] at *
  split_ifs at * <;> omega

/-- Each possible independence number has feasible parameters attaining
the bound. In the last case the excess s - 2k goes on any one arm. -/
theorem attained (a : ℕ) (ha : 3 ≤ a) :
    ∃ d : Data, alpha d = a ∧ score d = lower a := by
  by_cases h : a ≤ 4
  · refine ⟨⟨2,0,5-a,a-1,by decide,by omega,by omega,by omega⟩, ?_⟩
    simp only [lower, alpha, score]
    split_ifs <;> omega
  by_cases h' : a ≤ 6
  · refine ⟨⟨2,0,0,a-1,by decide,by decide,by omega,by omega⟩, ?_⟩
    simp only [lower, alpha, score]
    split_ifs <;> omega
  refine ⟨⟨3*((a-1)/6),0,0,a-1,by omega,by omega,by omega,by omega⟩, ?_⟩
  simp only [lower, alpha, score]
  split_ifs <;> omega

/-- Every multiple of three arms gives a strict counterexample. -/
theorem multiples (t : ℕ) (ht : 1 ≤ t) :
    ∃ d : Data, alpha d = 6*t+1 ∧ score d = 5*t ∧ 6*score d < 5*alpha d := by
  refine ⟨⟨3*t,0,0,6*t,by omega,by omega,by omega,by omega⟩, ?_⟩
  simp only [alpha,score]
  split_ifs <;> omega

#print axioms sharp
#print axioms ratios
#print axioms attained
#print axioms multiples
end EdgeLoss.DiameterFour
