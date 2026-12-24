import Std

namespace DomainAudit

def g (h : Nat) := if h < 7 then h else 7 + (h-7) % 8
def cv (u v : Nat) := g (min u v) + min 6 (u - min u v)

private theorem diag_coord (u v : Nat) (hu : 15 ≤ u) (hv : 15 ≤ v) :
    cv (u-8) (v-8) = cv u v := by
  unfold cv g
  grind <;> omega

private theorem shrink_high (u v : Nat) (h : v+7 ≤ u) :
    cv (u-1) v = cv u v ∧ cv v (u-1) = cv v u := by
  unfold cv
  grind <;> omega

def signature (u v : Nat) :=
  let here := fun (a b : Nat) => (cv a b, cv b a)
  (here u v, (if u=0 then none else some (here (u-1) v)),
             (if v=0 then none else some (here u (v-1))))

theorem shift (u v : Nat) (hu : 15 < u) (hv : 15 < v) :
    signature (u-8) (v-8) = signature u v := by
  unfold signature
  simp only [show u≠0 by omega, show v≠0 by omega, show u-8≠0 by omega,
             show v-8≠0 by omega, ite_false, Prod.mk.injEq, Option.some.injEq]
  have h1 : u-8-1 = u-1-8 := by omega
  have h2 : v-8-1 = v-1-8 := by omega
  rw [h1,h2]
  repeat' apply And.intro
  all_goals apply diag_coord <;> omega

theorem shrink (u v : Nat) (h : v+8 ≤ u) :
    signature (u-1) v = signature u v := by
  unfold signature
  simp only [show u-1≠0 by omega, show u≠0 by omega, ite_false,Prod.mk.injEq,Option.some.injEq]
  rcases shrink_high u v (by omega) with ⟨h0,h1⟩
  rcases shrink_high (u-1) v (by omega) with ⟨h2,h3⟩
  rcases shrink_high u (v-1) (by omega) with ⟨h4,h5⟩
  simp [h0,h1,h2,h3,h4,h5]

theorem shrink_right (u v : Nat) (h : u + 8 ≤ v) :
    signature u (v - 1) = signature u v := by
  unfold signature
  simp only [show v-1≠0 by omega, show v≠0 by omega, ite_false,
    Prod.mk.injEq, Option.some.injEq]
  rcases shrink_high v u (by omega) with ⟨h0,h1⟩
  rcases shrink_high (v-1) u (by omega) with ⟨h2,h3⟩
  rcases shrink_high v (u-1) (by omega) with ⟨h4,h5⟩
  simp [h0,h1,h2,h3,h4,h5]

/-- Matching signatures preserve the entire finite-list lookup for each side
    of the one-step label recurrence, including existence of the predecessor. -/
theorem finite_cover (u v : Nat) :
    ∃ x y : Nat, min x y ≤ 15 ∧ x ≤ y+7 ∧ y ≤ x+7 ∧
      signature u v = signature x y := by
  by_cases d : 15 < min u v
  · obtain ⟨x,y,hx,hy,hz,eq⟩ := finite_cover (u-8) (v-8)
    exact ⟨x,y,hx,hy,hz,(shift u v (by omega) (by omega)).symm.trans eq⟩
  by_cases l : v+8 ≤ u
  · obtain ⟨x,y,hx,hy,hz,eq⟩ := finite_cover (u-1) v
    exact ⟨x,y,hx,hy,hz,(shrink u v l).symm.trans eq⟩
  by_cases r : u+8 ≤ v
  · obtain ⟨x,y,hx,hy,hz,eq⟩ := finite_cover u (v-1)
    exact ⟨x,y,hx,hy,hz,(shrink_right u v r).symm.trans eq⟩
  exact ⟨u,v,by omega,by omega,by omega,rfl⟩
termination_by u + v
decreasing_by all_goals omega

#print axioms finite_cover
end DomainAudit
