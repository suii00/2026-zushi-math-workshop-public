import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace SunRepair
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Every Hamiltonian prime circle on 1,...,n gives these degree-two neighborhoods. -/
structure PrimeGraph (n : Nat) where
  nb : Nat → Finset Nat
  degree : ∀ x, 0 < x → x ≤ n → (nb x).card = 2
  bounded : ∀ x y, y ∈ nb x → y ≤ n
  prime : ∀ x y, y ∈ nb x → Nat.Prime (x*y-1)
  symm : ∀ x y, y ∈ nb x → x ∈ nb y

private theorem neighbors73 : ∀ y : Fin 80, Nat.Prime (73*y.val-1) →
    y.val=14 ∨ y.val=20 ∨ y.val=66 ∨ y.val=78 := by decide +kernel

private theorem full_pair {s : Finset Nat} {x y : Nat} (hc : s.card=2) (h : x ≠ y)
    (hx : x∈s) (hy : y∈s) : s = {x,y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzy
    · exact hx
    · have e := Finset.mem_singleton.mp hzy
      exact e ▸ hy
  · simp [hc,h]

private theorem restrict_neighbors {n : Nat} (g : PrimeGraph n) (hn : n ≤ 79)
    {y : Nat} (hy : y ∈ g.nb 73) : y=14 ∨ y=20 ∨ y=66 ∨ y=78 :=
  neighbors73 ⟨y,by have := g.bounded 73 y hy; omega⟩ (g.prime 73 y hy)

/-- If the two fixed edges at 14 and 66 are preserved, only 20 is free at 73. -/
theorem blocked_through77 {n : Nat} (lo : 75 ≤ n) (hi : n ≤ 77) (g : PrimeGraph n)
    (h1 : 75 ∈ g.nb 14) (h2 : 7 ∈ g.nb 14) (h3 : 37 ∈ g.nb 66) (h4 : 67 ∈ g.nb 66) : False := by
  have h14 := full_pair (g.degree 14 (by decide) (by omega)) (by decide : 75 ≠ 7) h1 h2
  have h66 := full_pair (g.degree 66 (by decide) (by omega)) (by decide : 37 ≠ 67) h3 h4
  have narrow : g.nb 73 ⊆ {20} := by
    intro y hy
    rcases restrict_neighbors g (by omega) hy with rfl | rfl | rfl | rfl
    · have := g.symm 73 14 hy; simp [h14] at this
    · simp
    · have := g.symm 73 66 hy; simp [h66] at this
    · have := g.bounded 73 78 hy; omega
  have impossible := Finset.card_le_card narrow
  rw [g.degree 73 (by decide) (by omega)] at impossible
  simp at impossible

/-- At 79 the extra option 78 is insufficient when the edges at 20 are also fixed. -/
theorem blocked79 (g : PrimeGraph 79)
    (h1 : 75 ∈ g.nb 14) (h2 : 7 ∈ g.nb 14) (h3 : 37 ∈ g.nb 66) (h4 : 67 ∈ g.nb 66)
    (h5 : 79 ∈ g.nb 20) (h6 : 25 ∈ g.nb 20) : False := by
  have h14 := full_pair (g.degree 14 (by decide) (by decide)) (by decide : 75 ≠ 7) h1 h2
  have h66 := full_pair (g.degree 66 (by decide) (by decide)) (by decide : 37 ≠ 67) h3 h4
  have h20 := full_pair (g.degree 20 (by decide) (by decide)) (by decide : 79 ≠ 25) h5 h6
  have narrow : g.nb 73 ⊆ {78} := by
    intro y hy
    rcases restrict_neighbors g (by decide) hy with rfl | rfl | rfl | rfl
    · have := g.symm 73 14 hy; simp [h14] at this
    · have := g.symm 73 20 hy; simp [h20] at this
    · have := g.symm 73 66 hy; simp [h66] at this
    · simp
  have impossible := Finset.card_le_card narrow
  rw [g.degree 73 (by decide) (by decide)] at impossible
  simp at impossible

#print axioms blocked_through77
#print axioms blocked79
end SunRepair
