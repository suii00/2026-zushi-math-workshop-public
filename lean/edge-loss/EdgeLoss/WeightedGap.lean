module
public import EdgeLoss.MatchedLeaves

@[expose] public section

/-! Minimizing the depths of covered targets, and the numerical consequences
of the weighted two-play certificate. The tree construction, local records
and projection of plays onto copies are inputs to the argument. -/

namespace EdgeLoss.WeightedGap

open Finset
open scoped Classical

/-- If a free target could replace a matched target farther down the tree,
the assignment was not minimal. Only admissible edges are considered. -/
theorem descend {C I : Type} [Fintype C] [Fintype I]
    (allowed : C → I → Prop) (depth : I → ℕ)
    (start : C → I) (inj : Function.Injective start) (ok : ∀ c, allowed c (start c)) :
    ∃ f : C → I, Function.Injective f ∧ (∀ c, allowed c (f c)) ∧
      ∀ x, (∀ i, f i ≠ x) → ∀ c, allowed c x → depth (f c) ≤ depth x := by
  classical
  let maps := univ.filter (fun f : C → I => Function.Injective f ∧ ∀ c, allowed c (f c))
  have hs : start ∈ maps := mem_filter.mpr ⟨mem_univ _,inj,ok⟩
  obtain ⟨f,hf,least⟩ := exists_min_image maps (fun f => ∑ i, depth (f i)) ⟨start,hs⟩
  obtain ⟨hf₁,hf₂⟩ := (mem_filter.mp hf).2
  refine ⟨f,hf₁,hf₂,?_⟩
  intro x free c allowed_c
  let g := Function.update f c x
  have hg : g ∈ maps := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro i j h
      by_cases hi : i = c <;> by_cases hj : j = c
      · exact hi.trans hj.symm
      · subst i
        exact False.elim (free j (by simpa [g,hj] using h.symm))
      · subst j
        exact False.elim (free i (by simpa [g,hi] using h))
      · exact hf₁ (by simpa [g,hi,hj] using h)
    · intro i
      by_cases hi : i = c
      · simpa [g,hi] using allowed_c
      · simpa [g,hi] using hf₂ i
  have same : ∑ i ∈ univ.erase c, depth (f i) = ∑ i ∈ univ.erase c, depth (g i) := by
    apply sum_congr rfl
    intro i h
    simp [g,(mem_erase.mp h).1]
  have h := least g hg
  rw [← add_sum_erase univ (fun i => depth (f i)) (mem_univ c),
      ← add_sum_erase univ (fun i => depth (g i)) (mem_univ c),same] at h
  simpa [g] using h

theorem finite {n α τ D : ℤ} (size : n = α+τ) (many : 2 ≤ n) (pos : 1 ≤ τ)
    (third : 3*D ≤ 2*α)
    (cases : (2*D ≤ α ∧ 9*D ≤ 5*τ+3) ∨ 4*D+4 ≤ 3*τ) :
    4*D+1 ≤ 3*τ ∧ 17*D+7 ≤ 6*n ∧ (17*D+7 = 6*n → n = 4 ∧ D = 1) := by
  by_cases h : τ = 1
  · omega
  by_cases i : τ = 2 <;> omega

theorem half {τ α F : ℤ} (weighted : 4*F ≥ 4*α-3*τ+4)
    (density : 2*α ≥ 3*τ-5) : 2*F ≥ α := by omega

/-- The finite number of copies used in the projection argument suffices. -/
theorem copies {n α m p F : ℤ} (size : 0 < n) (count : p = 4*n+3)
    (limit : m ≤ n) (project : (p-1)*m ≤ p*n-F)
    (weighted : 4*p*α-3*p*(n-α)-2 ≤ 4*F) (third : 3*(m+α-n) ≤ 2*α) :
    4*(m+α-n) ≤ 3*(n-α) ∧ 17*(m+α-n) ≤ 6*n := by
  have h : p * (4*(m+α-n)-3*(n-α)) ≤ 4*m+2 := by
    linarith only [project,weighted]
  have key : 4*(m+α-n) ≤ 3*(n-α) := by
    by_contra! bad
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 4*(m+α-n)-3*(n-α) by omega)
      (show 0 ≤ p by omega)
    omega
  omega

end EdgeLoss.WeightedGap
