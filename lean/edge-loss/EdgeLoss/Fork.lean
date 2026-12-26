module
public import EdgeLoss.Active

@[expose] public section

/-! An exchange at a terminal component in ForkThird.md. The existence
of the alternating paths and the score tables are separate inputs. -/

namespace EdgeLoss.Fork

open SimpleGraph Finset Delivery

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def together (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ T, Paired G T (matchNum G univ) ∧ x ∉ T ∧ y ∉ T

theorem separate {x y : V} (h : together G x y) : ¬G.Adj x y := by
  obtain ⟨T,p,hx,hy⟩ := h
  intro e
  have := (p.step e hx hy).le_match (subset_univ _)
  omega

/-- C is partitioned into arms and a singleton opposite the entrance.
If different arms can be uncovered simultaneously, a common neighbour
at the entrance prevents C from replacing S in an optimal target.
Thus some arm has an internal edge. -/
theorem arm_edge {ι : Type} (arm : V → ι) (H I S C U : Finset V)
    (inside : I ⊆ H) (part : S ⊆ I) (other : C ⊆ H) (outside : Disjoint I C)
    (eq : S.card = C.card) (marked : C ⊆ U)
    (mobile : ∀ v ∈ U, ∃ T, Paired G T (matchNum G univ) ∧ v ∉ T)
    (indep : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y)
    (closed : ∀ x ∈ I, ∀ y ∈ C, G.Adj x y → x ∈ S)
    (optimal : ∀ J ⊆ H, J.card = I.card → (∀ x ∈ J, ∀ y ∈ J, ¬G.Adj x y) →
      (J ∩ U).card ≤ (I ∩ U).card)
    (paths : ∀ x ∈ C, ∀ y ∈ C, arm x ≠ arm y → together G x y)
    {a b c : V} (ha : a ∈ S) (hb : b ∈ C) (hc : c ∈ C)
    (ab : G.Adj a b) (ac : G.Adj a c) (diff : arm b ≠ arm c) :
    ∃ x ∈ C, ∃ y ∈ C, arm x = arm y ∧ G.Adj x y := by
  have miss : a ∉ U := by
    intro mem
    obtain ⟨T,q,hb',hc'⟩ := paths b hb c hc diff
    obtain ⟨R,p,h⟩ := mobile a mem
    exact h (Active.common p q hb' hc' (fun e => diff (congrArg arm e)) ab ac)
  by_contra! bad
  have valid : ∀ x ∈ (I \ S) ∪ C, ∀ y ∈ (I \ S) ∪ C, ¬G.Adj x y := by
    intro x hx y hy e
    rcases mem_union.mp hx with xI | xC <;> rcases mem_union.mp hy with yI | yC
    · exact indep x (mem_sdiff.mp xI).1 y (mem_sdiff.mp yI).1 e
    · exact (mem_sdiff.mp xI).2 (closed x (mem_sdiff.mp xI).1 y yC e)
    · exact (mem_sdiff.mp yI).2 (closed y (mem_sdiff.mp yI).1 x xC e.symm)
    · by_cases h : arm x = arm y
      · exact bad x xC y yC h e
      · exact separate (paths x xC y yC h) e
  have dis : Disjoint (I \ S) C := outside.mono_left sdiff_subset
  have num : ((I \ S) ∪ C).card = I.card := by
    rw [card_union_of_disjoint dis,card_sdiff_of_subset part,← eq]
    have := card_le_card part
    omega
  have bound := optimal _ (union_subset (sdiff_subset.trans inside) other) num valid
  have small : (S ∩ U).card < C.card := by
    rw [← eq]
    apply card_lt_card
    exact ⟨inter_subset_left,fun h => miss (mem_inter.mp (h ha)).2⟩
  have contain : S ∩ U ⊆ I ∩ U := inter_subset_inter part Subset.rfl
  have split : ((I \ S) ∪ C) ∩ U = ((I ∩ U) \ (S ∩ U)) ∪ C := by
    ext v
    have h : v ∈ C → v ∈ U := fun hv => marked hv
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have finalDis : Disjoint ((I ∩ U) \ (S ∩ U)) C :=
    outside.mono_left (sdiff_subset.trans inter_subset_left)
  rw [split,card_union_of_disjoint finalDis,card_sdiff_of_subset contain] at bound
  omega

theorem ratio {α τ d : ℤ} (third : 3*d ≤ 2*α) (score : 6*d ≤ 4*τ) :
    3*d ≤ α+τ ∧ (3*d = α+τ → α = τ) := by omega

theorem finite {α τ D : ℤ} (third : 3*D ≤ 2*α) (score : 6*D+2 ≤ 4*τ) :
    3*D+1 ≤ α+τ ∧ (3*α ≥ 4*τ-4 → 2*D ≤ α) := by omega

end EdgeLoss.Fork
