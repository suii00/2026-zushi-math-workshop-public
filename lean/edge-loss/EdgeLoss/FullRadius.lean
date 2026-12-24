module

public import EdgeLoss.RandomSupply
public import EdgeLoss.Oscillation

@[expose] public section

/-!
# Delivery radius for a family of supply boards

The spare graph and port neighbours may vary with the length of the
arm. Maximality does not presume that reachability is monotone.
-/

namespace EdgeLoss.Delivery

open Finset Relation
open scoped Classical
noncomputable section

abbrev ArmFamily (n : ℕ) := ∀ r : ℕ, SimpleGraph (Vertex (Fin n) r)

variable {n r b m : ℕ}

/-- The port contributes three, an adjacent spare two, and each other spare one. -/
theorem value_full (H : SimpleGraph (Vertex (Fin n) r)) :
    value H (full r) = n + (neighbours H).card + 3 := by
  have h (i : Fin n) : price H (.inl i) =
      1 + if H.Adj (.inl i) (port (Fin n) r) then 1 else 0 := by
    by_cases hi : H.Adj (.inl i) (port (Fin n) r) <;> simp [price,raised,level,hi]
    rfl
  let : DecidableEq (Fin n) := fun _ _ => Classical.propDecidable _
  unfold value full neighbours
  rw [sum_insert (by simp),sum_map,show price H (.inr 0) = 3 by rfl,card_eq_sum_ones,sum_filter]
  simp only [Function.Embedding.inl_apply,h,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one]
  omega

/-- Largest reachable arm in the range allowed by the ordinary mass. -/
def fullRadius (H : ArmFamily n) : ℕ :=
  Nat.findGreatest (fun r => reaches (H r) (full r)) (radius n)

theorem fullRadius_spec (H : ArmFamily n) (hs : ∀ r, H r ≤ board (Fin n) r) :
    IsGreatest {r | reaches (H r) (full r)} (fullRadius H) := by
  have h : reaches (H 0) (full 0) :=
    ⟨_,.refl,by simp [full,target]⟩
  refine ⟨Nat.findGreatest_spec (P := fun r => reaches (H r) (full r)) (Nat.zero_le _) h,?_⟩
  intro r hr
  have hf := (necessary (hs r) hr).1
  rw [mass_full,Fintype.card_fin] at hf
  exact Nat.le_findGreatest (P := fun r => reaches (H r) (full r)) (le_radius.mpr hf) hr

/-- The two necessary tests hold at the maximum, and at least one
test with its supply margin fails at the next integer. -/
theorem fullRadius_bounds (H : ArmFamily n)
    (h : ∀ r, Supply (H r) b ∧ (neighbours (H r)).card = m) :
    Nat.fib (fullRadius H+3) ≤ n+2 ∧ Nat.fib (fullRadius H+4) ≤ n+m+3 ∧
    ¬ (Nat.fib (fullRadius H+4) + 3*b ≤ n+2 ∧ Nat.fib (fullRadius H+5) + 4*b ≤ n+m+3) := by
  have hmax := fullRadius_spec H (fun r => (h r).1.sub)
  have hn := necessary (h (fullRadius H)).1.sub hmax.1
  rw [mass_full,Fintype.card_fin,value_full,(h _).2] at hn
  refine ⟨hn.1,hn.2,fun hi => ?_⟩
  apply Nat.not_succ_le_self (fullRadius H)
  apply hmax.2
  apply sufficient (h _).1
  rw [mass_full,Fintype.card_fin,value_full,(h _).2]
  exact hi

theorem UniformSupply.arms {G : SimpleGraph (Fin n)}
    (hg : UniformSupply G b) (H : ArmFamily n)
    (he : ∀ r, (H r).comap Sum.inl = G)
    (hs : ∀ r, H r ≤ board (Fin n) r)
    (hp : ∀ r x y, 0 < level x → level y = level x + 1 → (H r).Adj x y)
    (hm : ∀ r, (neighbours (H r)).card = m) (hu : 2*b ≤ m) (r : ℕ) :
    Supply (H r) b ∧ (neighbours (H r)).card = m :=
  ⟨hg r (H r) (he r) (hs r) (hp r) (by rwa [hm r]),hm r⟩

/-- Attach the port to exactly U in a fixed spare graph. -/
def maskedArm (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : ArmFamily n :=
  fun r => {
    Adj := fun
      | .inl x, .inl y => G.Adj x y
      | .inl x, .inr j => x ∈ U ∧ j = 0
      | .inr j, .inl x => x ∈ U ∧ j = 0
      | .inr i, .inr j => (board (Fin n) r).Adj (.inr i) (.inr j)
    symm := by
      constructor
      rintro (x|i) (y|j) h
      · exact G.symm.symm _ _ h
      · exact h
      · exact h
      · exact (board (Fin n) r).symm.symm _ _ h
    loopless := by
      constructor
      rintro (x|i)
      · exact G.loopless.irrefl _
      · exact (board _ _).loopless.irrefl _ }

theorem masked_neighbours (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (r : ℕ) :
    neighbours (maskedArm G U r) = U := by
  ext x
  simp [neighbours,maskedArm,port]

theorem UniformSupply.masked {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    (hg : UniformSupply G b) (hu : 2*b ≤ U.card) (r : ℕ) :
    Supply (maskedArm G U r) b ∧ (neighbours (maskedArm G U r)).card = U.card := by
  refine ⟨hg r _ (by ext; rfl) ?_ ?_ (by rwa [masked_neighbours]), by rw [masked_neighbours]⟩
  · rintro (x|i) (y|j) e
    · exact ⟨fun h => G.ne_of_adj e (Sum.inl.inj h),by simp [level],by simp [level]⟩
    · change x ∈ U ∧ j = 0 at e
      simp [board,level,e.2]
    · change y ∈ U ∧ i = 0 at e
      simp [board,level,e.2]
    · exact e
  · rintro (x|i) (y|j) h he <;> simp [level] at h he
    exact ⟨by simp; omega,by simp [level]; omega,by simp [level,he]⟩

#print axioms UniformSupply.masked
#print axioms fullRadius_spec
#print axioms fullRadius_bounds

end
end EdgeLoss.Delivery
