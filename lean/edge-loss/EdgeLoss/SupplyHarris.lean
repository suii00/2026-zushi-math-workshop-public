module

public import Mathlib.Combinatorics.SetFamily.HarrisKleitman
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Conditional probabilities of conjunctions of fair bits

Choose a subset of a finite ground set uniformly. The event indexed by
a support is that it is contained in the chosen set. We bound its
probability conditional on none of an arbitrary list of earlier events.
In the graph application the chosen bits are *absent* edges.
-/

noncomputable section
namespace EdgeLoss.FairBits

open Finset

variable {ι κ : Type*} [DecidableEq ι]

/-- The probability that all bits of the support are present. -/
def mass (S : Finset ι) : ℝ := ((2 : ℝ) ^ S.card)⁻¹

/-- Sum of conditional probabilities given that all bits in S are present,
restricted to earlier events that use at least one of the same bits. -/
def overlap (S : Finset ι) (F : Finset κ) (B : κ → Finset ι) : ℝ :=
  ∑ t ∈ F with ¬ Disjoint (B t) S, mass (B t \ S)

variable [Fintype ι]

/-- Outcomes containing S. -/
def contains (S : Finset ι) : Finset (Finset ι) :=
  univ.filter fun X => S ⊆ X

/-- Outcomes on which none of the events indexed by F occurs. -/
def avoid (F : Finset κ) (B : κ → Finset ι) : Finset (Finset ι) :=
  univ.filter fun X => ∀ t ∈ F, ¬ B t ⊆ X

/-- The conditional probability, expressed as a ratio of counts. -/
def conditional (S : Finset ι) (F : Finset κ) (B : κ → Finset ι) : ℝ :=
  ((avoid F B ∩ contains S).card : ℝ) / (avoid F B).card

@[simp] lemma mem_contains {S X : Finset ι} : X ∈ contains S ↔ S ⊆ X := by
  simp [contains]

@[simp] lemma mem_avoid {F : Finset κ} {B : κ → Finset ι} {X : Finset ι} :
    X ∈ avoid F B ↔ ∀ t ∈ F, ¬ B t ⊆ X := by
  simp [avoid]

lemma avoid_pos {F : Finset κ} {B : κ → Finset ι}
    (h : ∀ t ∈ F, (B t).Nonempty) : 0 < (avoid F B).card := by
  refine card_pos.mpr ⟨∅, mem_avoid.mpr ?_⟩
  intro t ht hsub
  obtain ⟨i, hi⟩ := h t ht
  exact notMem_empty _ (hsub hi)

private lemma avoid_lower (F : Finset κ) (B : κ → Finset ι) :
    IsLowerSet (avoid F B : Set (Finset ι)) := by
  intro X Y hYX hX
  refine mem_avoid.mpr ?_
  intro t ht hsub
  exact mem_avoid.mp hX t ht (hsub.trans hYX)

private lemma contains_upper (S : Finset ι) :
    IsUpperSet (contains S : Set (Finset ι)) := by
  intro X Y hXY hX
  exact mem_contains.mpr ((mem_contains.mp hX).trans hXY)

private lemma card_contains (S : Finset ι) :
    (contains S).card * 2 ^ S.card ≤ 2 ^ Fintype.card ι := by
  have h : (contains S).card ≤ (univ \ S).powerset.card := by
    refine card_le_card_of_injOn (fun X => X \ S) ?_ ?_
    · intro X _
      exact mem_powerset.mpr (sdiff_subset_sdiff (subset_univ _) (Subset.rfl))
    · intro X hX Y hY eq
      have key := congrArg (fun U : Finset ι => U ∪ S) eq
      simpa only [sdiff_union_self_eq_union, union_eq_left.mpr (mem_contains.mp hX),
        union_eq_left.mpr (mem_contains.mp hY)] using key
  rw [card_powerset, card_sdiff_of_subset (subset_univ _), card_univ] at h
  exact (Nat.mul_le_mul_right _ h).trans_eq (by
    rw [← pow_add, Nat.sub_add_cancel (card_le_univ S)])

/-- Harris–Kleitman, with the uniform probability of a conjunction
written explicitly. -/
lemma count_upper (S : Finset ι) (F : Finset κ) (B : κ → Finset ι) :
    ((avoid F B ∩ contains S).card : ℝ) ≤ (avoid F B).card * mass S := by
  have hk := (avoid_lower F B).card_inter_le_finset (contains_upper S)
  have h : (avoid F B ∩ contains S).card * 2 ^ S.card ≤ (avoid F B).card := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 ^ Fintype.card ι by positivity)
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ hk).trans ?_
    rw [mul_assoc, mul_comm (2 ^ Fintype.card ι)]
    exact Nat.mul_le_mul_left _ (card_contains S)
  rw [mass, le_mul_inv_iff₀ (by positivity)]
  exact_mod_cast h

/-- Constraints using none of S are independent of the S bits.
For the lower bound, encode an outcome X by (X ∪ S, X ∩ S). -/
lemma count_disjoint (S : Finset ι) (F : Finset κ) (B : κ → Finset ι)
    (h : ∀ t ∈ F, Disjoint (B t) S) :
    ((avoid F B ∩ contains S).card : ℝ) = (avoid F B).card * mass S := by
  refine le_antisymm (count_upper S F B) ?_
  have hc : (avoid F B).card ≤ ((avoid F B ∩ contains S) ×ˢ S.powerset).card := by
    refine card_le_card_of_injOn (fun X => (X ∪ S, X ∩ S)) ?_ ?_
    · intro X hX
      refine mem_product.mpr ⟨mem_inter.mpr ⟨mem_avoid.mpr ?_,
        mem_contains.mpr subset_union_right⟩, mem_powerset.mpr inter_subset_right⟩
      intro t ht hsub
      refine mem_avoid.mp hX t ht ?_
      intro i hi
      exact (mem_union.mp (hsub hi)).resolve_right (disjoint_left.mp (h t ht) hi)
    · intro X _ Y _ he
      obtain ⟨hu, hi⟩ := Prod.mk.inj he
      ext i
      by_cases hmem : i ∈ S
      · simpa [hmem] using (show i ∈ X ∩ S ↔ i ∈ Y ∩ S from by rw [hi])
      · simpa [hmem] using (show i ∈ X ∪ S ↔ i ∈ Y ∪ S from by rw [hu])
  rw [card_product, card_powerset] at hc
  rw [mass, mul_inv_le_iff₀ (by positivity)]
  exact_mod_cast hc

omit [Fintype ι] in
lemma mass_union (S T : Finset ι) :
    mass (S ∪ T) = mass S * mass (T \ S) := by
  rw [← union_sdiff_self_eq_union, mass, card_union_of_disjoint disjoint_sdiff,
    pow_add, mul_inv, mass, mass]

/-- On ignoring the earlier events overlapping S, a lost outcome must
contain the support of at least one such event, in addition to S. -/
private lemma count_cover (S : Finset ι) (F : Finset κ) (B : κ → Finset ι) :
    let D := F.filter fun t => Disjoint (B t) S
    let N := F.filter fun t => ¬ Disjoint (B t) S
    (avoid D B ∩ contains S).card ≤ (avoid F B ∩ contains S).card +
      ∑ t ∈ N, (avoid D B ∩ contains (S ∪ B t)).card := by
  intro D N
  let pieces (t : κ) := avoid D B ∩ contains (S ∪ B t)
  have h : avoid D B ∩ contains S ⊆
      (avoid F B ∩ contains S) ∪ N.biUnion pieces := by
    intro X hX
    obtain ⟨hD, hS⟩ := mem_inter.mp hX
    by_cases hF : X ∈ avoid F B
    · exact mem_union_left _ (mem_inter.mpr ⟨hF, hS⟩)
    · rw [mem_avoid] at hF
      push Not at hF
      obtain ⟨t, ht, htX⟩ := hF
      have htN : t ∈ N := mem_filter.mpr ⟨ht, fun hd =>
        mem_avoid.mp hD t (mem_filter.mpr ⟨ht, hd⟩) htX⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨t, htN, mem_inter.mpr
        ⟨hD, mem_contains.mpr (union_subset (mem_contains.mp hS) htX)⟩⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

/-- The two conditional bounds for a finite family of prior conjunctions.
The family may include repetitions of a support, and need not be ordered by
size. Nonempty prior supports ensure a positive conditioning probability. -/
theorem conditional_bounds (S : Finset ι) (F : Finset κ) (B : κ → Finset ι)
    (h : ∀ t ∈ F, (B t).Nonempty) :
    (1 - overlap S F B) * mass S ≤ conditional S F B ∧
    conditional S F B ≤ mass S := by
  have pos : (0 : ℝ) < (avoid F B).card := by exact_mod_cast avoid_pos h
  unfold conditional
  refine ⟨(le_div_iff₀ pos).mpr ?_, (div_le_iff₀ pos).mpr ?_⟩
  · by_cases hδ : 1 ≤ overlap S F B
    · exact (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδ)
          (by unfold mass; positivity)) pos.le).trans (by positivity)
    let D := F.filter fun t => Disjoint (B t) S
    let N := F.filter fun t => ¬ Disjoint (B t) S
    have hD : ∀ t ∈ D, Disjoint (B t) S := fun _ ht => (mem_filter.mp ht).2
    have hFD : avoid F B ⊆ avoid D B :=
      fun _ hX => mem_avoid.mpr fun t ht => mem_avoid.mp hX t (mem_filter.mp ht).1
    have hsum : (∑ t ∈ N, ((avoid D B ∩ contains (S ∪ B t)).card : ℝ)) ≤
        ((avoid D B).card * mass S) * overlap S F B := by
      rw [overlap, mul_sum]
      refine sum_le_sum fun t _ => ?_
      rw [mul_assoc, ← mass_union]
      exact count_upper _ D B
    have hc : ((avoid D B ∩ contains S).card : ℝ) ≤
        ((avoid F B ∩ contains S).card : ℝ) +
        ∑ t ∈ N, ((avoid D B ∩ contains (S ∪ B t)).card : ℝ) := by
      exact_mod_cast count_cover S F B
    rw [count_disjoint S D B hD] at hc
    calc
      _ ≤ (1 - overlap S F B) * mass S * (avoid D B).card := by
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hFD))
          (mul_nonneg (sub_nonneg.mpr (le_of_not_ge hδ)) (by unfold mass; positivity))
      _ = (avoid D B).card * mass S - ((avoid D B).card * mass S) * overlap S F B := by
        rw [sub_mul, one_mul, sub_mul, mul_comm (mass S)]; congr 1; ac_rfl
      _ ≤ _ := sub_le_iff_le_add.mpr (hc.trans (add_le_add_right hsum _))
  · rw [mul_comm]
    exact count_upper S F B

section Ordered

variable [LinearOrder κ]

/-- Probability that the next group G also fails, conditional on the
failure of F. Taking F empty gives the unconditional probability. -/
def survival (F G : Finset κ) (B : κ → Finset ι) : ℝ :=
  ((avoid (F ∪ G) B).card : ℝ) / (avoid F B).card

private lemma survival_step (t : κ) (F G : Finset κ) (B : κ → Finset ι)
    (h : ∀ i ∈ F ∪ G, (B i).Nonempty) :
    survival F (insert t G) B =
      (1 - conditional (B t) (F ∪ G) B) * survival F G B := by
  let L := avoid (F ∪ G) B
  have hL : (0 : ℝ) < L.card := by exact_mod_cast avoid_pos h
  have he : avoid (F ∪ insert t G) B = L \ (L ∩ contains (B t)) := by
    rw [sdiff_inter_self_left]
    ext X
    simp only [L, mem_avoid, mem_sdiff, mem_contains, forall_mem_union, forall_mem_insert]
    exact ⟨fun hX => ⟨⟨hX.1, hX.2.2⟩, hX.2.1⟩,
      fun hX => ⟨hX.1.1, hX.2, hX.1.2⟩⟩
  unfold survival conditional
  rw [he, card_sdiff_of_subset inter_subset_left, Nat.cast_sub (card_le_card inter_subset_left),
    ← mul_div_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hL.ne']

/-- Finite product estimate, allowing an arbitrary earlier group F.
For each factor of the upper bound only earlier indices enter the error.
There is no disjointness or independence assumption on the supports. -/
theorem survival_bounds (F G : Finset κ) (B : κ → Finset ι)
    (h : ∀ t ∈ F ∪ G, (B t).Nonempty) :
    (∏ t ∈ G, (1 - mass (B t))) ≤ survival F G B ∧
    survival F G B ≤
      ∏ t ∈ G, (1 - (1 - overlap (B t) (F ∪ G.filter (· < t)) B) * mass (B t)) := by
  induction G using Finset.induction_on_max with
  | empty =>
    have hF : ∀ t ∈ F, (B t).Nonempty := by simpa using h
    have hpos : (0 : ℝ) < (avoid F B).card := by exact_mod_cast avoid_pos hF
    simp [survival, hpos.ne']
  | insert t G hlt ih =>
    have ht : t ∉ G := fun ht => (hlt t ht).false
    have hFG : ∀ i ∈ F ∪ G, (B i).Nonempty :=
      fun i hi => h i (union_subset_union_right (subset_insert t G) hi)
    obtain ⟨hl, hu⟩ := ih hFG
    obtain ⟨cl, cu⟩ := conditional_bounds (B t) (F ∪ G) B hFG
    have pm : ∀ i, 0 ≤ 1 - mass (B i) := by
      intro i
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    have pc : 0 ≤ 1 - conditional (B t) (F ∪ G) B :=
      (pm t).trans (sub_le_sub_left cu _)
    rw [survival_step t F G B hFG, prod_insert ht, prod_insert ht,
      filter_insert, ite_eq_right (lt_irrefl t), filter_true_of_mem hlt]
    constructor
    · exact (mul_le_mul_of_nonneg_left hl (pm t)).trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_left cu _) (by unfold survival; positivity))
    · refine (mul_le_mul (sub_le_sub_left cl 1) hu (by unfold survival; positivity)
        (pc.trans (sub_le_sub_left cl _))).trans_eq ?_
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [filter_insert, ite_eq_right (hlt i hi).not_gt]

end Ordered

section Pairs
variable {V : Type*}

/-- One independent fair bit for each potential edge of a simple graph. -/
abbrev EdgeBit (V : Type*) := {e : Finset V // e.card = 2}

/-- All edges internal to the vertex set S. -/
def pairs (S : Finset V) : Finset (EdgeBit V) :=
  (S.powersetCard 2).subtype fun e => e.card = 2

@[simp] lemma mem_pairs {e : EdgeBit V} {S : Finset V} :
    e ∈ pairs S ↔ e.val ⊆ S := by
  rw [pairs, mem_subtype, mem_powersetCard, and_iff_left e.property]

@[simp] lemma card_pairs (S : Finset V) : (pairs S).card = S.card.choose 2 := by
  rw [pairs, card_subtype, filter_true_of_mem, card_powersetCard]
  exact fun _ he => (mem_powersetCard.mp he).2

variable [DecidableEq V]

lemma pairs_inter (T S : Finset V) : pairs T ∩ pairs S = pairs (T ∩ S) := by
  ext e
  simp only [mem_inter, mem_pairs, subset_inter_iff]

lemma pairs_overlap (T S : Finset V) :
    ¬ Disjoint (pairs T) (pairs S) ↔ 2 ≤ (T ∩ S).card := by
  rw [disjoint_iff_inter_eq_empty, pairs_inter, ← card_eq_zero, card_pairs,
    Nat.choose_eq_zero_iff, not_lt]

lemma graph_overlap (S : Finset V) (F : Finset (Finset V)) :
    overlap (pairs S) F pairs =
      ∑ T ∈ F with 2 ≤ (T ∩ S).card,
        ((2 : ℝ) ^ (T.card.choose 2 - (T ∩ S).card.choose 2))⁻¹ := by
  simp only [overlap, mass, pairs_overlap, card_sdiff, pairs_inter, card_pairs, inter_comm S]

/-- A missing edge is a selected bit. Thus the event for S says that S
is independent. The conditioning event says that every earlier candidate
contains at least one edge. This is the finite inequality in (*). -/
theorem independent_set_bounds [Fintype V] (S : Finset V) (F : Finset (Finset V))
    (hF : ∀ T ∈ F, 2 ≤ T.card) :
    let δ := ∑ T ∈ F with 2 ≤ (T ∩ S).card,
      ((2 : ℝ) ^ (T.card.choose 2 - (T ∩ S).card.choose 2))⁻¹
    let p := ((2 : ℝ) ^ S.card.choose 2)⁻¹
    (1 - δ) * p ≤ conditional (pairs S) F pairs ∧
      conditional (pairs S) F pairs ≤ p := by
  have hp : ∀ T ∈ F, (pairs T).Nonempty := by
    intro T hT
    rw [← card_pos, card_pairs]
    exact Nat.choose_pos (hF T hT)
  have hb := conditional_bounds (pairs S) F pairs hp
  rw [graph_overlap, mass, card_pairs] at hb
  exact hb

end Pairs

end EdgeLoss.FairBits

#print axioms EdgeLoss.FairBits.conditional_bounds
#print axioms EdgeLoss.FairBits.independent_set_bounds
#print axioms EdgeLoss.FairBits.survival_bounds
