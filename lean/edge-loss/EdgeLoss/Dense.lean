module

public import EdgeLoss.Geometry
public import EdgeLoss.Terminal
public import EdgeLoss.Clearance
public import EdgeLoss.Probability

@[expose] public section

/-!
# Crossing edges and degrees after a deletion

The exceptional cut uses subsets of size ⌊n/50000⌋. The larger threshold
b = ⌊n/10000⌋ leaves room to discard both ends of a deleted edge and
to choose disjoint subsets even when the input sets overlap.
-/

namespace EdgeLoss
open SimpleGraph Finset Filter Real
open scoped Classical goldenRatio

variable {n : ℕ} {G : SimpleGraph (Fin n)}

private theorem discard (A B : Finset (Fin n)) : A.card ≤ (A \ B).card + B.card := by
  have h := card_sdiff_add_card_inter A B
  have u : (A ∩ B).card ≤ B.card := card_le_card inter_subset_right
  omega

private theorem pair_card (x y : Fin n) : ({x, y} : Finset (Fin n)).card ≤ 2 := by
  simpa using card_insert_le x ({y} : Finset (Fin n))

/-- The two large sets may coincide. Remove both endpoints from the
first set, then keep the smaller second set disjoint from the first. -/
theorem dense_cut (hn : 60000 ≤ n) (hg : ¬ EmptyCut G) (e : Sym2 (Fin n))
    (A B : Finset (Fin n)) (ha : n / 100 / 100 ≤ A.card) (hb : n / 100 / 100 ≤ B.card) :
    ∃ x ∈ A, ∃ y ∈ B, (G.deleteEdges {e}).Adj x y := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h₁ : n / 50000 ≤ (A \ {x, y}).card := by
      have := discard A {x, y}
      have := pair_card x y
      omega
    obtain ⟨U, hu, hU⟩ := exists_subset_card_eq h₁
    have h₂ : n / 50000 ≤ (B \ U).card := by
      have := discard B U
      omega
    obtain ⟨V, hv, hV⟩ := exists_subset_card_eq h₂
    have hd : Disjoint U V := disjoint_left.mpr fun _ h₁ h₂ =>
      (mem_sdiff.mp (hv h₂)).2 h₁
    by_contra h
    refine hg ⟨U, V, hU, hV, hd, ?_⟩
    intro u h₁ v h₂ huv
    obtain ⟨ua, une⟩ := mem_sdiff.mp (hu h₁)
    have vb := (mem_sdiff.mp (hv h₂)).1
    refine h ⟨u, ua, v, vb, deleteEdges_adj.mpr ⟨huv, ?_⟩⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    simp only [mem_insert, mem_singleton] at une
    tauto

/-- Fix the adjacency predicate before specializing the graph to a deletion. -/
noncomputable abbrev interiorNeighbors (H : SimpleGraph (Fin n)) (T : Finset (Fin n)) (v : Fin n) :=
  Tᶜ.filter (H.Adj v)

private theorem mem_interior {H : SimpleGraph (Fin n)} {T : Finset (Fin n)} {v u : Fin n}
    (hn : u ∉ T) (he : H.Adj v u) : u ∈ interiorNeighbors H T v :=
  mem_filter.mpr ⟨mem_compl.mpr hn, he⟩

/-- The exterior and the endpoints of the deleted edge cover all
neighbours that need not remain in the core. -/
theorem dense_degree (hn : 60000 ≤ n) (e : Sym2 (Fin n))
    (ht : (low G).card ≤ n / 100 / 100) (v : Fin n) (hv : v ∉ low G) :
    60 * (n / 100 / 100) ≤ (interiorNeighbors (G.deleteEdges {e}) (low G) v).card := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    let S := interiorNeighbors (G.deleteEdges {s(x,y)}) (low G) v
    have hdeg : n / 100 < (G.neighborSet v).ncard :=
      lt_of_not_ge fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hsub : G.neighborSet v ⊆ (↑(S ∪ (low G ∪ {x,y})) : Set (Fin n)) := by
      intro u hu
      by_cases h : u ∈ low G ∪ ({x,y} : Finset (Fin n))
      · exact mem_union_right _ h
      simp only [mem_union, mem_insert, mem_singleton, not_or] at h
      refine mem_union_left _ (mem_interior h.1 (deleteEdges_adj.mpr ⟨hu, ?_⟩))
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      tauto
    have hcard := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset] at hcard
    have h₁ := card_union_le S (low G ∪ {x,y})
    have h₂ := card_union_le (low G) {x,y}
    have h₃ := pair_card x y
    change 60 * (n / 100 / 100) ≤ S.card
    omega

private theorem delete_diagonal (G : SimpleGraph (Fin n)) (v : Fin n) :
    G.deleteEdges {s(v, v)} = G := by
  ext x y
  rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact h.ne rfl

theorem core_low (q : Core n) : low q.val = ∅ := by
  ext x
  simp only [low, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  exact (q.property.2 x).not_ge

/-- A walk of length three through the neighbourhoods connects any two vertices. -/
theorem core_connected (hn : 60000 ≤ n) (q : Core n) : q.val.Connected := by
  let v : Fin n := ⟨0, by omega⟩
  let : Nonempty (Fin n) := ⟨v⟩
  have h := dense_degree (G := q.val) hn s(v, v) (by simp [core_low])
  rw [delete_diagonal, core_low] at h
  have hc := dense_cut hn q.property.1 s(v, v)
  rw [delete_diagonal] at hc
  constructor
  intro x y
  obtain ⟨u, hu, w, hw, huw⟩ :=
    hc _ _ ((show n / 100 / 100 ≤ 60 * (n / 100 / 100) by omega).trans
      (h x (notMem_empty _))) (le_trans (by omega) (h y (notMem_empty _)))
  exact ((mem_filter.mp hu).2.reachable.trans huw.reachable).trans
    (mem_filter.mp hw).2.symm.reachable

private theorem exterior_small :
    ∀ᶠ n : ℕ in atTop, 2 * L n ≤ ((n / 100 / 100 : ℕ) : ℝ) := by
  have small := (isLittleO_logb_id_atTop (b := φ)).def
    (show (0 : ℝ) < 1 / 40000 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually small,
    eventually_ge_atTop 60000] with n hlog hn
  rw [id_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hlog
  have hfloor : (n : ℝ) ≤ 20000 * ((n / 100 / 100 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 20000 * (n / 100 / 100) by omega)
  unfold L
  linarith [le_abs_self (logb φ n)]

theorem typical_core :
    ∀ᶠ n : ℕ in atTop, ∀ q : Core n, q.val.Connected ∧ F q.val = q.val.indepNum := by
  filter_upwards [eventually_ge_atTop 60000] with n hn
  intro q
  let v : Fin n := ⟨0, by omega⟩
  have hd := dense_degree (G := q.val) hn s(v, v) (by simp [core_low])
  have hcut := dense_cut hn q.property.1 s(v, v)
  rw [delete_diagonal, core_low] at hd
  rw [delete_diagonal] at hcut
  have hc := core_connected hn q
  refine ⟨hc, clearance (by omega) (by simp; omega) hc hd hcut ?_⟩
  simpa using (show (6 : ℝ) ≤ ((n / 100 / 100 : ℕ) : ℝ) by
    exact_mod_cast (show 6 ≤ n / 100 / 100 by omega))

/-- A strict defect on a connected deletion forces the cost to exceed
the available budget whenever the exterior is small enough. -/
theorem defect_cost :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)),
      ¬ EmptyCut G → (G.deleteEdges {e}).Connected →
      F (G.deleteEdges {e}) < (G.deleteEdges {e}).indepNum →
      ((low G).card : ℝ) ≤ 2 * L n →
      ((n / 100 / 100 : ℕ) : ℝ) < 6 + 5 * (∑ v ∈ low G, φ ^ depth (G.deleteEdges {e}) (low G) v) := by
  filter_upwards [exterior_small, eventually_ge_atTop 60000] with n hs hn
  intro G e hbad hc hd hl
  have ht : (low G).card ≤ n / 100 / 100 := by exact_mod_cast hl.trans hs
  by_contra! hbudget
  exact hd.ne (clearance (by omega) (by omega) hc (dense_degree hn e ht)
    (dense_cut hn hbad e) hbudget)

/-- The description in the upper count covers every positive loss. -/
theorem loss_thin {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), Loss k G → EmptyCut G ∨ Thin offset G := by
  filter_upwards [geometric, defect_cost] with n hg hcost
  intro G h
  by_cases hbad : EmptyCut G
  · exact Or.inl hbad
  obtain ⟨e, _, hc, hd⟩ := loss_forces_defect hk h
  exact Or.inr (hg G e hc (hcost G e hbad hc hd))

#print axioms dense_cut
#print axioms dense_degree
#print axioms typical_core
#print axioms defect_cost
#print axioms loss_thin

end EdgeLoss
