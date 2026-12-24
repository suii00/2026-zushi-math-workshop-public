module

public import EdgeLoss.Game

@[expose] public section

/-!
# Matching number on occupied vertices

`Paired H U k` records a set U tiled by k edges. Each step adds one
edge whose two endpoints are outside the preceding support. Vertices in
the ambient occupied set S but outside U need not be matched.
-/

namespace EdgeLoss.Delivery

open SimpleGraph Finset

variable {V : Type} [DecidableEq V] {H : SimpleGraph V} {S T : Finset V}

/-- A matching with exactly this support, built one edge at a time. -/
inductive Paired (H : SimpleGraph V) : Finset V → ℕ → Prop
  | empty : Paired H ∅ 0
  | step {U : Finset V} {k : ℕ} {x y : V} (p : Paired H U k)
      (e : H.Adj x y) (hx : x ∉ U) (hy : y ∉ U) :
      Paired H (insert x (insert y U)) (k+1)

theorem Paired.size {k : ℕ} (p : Paired H S k) : S.card = 2*k := by
  induction p with
  | empty => simp
  | step p e hx hy ih =>
    rw [card_insert_of_notMem (by simp [hx,e.ne]), card_insert_of_notMem hy, ih]
    omega

/-- Maximum number of vertex-disjoint edges of H with both ends in S. -/
noncomputable def matchNum (H : SimpleGraph V) (S : Finset V) : ℕ :=
  sSup {k : ℕ | ∃ U ⊆ S, Paired H U k}

private lemma bounded (H : SimpleGraph V) (S : Finset V) :
    BddAbove {k : ℕ | ∃ U ⊆ S, Paired H U k} := by
  refine ⟨S.card, ?_⟩
  rintro k ⟨U,hU,p⟩
  have h := card_le_card hU
  rw [p.size] at h
  omega

theorem match_attained (H : SimpleGraph V) (S : Finset V) :
    ∃ U ⊆ S, Paired H U (matchNum H S) :=
  Nat.sSup_mem (s := {k : ℕ | ∃ U ⊆ S, Paired H U k})
    ⟨0, ∅, empty_subset _, .empty⟩ (bounded H S)

theorem Paired.le_match {k : ℕ} (p : Paired H S k) (h : S ⊆ T) : k ≤ matchNum H T :=
  le_csSup (bounded H T) ⟨S,h,p⟩

theorem match_mono (H : SimpleGraph V) (h : S ⊆ T) : matchNum H S ≤ matchNum H T := by
  obtain ⟨U,hU,p⟩ := match_attained H S
  exact p.le_match (hU.trans h)

theorem match_double (H : SimpleGraph V) (S : Finset V) : 2 * matchNum H S ≤ S.card := by
  obtain ⟨U,hU,p⟩ := match_attained H S
  exact p.size.symm.trans_le (card_le_card hU)

theorem match_add {x y : V} (e : H.Adj x y) (hx : x ∉ S) (hy : y ∉ S) :
    matchNum H S + 1 ≤ matchNum H (insert x (insert y S)) := by
  obtain ⟨U,hU,p⟩ := match_attained H S
  exact (p.step e (fun h => hx (hU h)) (fun h => hy (hU h))).le_match
    (insert_subset_insert x (insert_subset_insert y hU))

private theorem Paired.restrict {k : ℕ} (p : Paired H S k) (z : V) :
    ∃ U ⊆ S, z ∉ U ∧ ∃ l, Paired H U l ∧ k ≤ l+1 := by
  induction p with
  | empty => exact ⟨∅,Subset.rfl,notMem_empty _,0,.empty,by decide⟩
  | @step T j x y p e hx hy ih =>
    have hs : T ⊆ insert x (insert y T) :=
      (subset_insert y _).trans (subset_insert x _)
    by_cases ex : z = x
    · exact ⟨T, hs, ex.symm ▸ hx, j, p, le_rfl⟩
    by_cases ey : z = y
    · exact ⟨T, hs, ey.symm ▸ hy, j, p, le_rfl⟩
    obtain ⟨U,hU,hz,l,pu,hj⟩ := ih
    refine ⟨insert x (insert y U),insert_subset_insert x (insert_subset_insert y hU),
      by simp [ex,ey,hz], l+1,?_,by omega⟩
    exact pu.step e (fun h => hx (hU h)) (fun h => hy (hU h))

theorem match_erase (H : SimpleGraph V) (S : Finset V) (x : V) :
    matchNum H S ≤ matchNum H (S.erase x) + 1 := by
  obtain ⟨U,hU,p⟩ := match_attained H S
  obtain ⟨W,hW,hx,l,pW,h⟩ := p.restrict x
  exact h.trans (Nat.add_le_add_right (pW.le_match (subset_erase.mpr ⟨hW.trans hU,hx⟩)) _)

theorem match_edge (h : 0 < matchNum H S) :
    ∃ x ∈ S, ∃ y ∈ S, H.Adj x y ∧ matchNum H S ≤ matchNum H ((S.erase x).erase y) + 1 := by
  obtain ⟨U,hU,p⟩ := match_attained H S
  generalize he : matchNum H S = k at *
  cases p with
  | empty => omega
  | @step T j x y p e hx hy =>
    obtain ⟨hxS,hU⟩ := insert_subset_iff.mp hU
    obtain ⟨hyS,hT⟩ := insert_subset_iff.mp hU
    exact ⟨x,hxS,y,hyS,e,Nat.add_le_add_right
      (p.le_match (subset_erase.mpr ⟨subset_erase.mpr ⟨hT,hx⟩,hy⟩)) _⟩

theorem match_spare (h : 2 * matchNum H S < S.card) :
    ∃ x ∈ S, matchNum H S ≤ matchNum H (S.erase x) := by
  obtain ⟨U,hU,p⟩ := match_attained H S
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card (p.size.trans_lt h)
  exact ⟨x,hx,p.le_match (subset_erase.mpr ⟨hU,hx'⟩)⟩

#print axioms match_mono
#print axioms match_erase
#print axioms match_double
#print axioms match_add
#print axioms match_edge
#print axioms match_spare

end EdgeLoss.Delivery
