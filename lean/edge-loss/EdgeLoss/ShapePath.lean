module

public import EdgeLoss.Geometry

@[expose] public section

/-!
# Shape of the longest descent after an edge deletion

Number the shortest path from the core outwards, so that position
`i` has depth `i`. A vertex off the path can be adjacent to at most
three of its vertices. Restoring the deleted edge can affect at most
two further degrees, and only position 1 can have extra core neighbours.
-/

namespace EdgeLoss
open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {T : Finset (Fin n)}
  {e : Sym2 (Fin n)} {x : Fin n} {B : ℝ} {r : ℕ} {p : ℕ → Fin n}

/-- Positions 1 through r are the exterior part of the path. -/
def offPath (T : Finset (Fin n)) (p : ℕ → Fin n) (r : ℕ) : Finset (Fin n) :=
  T \ (Ioc 0 r).image p

/-- Count internal positions in the original graph, including the
possible endpoints of the edge that was restored. -/
noncomputable def exceptionalPositions (G : SimpleGraph (Fin n)) (p : ℕ → Fin n) (r : ℕ) :
    Finset ℕ := (Ioo 0 r).filter (fun i => G.degree (p i) ≠ 2)

/-- A shortest path from a farthest vertex to the core, read in the
order `p r, ..., p 0`. Depth labels certify that no vertex repeats.
The last three bounds control length, off-path vertices and degrees. -/
def PathShape (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) (B : ℝ) : Prop :=
  let H := G.deleteEdges {e}
  let T := low G
  ∃ (r : ℕ) (p : ℕ → Fin n), p r ∈ T ∧ p 0 ∉ T ∧
    (∀ v, depth H T v ≤ r) ∧ (∀ i ≤ r, depth H T (p i) = i) ∧
    (∀ i < r, H.Adj (p i) (p (i + 1))) ∧
    (∀ i ≤ r, ∀ j ≤ r, H.Adj (p i) (p j) → i + 1 = j ∨ j + 1 = i) ∧
    H.dist (p r) (p 0) = r ∧ |(r : ℝ) - L n| ≤ B ∧
    ((offPath T p r).card : ℝ) ≤ B ∧
    ((exceptionalPositions G p r).card : ℝ) ≤ 3 * B + 3

private structure Levels (H : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (p : ℕ → Fin n) (r : ℕ) : Prop where
  label : ∀ i ≤ r, depth H T (p i) = i
  step : ∀ i < r, H.Adj (p i) (p (i + 1))

private theorem levels_exist (ht : T.card < n) (hc : H.Connected) (hx : depth H T x = r) :
    ∃ p, Levels H T p r ∧ p r = x := by
  induction r generalizing x with
  | zero => exact ⟨fun _ => x, ⟨fun i hi => by simpa [Nat.eq_zero_of_le_zero hi] using hx,
      fun _ hi => (Nat.not_lt_zero _ hi).elim⟩, rfl⟩
  | succ r ih =>
    have hxt := (depth_pos_iff hc ht).mp (show 0 < depth H T x by omega)
    obtain ⟨y, hxy, hy⟩ := depth_step hc ht hxt
    obtain ⟨p, hp, he⟩ := ih (x := y) (by omega)
    refine ⟨fun i => if i ≤ r then p i else x, ⟨?_, ?_⟩, by simp⟩
    · intro i hi
      by_cases h : i ≤ r
      · simpa [h] using hp.label i h
      · simp [hx, show i = r + 1 by omega]
    · intro i hi
      by_cases h : i < r
      · simpa [h.le, show i + 1 ≤ r from h] using hp.step i h
      · have : i = r := by omega
        subst i
        simpa [he] using hxy.symm

private theorem Levels.induced (hp : Levels H T p r) (ht : T.card < n) (hc : H.Connected)
    (i : ℕ) (hi : i ≤ r) (j : ℕ) (hj : j ≤ r) (ha : H.Adj (p i) (p j)) :
    i + 1 = j ∨ j + 1 = i := by
  have h₁ := depth_adj_le hc ht ha
  have h₂ := depth_adj_le hc ht ha.symm
  have h₃ : i ≠ j := fun he => ha.ne (congrArg p he)
  rw [hp.label i hi, hp.label j hj] at h₁ h₂
  omega

private theorem Levels.shortest (hp : Levels H T p r) (hc : H.Connected) (h₀ : p 0 ∉ T) :
    H.dist (p r) (p 0) = r := by
  have hle (i) (hi : i ≤ r) : H.dist (p i) (p 0) ≤ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := hc.dist_triangle (u := p (i + 1)) (v := p i) (w := p 0)
      rw [dist_eq_one_iff_adj.mpr (hp.step i hi).symm] at h
      have := ih (by omega)
      omega
  exact le_antisymm (hle _ le_rfl) ((hp.label _ le_rfl).symm.le.trans (depth_le h₀))

private theorem Levels.off_card (hp : Levels H T p r) (ht : T.card < n) (hc : H.Connected) :
    ((offPath T p r).card : ℝ) = T.card - (r : ℝ) := by
  have hsub : (Ioc 0 r).image p ⊆ T := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hi
    exact (depth_pos_iff hc ht).mp (by rwa [hp.label i h₂])
  have hi : Set.InjOn p (↑(Ioc 0 r) : Set ℕ) := by
    intro i hi j hj he
    exact (hp.label i (mem_Ioc.mp hi).2).symm.trans
      ((congrArg (depth H T) he).trans (hp.label j (mem_Ioc.mp hj).2))
  rw [offPath, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
    card_image_of_injOn hi, Nat.card_Ioc, Nat.sub_zero]

private noncomputable def nearby (H : SimpleGraph (Fin n)) (T : Finset (Fin n)) (v : Fin n) :
    Finset ℕ := Icc (depth H T v - 1) (depth H T v + 1)

private theorem Levels.two {a b : Fin n} {i : ℕ}
    (hp : Levels (G.deleteEdges {s(a,b)}) T p r) (ht : T.card < n)
    (hc : (G.deleteEdges {s(a,b)}).Connected) (hi : 1 < i) (hir : i < r)
    (ha : i ≠ depth (G.deleteEdges {s(a,b)}) T a)
    (hb : i ≠ depth (G.deleteEdges {s(a,b)}) T b)
    (hoff : i ∉ (offPath T p r).biUnion (nearby (G.deleteEdges {s(a,b)}) T)) :
    G.degree (p i) = 2 := by
  let H := G.deleteEdges {s(a,b)}
  have hlevel : depth H T (p i) = i := hp.label _ hir.le
  have hnext : H.Adj (p i) (p (i + 1)) := hp.step _ hir
  have hprev : H.Adj (p i) (p (i - 1)) := by
    have h := (hp.step (i - 1) (by omega)).symm
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h
  have hne : p (i - 1) ≠ p (i + 1) := by
    intro h
    have h' := congrArg (depth H T) h
    rw [hp.label _ (by omega), hp.label _ (by omega)] at h'
    omega
  have hset : G.neighborSet (p i) = {p (i - 1), p (i + 1)} := by
    ext u
    rw [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have hu : H.Adj (p i) u := by
        refine deleteEdges_adj.mpr ⟨h, ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        exact fun bad => bad.elim
          (fun e => ha (hlevel.symm.trans (congrArg (depth H T) e.1)))
          (fun e => hb (hlevel.symm.trans (congrArg (depth H T) e.1)))
      have h₁ := depth_adj_le hc ht hu
      have h₂ := depth_adj_le hc ht hu.symm
      rw [hlevel] at h₁ h₂
      have hut : u ∈ T := (depth_pos_iff hc ht).mp (by omega)
      have huon : u ∈ (Ioc 0 r).image p := by
        by_contra ho
        apply hoff
        exact mem_biUnion.mpr ⟨u, mem_sdiff.mpr ⟨hut, ho⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩
      obtain ⟨j, hj, rfl⟩ := mem_image.mp huon
      rcases hp.induced ht hc i hir.le j (mem_Ioc.mp hj).2 hu with e | e
      · exact Or.inr (congrArg p e.symm)
      · exact Or.inl (congrArg p (by omega))
    · rintro (rfl | rfl)
      · exact (deleteEdges_adj.mp hprev).1
      · exact (deleteEdges_adj.mp hnext).1
  rw [← G.ncard_neighborSet, hset, Set.ncard_pair hne]

private theorem Levels.degree_bound (hp : Levels (G.deleteEdges {e}) T p r)
    (ht : T.card < n) (hc : (G.deleteEdges {e}).Connected) :
    (exceptionalPositions G p r).card ≤ 3 * (offPath T p r).card + 3 := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    let H := G.deleteEdges {s(a,b)}
    let S := (offPath T p r).biUnion (nearby H T)
    let E : Finset ℕ := {1, depth H T a, depth H T b}
    have hsub : exceptionalPositions G p r ⊆ S ∪ E := by
      intro i hi
      obtain ⟨hi, bad⟩ := mem_filter.mp hi
      obtain ⟨hi, hir⟩ := mem_Ioo.mp hi
      by_contra h
      simp only [E, mem_union, mem_insert, mem_singleton, not_or] at h
      exact bad (hp.two ht hc (by omega) hir h.2.2.1 h.2.2.2 h.1)
    have hs : S.card ≤ 3 * (offPath T p r).card := by
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _v ∈ offPath T p r, (3 : ℕ) := by
          refine sum_le_sum fun v _ => ?_
          rw [nearby, Nat.card_Icc]
          omega
        _ = _ := by simp [mul_comm]
    have he : E.card ≤ 3 := by
      refine (card_insert_le _ _).trans ?_
      have := card_insert_le (depth H T a) ({depth H T b} : Finset ℕ)
      rw [card_singleton] at this
      omega
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hs he))


/-- Recover an induced shortest path and all three shape bounds from
the maximum-depth estimate for one particular deletion. -/
theorem path_shape (ht : (low G).card < n) (hc : (G.deleteEdges {e}).Connected)
    (hx : x ∈ low G)
    (hmax : ∀ y, depth (G.deleteEdges {e}) (low G) y ≤ depth (G.deleteEdges {e}) (low G) x)
    (hL : |(depth (G.deleteEdges {e}) (low G) x : ℝ) - L n| ≤ B)
    (hT : ((low G).card : ℝ) - depth (G.deleteEdges {e}) (low G) x ≤ B) :
    PathShape G e B := by
  let r := depth (G.deleteEdges {e}) (low G) x
  obtain ⟨p, hp, he⟩ := levels_exist ht hc (x := x) (r := r) rfl
  have h₀ : p 0 ∉ low G := by
    intro h
    have hpos := (depth_pos_iff hc ht).mpr h
    rw [hp.label _ (Nat.zero_le _)] at hpos
    exact Nat.lt_irrefl _ hpos
  have hu : ((offPath (low G) p r).card : ℝ) ≤ B :=
    (hp.off_card ht hc).le.trans hT
  refine ⟨r, p, he.symm ▸ hx, h₀, hmax, hp.label, hp.step, hp.induced ht hc,
    hp.shortest hc h₀, hL, hu, ?_⟩
  have hd := hp.degree_bound ht hc
  rify at hd
  linarith

#print axioms path_shape

end EdgeLoss
