module

public import EdgeLoss.Freeze

@[expose] public section

/-!
# Accounting for a frozen outer region

Write s for the number of sites of depth at least two. We can afford
to lose k pegs, so protect the part up to depth d=s+1-k. Charge only
for setting the board up to depth d+g, where k < φ^g.
-/

namespace EdgeLoss
open SimpleGraph Finset Real Filter
open scoped Classical goldenRatio

variable {n k g s u d : ℕ} {H : SimpleGraph (Fin n)} {T : Finset (Fin n)}

private lemma shallow_estimate (D : Fin n → ℕ) (S : Finset (Fin n))
    (step : ∀ x ∈ S, 2 < D x → ∃ y ∈ S, D y + 1 = D x)
    (hd : 1 ≤ d) (hs : S.card + 1 = d+k) :
    (S.filter (fun x => d < D x)).card ≤ k ∧
    ∑ x ∈ S.filter (fun x => D x ≤ d+g), φ ^ D x ≤
      (((k-g:ℕ):ℝ) + φ^2) * φ ^ (d+g) := by
  let A := S.filter (fun x => D x ≤ d)
  let B := S.filter (fun x => d < D x)
  have he : A.card + B.card = S.card := by
    simpa [A,B] using card_filter_add_card_filter_not (s := S) (fun x => D x ≤ d)
  have st (x) (hx : x ∈ A) (h : 2 < D x) : ∃ y ∈ A, D y + 1 = D x := by
    obtain ⟨hx',hl⟩ := mem_filter.mp hx
    obtain ⟨y,hy,hy'⟩ := step x hx' h
    exact ⟨y,mem_filter.mpr ⟨hy,by omega⟩,hy'⟩
  obtain ⟨bound,_,_⟩ := depth_list D A st
  have hb : B.card ≤ k := by
    rcases B.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨x,hx,hmin⟩ := B.exists_min_image D h
    obtain ⟨hx₀,hx₁⟩ := mem_filter.mp hx
    by_cases hh : 2 < D x
    · obtain ⟨y,hy,hy'⟩ := step x hx₀ hh
      have ha : D y ≤ d := le_of_not_gt fun h => by
        have := hmin y (mem_filter.mpr ⟨hy,h⟩)
        omega
      have := bound _ (mem_filter.mpr ⟨hy,ha⟩)
      omega
    omega
  refine ⟨hb,?_⟩
  let C := S.filter (fun x => D x ≤ d+g)
  have st' (x) (hx : x ∈ C) (h : 2 < D x) : ∃ y ∈ C, D y + 1 = D x := by
    obtain ⟨hx',hl⟩ := mem_filter.mp hx
    obtain ⟨y,hy,hy'⟩ := step x hx' h
    exact ⟨y,mem_filter.mpr ⟨hy,by omega⟩,hy'⟩
  obtain ⟨_,f,hf,hmem,hf'⟩ := depth_list D C st'
  have hmax (i) (hi : i < C.card) : f i ≤ d+g := by
    obtain ⟨x,hx,hx'⟩ := hmem i hi
    exact hx' ▸ (mem_filter.mp hx).2
  have hsub : C.card ≤ S.card := card_le_card (filter_subset _ _)
  change (∑ x ∈ C, φ ^ D x) ≤ _
  rw [hf']
  by_cases hz : d+g ≤ C.card+1
  · refine (Cost.depth_sum_max_bound hf hmax (by omega) hz).trans ?_
    have hu : C.card + 1 - (d+g) ≤ k-g := by omega
    exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hu) _) (by positivity)
  apply (Cost.depth_sum_bound hf).trans
  have hl : φ ^ (C.card+3) ≤ φ ^ (2+(d+g)) :=
    pow_le_pow_right₀ one_lt_goldenRatio.le (by omega)
  rw [pow_add φ 2] at hl
  exact hl.trans (by gcongr; simp)

theorem window (hc : H.Connected) (ht : T.card < n) (hd : 1 ≤ d)
    (hs : (T.filter (fun x => 2 ≤ depth H T x)).card = s)
    (hu : s+u = T.card) (hk : s+1 = d+k) :
    (T.filter (fun x => d < depth H T x)).card ≤ k ∧
    ∑ x ∈ T.filter (fun x => depth H T x ≤ d+g), φ ^ depth H T x ≤
      (u:ℝ)*φ + (((k-g:ℕ):ℝ) + φ^2) * φ ^ (d+g) := by
  let D := depth H T
  let S := T.filter (fun x => 2 ≤ D x)
  let U := T.filter (fun x => ¬ 2 ≤ D x)
  have st (x) (hx : x ∈ S) (h : 2 < D x) : ∃ y ∈ S, D y + 1 = D x := by
    obtain ⟨y,_,hy⟩ := depth_step hc ht (mem_filter.mp hx).1
    change D y + 1 = D x at hy
    exact ⟨y,mem_filter.mpr ⟨(depth_pos_iff hc ht).mp (show 0 < D y by omega),by omega⟩,hy⟩
  have hs' : S.card = s := hs
  have hc' : U.card = u := by
    have : S.card + U.card = T.card := card_filter_add_card_filter_not (s := T) (fun x => 2 ≤ D x)
    omega
  obtain ⟨high,small⟩ := shallow_estimate (g := g) D S st hd (by omega : S.card+1 = d+k)
  constructor
  · refine (card_le_card ?_).trans high
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    change d < D x at h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,by omega⟩,h⟩
  have he : (T.filter (fun x => D x ≤ d+g)) = U ∪ S.filter (fun x => D x ≤ d+g) := by
    ext x; simp only [S,U,mem_union,mem_filter]; grind
  have hu' : (∑ x ∈ U, φ ^ D x) = (u:ℝ)*φ := by
    have hv (x) (hx : x ∈ U) : D x = 1 := by
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      have : 0 < D x := (depth_pos_iff hc ht).mpr hx
      omega
    rw [sum_congr (g := fun _ => φ) rfl (fun x hx => by rw [hv x hx,pow_one])]
    simp [hc']
  have dis : Disjoint U (S.filter (fun x => D x ≤ d+g)) := by
    apply Finset.disjoint_left.mpr
    exact fun _ h₁ h₂ => (mem_filter.mp h₁).2 (mem_filter.mp (mem_filter.mp h₂).1).2
  change (∑ x ∈ T.filter (fun x => D x ≤ d+g), φ ^ D x) ≤ _
  rw [he,sum_union dis,hu']
  exact add_le_add_right small _

#print axioms window
end EdgeLoss
