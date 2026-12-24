module

public import EdgeLoss.Depth
public import EdgeLoss.Cost

@[expose] public section

/-!
# 問題 13 の派生問題における深さと数え上げの接続

第 21 巡の原稿第 2・3 節。削除した辺の両端がどこにあっても、
中心からの距離が 2 以上なら削除後には中心に隣接できない。
各深さの一つ前の層が空でないことを最短路から示す。
消去予算の不足を仮定し、数え上げに必要な分割を得る。
-/

namespace EdgeLoss

open SimpleGraph Finset Filter Real
open scoped goldenRatio Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {T : Finset (Fin n)} {x y : Fin n}

theorem depth_le (hy : y ∉ T) : depth H T x ≤ H.dist x y :=
  Nat.sInf_le ⟨y, hy, rfl⟩

theorem depth_attained (H : SimpleGraph (Fin n)) (ht : T.card < n) (x : Fin n) :
    ∃ y, y ∉ T ∧ H.dist x y = depth H T x := by
  obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (univ : Finset (Fin n)).card by simpa)
  exact Nat.sInf_mem (s := {d : ℕ | ∃ z, z ∉ T ∧ H.dist x z = d})
    ⟨_, y, hy, rfl⟩

theorem depth_pos_iff (hc : H.Connected) (ht : T.card < n) :
    0 < depth H T x ↔ x ∈ T := by
  constructor
  · intro hx
    by_contra h
    exact (Nat.not_lt_of_ge (show depth H T x ≤ 0 by
      simpa using depth_le (H := H) (x := x) h)) hx
  · intro hx
    obtain ⟨z, hz, he⟩ := depth_attained H ht x
    rw [← he]
    exact hc.pos_dist_of_ne (fun heq => hz (heq ▸ hx))

theorem depth_adj_le (hc : H.Connected) (ht : T.card < n) (hxy : H.Adj x y) :
    depth H T x ≤ depth H T y + 1 := by
  obtain ⟨z, hz, he⟩ := depth_attained H ht y
  have h : H.dist x z ≤ H.dist x y + H.dist y z := hc.dist_triangle
  rw [dist_eq_one_iff_adj.mpr hxy, he, add_comm] at h
  exact (depth_le hz).trans h

/-- 最短路の一歩目を選べば、深さがちょうど 1 減る。 -/
theorem depth_step (hc : H.Connected) (ht : T.card < n) (hx : x ∈ T) :
    ∃ y, H.Adj x y ∧ depth H T y + 1 = depth H T x := by
  obtain ⟨z, hz, he⟩ := depth_attained H ht x
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x z
  cases p with
  | nil => exact (hz hx).elim
  | @cons _ y _ hxy p =>
    refine ⟨y, hxy, le_antisymm ?_ (depth_adj_le hc ht hxy)⟩
    rw [← he, ← hp, Walk.length_cons]
    exact Nat.add_le_add_right ((depth_le hz).trans (dist_le p)) _

/-- 最大深さの点を一つずつ除く。残った集合にも一つ前の層があり、
深さの列の第 `i` 項は `i + 2` 以下になる（添字 0 始まり）。 -/
theorem depth_list (D : Fin n → ℕ) (S : Finset (Fin n))
    (hstep : ∀ x ∈ S, 2 < D x → ∃ y ∈ S, D y + 1 = D x) :
    (∀ x ∈ S, D x ≤ S.card + 1) ∧
    ∃ d : ℕ → ℕ, (∀ i < S.card, d i ≤ i + 2) ∧
      (∀ i < S.card, ∃ x ∈ S, d i = D x) ∧
      (∑ x ∈ S, φ ^ D x) = ∑ i ∈ range S.card, φ ^ d i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · exact ⟨by simp, fun _ => 0, by simp, by simp, by simp⟩
    obtain ⟨v, hv, hmax⟩ := S.exists_max_image D hn
    have pred (x) (hx : x ∈ S) (h : 2 < D x) :
        ∃ y ∈ S.erase v, D y + 1 = D x := by
      obtain ⟨y, hy, he⟩ := hstep x hx h
      have hyv : y ≠ v := by
        intro heq
        subst y
        have := hmax x hx
        omega
      exact ⟨y, mem_erase.mpr ⟨hyv, hy⟩, he⟩
    obtain ⟨hb, d, hd, hw, hsum⟩ := ih (S.erase v) (erase_ssubset hv)
      (fun x hx => pred x (mem_erase.mp hx).2)
    have hcard := card_erase_add_one hv
    have hvb : D v ≤ (S.erase v).card + 2 := by
      by_cases h : 2 < D v
      · obtain ⟨y, hy, he⟩ := pred v hv h
        have := hb y hy
        omega
      · omega
    refine ⟨fun x hx => (hmax x hx).trans (by omega),
      Function.update d (S.erase v).card (D v), ?_, ?_, ?_⟩
    · intro i hi
      by_cases hei : i = (S.erase v).card
      · simpa [hei] using hvb
      · rw [Function.update_of_ne hei]
        exact hd _ (by omega)
    · intro i hi
      by_cases hei : i = (S.erase v).card
      · exact ⟨v, hv, by rw [hei, Function.update_self]⟩
      · obtain ⟨x, hx, he⟩ := hw i (by omega)
        exact ⟨x, (mem_erase.mp hx).2, by rw [Function.update_of_ne hei, he]⟩
    · rw [← hcard, sum_range_succ, Function.update_self, ← sum_erase_add S _ hv, hsum]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (mem_range.mp hi).ne]

private theorem low_card (U S : Finset (Fin n)) (hx : x ∈ low G) :
    Nat.card {y : Fin n // y ∉ U ∧ y ∉ S ∧ G.Adj x y} ≤ n / 100 := by
  have sub : {y : Fin n | y ∉ U ∧ y ∉ S ∧ G.Adj x y} ⊆ G.neighborSet x :=
    fun _ h => h.2.2
  exact (Nat.card_coe_set_eq _).le.trans ((Set.ncard_le_ncard sub).trans (mem_filter.mp hx).2)

/-- 多数の低次数点があればそのうち任意の `u` 点を選んで数えられる。 -/
theorem exterior_of_low {u : ℕ} (hu : u ≤ (low G).card) : Counting.Exterior 0 u G := by
  obtain ⟨U, hU, hcard⟩ := exists_subset_card_eq hu
  refine ⟨U, ∅, by simp, hcard, rfl, fun _ hx => low_card U ∅ (hU hx), ?_⟩
  exact fun _ hp => (notMem_empty _ hp.1).elim

/-- 削除後に中心と隣り合えない点から、削除前に中心へ出る辺は高々 1 本。
非順序対から順序対に戻すには、始点が深い点であることを使う。 -/
private theorem deep_edges (e : Sym2 (Fin n)) (U S : Finset (Fin n))
    (hdeep : ∀ x ∈ S, ∀ y ∉ U, y ∉ S → ¬ (G.deleteEdges {e}).Adj x y) :
    Set.Subsingleton {p : Fin n × Fin n |
      p.1 ∈ S ∧ p.2 ∉ U ∧ p.2 ∉ S ∧ G.Adj p.1 p.2} := by
  have edge {x y} (hx : x ∈ S) (hu : y ∉ U) (hs : y ∉ S) (ha : G.Adj x y) :
      s(x,y) = e := by
    by_contra h
    exact hdeep x hx y hu hs (deleteEdges_adj.mpr ⟨ha, h⟩)
  rintro ⟨x, y⟩ ⟨hx, hu, hs, ha⟩ ⟨x', y'⟩ ⟨hx', hu', hs', ha'⟩
  rcases Sym2.eq_iff.mp ((edge hx hu hs ha).trans (edge hx' hu' hs' ha').symm) with
    ⟨h₁, h₂⟩ | ⟨h₁, _⟩
  · exact Prod.ext h₁ h₂
  · exact (hs' (h₁ ▸ hx)).elim

/-- 外側の分割、深さの列、最大深さの上界。 -/
theorem depth_partition_size (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n))
    (hc : (G.deleteEdges {e}).Connected) (ht : (low G).card < n) :
    ∃ (s u : ℕ) (d : ℕ → ℕ), s = ((low G).filter (fun x => 2 ≤ depth (G.deleteEdges {e}) (low G) x)).card ∧
      s + u = (low G).card ∧ Counting.Exterior s u G ∧
      (∀ i < s, d i ≤ i + 2) ∧
      (∀ i < s, ∃ x ∈ low G, d i = depth (G.deleteEdges {e}) (low G) x) ∧
      (∀ x ∈ low G, depth (G.deleteEdges {e}) (low G) x ≤ s + 1) ∧
      (∑ v ∈ low G, φ ^ depth (G.deleteEdges {e}) (low G) v) =
        (u : ℝ) * φ + ∑ i ∈ range s, φ ^ d i := by
  let T := low G
  let H := G.deleteEdges {e}
  let D := depth H T
  let S := T.filter (fun x => 2 ≤ D x)
  let U := T.filter (fun x => ¬ 2 ≤ D x)
  have hstep (x) (hx : x ∈ S) (h : 2 < D x) : ∃ y ∈ S, D y + 1 = D x := by
    obtain ⟨y, _, hy⟩ := depth_step hc ht (mem_filter.mp hx).1
    change D y + 1 = D x at hy
    have hy' : 2 ≤ D y := by omega
    exact ⟨y, mem_filter.mpr ⟨(depth_pos_iff hc ht).mp (show 0 < D y by omega), hy'⟩, hy⟩
  obtain ⟨hb, d, hd, hw, hsum⟩ := depth_list D S hstep
  have hdu (x) (hx : x ∈ U) : D x = 1 := by
    obtain ⟨hxT, hxD⟩ := mem_filter.mp hx
    have : 0 < D x := (depth_pos_iff hc ht).mpr hxT
    omega
  have hex : Counting.Exterior S.card U.card G := by
    have hdis : Disjoint U S := disjoint_left.mpr fun x hu hs =>
      (mem_filter.mp hu).2 (mem_filter.mp hs).2
    refine ⟨U, S, hdis, rfl, rfl, fun x hx => low_card U S (mem_filter.mp hx).1,
      deep_edges e U S ?_⟩
    intro x hx y hy hy' ha
    have hyn : y ∉ T := by
      intro hyT
      by_cases h : 2 ≤ D y
      · exact hy' (mem_filter.mpr ⟨hyT, h⟩)
      · exact hy (mem_filter.mpr ⟨hyT, h⟩)
    have hf : D x ≤ 1 := (depth_le hyn).trans_eq (dist_eq_one_iff_adj.mpr ha)
    exact Nat.not_succ_le_self 1 ((mem_filter.mp hx).2.trans hf)
  refine ⟨S.card, U.card, d, rfl, card_filter_add_card_filter_not (s := T) (fun x => 2 ≤ D x),
    hex, hd, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨x, hx, hdx⟩ := hw i hi
    exact ⟨x, (mem_filter.mp hx).1, hdx⟩
  · intro x hx
    by_cases h : 2 ≤ D x
    · exact hb x (mem_filter.mpr ⟨hx, h⟩)
    · change D x ≤ S.card + 1
      omega
  have husum : (∑ x ∈ U, φ ^ D x) = (U.card : ℝ) * φ := by
    calc
      _ = ∑ _x ∈ U, φ := sum_congr rfl fun x hx => by rw [hdu x hx, pow_one]
      _ = _ := by simp
  have htotal : (∑ x ∈ S, φ ^ D x) + ∑ x ∈ U, φ ^ D x = ∑ x ∈ T, φ ^ D x :=
    sum_filter_add_sum_filter_not T (fun x => 2 ≤ D x) _
  rw [hsum, husum, add_comm] at htotal
  exact htotal.symm

theorem depth_partition_full (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n))
    (hc : (G.deleteEdges {e}).Connected) (ht : (low G).card < n) :
    ∃ (s u : ℕ) (d : ℕ → ℕ), s + u = (low G).card ∧ Counting.Exterior s u G ∧
      (∀ i < s, d i ≤ i + 2) ∧
      (∀ i < s, ∃ x ∈ low G, d i = depth (G.deleteEdges {e}) (low G) x) ∧
      (∀ x ∈ low G, depth (G.deleteEdges {e}) (low G) x ≤ s + 1) ∧
      (∑ v ∈ low G, φ ^ depth (G.deleteEdges {e}) (low G) v) =
        (u : ℝ) * φ + ∑ i ∈ range s, φ ^ d i := by
  obtain ⟨s,u,d,_,h⟩ := depth_partition_size G e hc ht
  exact ⟨s,u,d,h⟩

/-- 小さい外側の分割と、予算の式で使う深さの列。 -/
theorem depth_partition (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n))
    (hc : (G.deleteEdges {e}).Connected) (ht : (low G).card < n) :
    ∃ (s u : ℕ) (d : ℕ → ℕ), s + u = (low G).card ∧ Counting.Exterior s u G ∧
      (∀ i < s, d i ≤ i + 2) ∧
      (∑ v ∈ low G, φ ^ depth (G.deleteEdges {e}) (low G) v) =
        (u : ℝ) * φ + ∑ i ∈ range s, φ ^ d i := by
  obtain ⟨s, u, d, ht', he, hd, _, _, hw⟩ := depth_partition_full G e hc ht
  exact ⟨s, u, d, ht', he, hd, hw⟩

/-- 削除後も連結で、低次数点が少ない場合には消去予算を超えると仮定する。
低次数点が多ければ `⌊2L⌋` 点を選び、少なければ中心までの距離で分ける。 -/
theorem geometric :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)),
      (G.deleteEdges {e}).Connected →
      (((low G).card : ℝ) ≤ 2 * L n →
        ((n / 100 / 100 : ℕ) : ℝ) <
          6 + 5 * (∑ v ∈ low G, φ ^ depth (G.deleteEdges {e}) (low G) v)) →
      ∃ s u : ℕ, (s : ℝ) + u ≤ 2 * L n ∧
        L n - (logb φ 100000 + 3) ≤ (s : ℝ) + 3 / 4 * u ∧ Counting.Exterior s u G := by
  filter_upwards [scales, Cost.deep_bound] with n hs hb
  obtain ⟨hn, hL, _, hsq, _, _⟩ := hs
  intro G e hc hfail
  by_cases h : ((low G).card : ℝ) ≤ 2 * L n
  · have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
    have ht : (low G).card < n := by
      exact_mod_cast (show ((low G).card : ℝ) < n by nlinarith [sq_nonneg (L n - 2)])
    obtain ⟨s, u, d, hcard, hex, hd, hw⟩ := depth_partition G e hc ht
    have hsu : (s : ℝ) + u ≤ 2 * L n := by
      rw [← Nat.cast_add, hcard]
      exact h
    have hw' := hfail h
    rw [hw] at hw'
    have hdeep : L n - (logb φ 100000 + 3) ≤ s := hb s u d hd hsu hw'
    exact ⟨s, u, hsu, hdeep.trans (le_add_of_nonneg_right (by positivity)), hex⟩
  · let u := ⌊2 * L n⌋₊
    have hu : u ≤ (low G).card := Nat.floor_le_of_le (not_le.mp h).le
    refine ⟨0, u, ?_, ?_, exterior_of_low hu⟩
    · simpa using Nat.floor_le (show 0 ≤ 2 * L n by positivity)
    · have hu' : 2 * L n < (u : ℝ) + 1 := Nat.lt_floor_add_one _
      have hh := logb_nonneg one_lt_goldenRatio (show (1 : ℝ) ≤ 100000 by norm_num)
      push_cast
      linarith

#print axioms depth_step
#print axioms depth_partition_full
#print axioms depth_partition
#print axioms geometric

end EdgeLoss
