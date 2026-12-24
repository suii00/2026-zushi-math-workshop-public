module

public import EdgeLoss.Geometry
public import EdgeLoss.Probability

@[expose] public section

/-!
# 問題 13 の派生問題における典型的な最大深さ

第 21 巡の原稿第 5 節。消去の予算が不足し、さらに `Thin (-A) G` が
成り立たなければ、削除後の最大深さは `L` と有界差である。
同じ定数で、外側の頂点数と最大深さの差も上から抑える。
ここでは辺を任意に一つ固定し、例外の割合は別に評価する。
-/

namespace EdgeLoss

open SimpleGraph Finset Filter Real
open scoped goldenRatio

/-- 低次数点が多すぎれば、その中の `⌊2L⌋` 点を指定するだけで
重み付き費用の閾値 `L + A` を超える。 -/
private theorem few_outside (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), ¬ Thin (-A) G →
      ((low G).card : ℝ) ≤ 2 * L n ∧ (low G).card < n := by
  have large := ((tendsto_logb_atTop one_lt_goldenRatio).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 * A + 2))
  filter_upwards [scales, large] with n hs hL
  obtain ⟨hn, hpos, _, hsq, _, _⟩ := hs
  change 2 * A + 2 ≤ L n at hL
  intro G h
  have bound : ((low G).card : ℝ) ≤ 2 * L n := by
    by_contra! hmany
    let u := ⌊2 * L n⌋₊
    have hu : u ≤ (low G).card := Nat.floor_le_of_le hmany.le
    apply h
    refine ⟨0, u, ?_, ?_, exterior_of_low hu⟩
    · simpa using Nat.floor_le (show 0 ≤ 2 * L n by positivity)
    · have : 2 * L n < (u : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast
      linarith
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨bound, ?_⟩
  exact_mod_cast (show ((low G).card : ℝ) < n by nlinarith [sq_nonneg (L n - 2)])

/-- 低次数点の集合は空にならず、その中に全頂点にわたる最大深さを持つ点がある。
深さ 2 以上の点がない場合も、最大深さの下限には 1 で足りる。 -/
theorem shape_depth (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)),
      (G.deleteEdges {e}).Connected →
      (((low G).card : ℝ) ≤ 2 * L n →
        ((n / 100 / 100 : ℕ) : ℝ) <
          6 + 5 * (∑ v ∈ low G, φ ^ depth (G.deleteEdges {e}) (low G) v)) →
      ¬ Thin (-A) G →
      (low G).card < n ∧ ∃ x ∈ low G,
        (∀ y, depth (G.deleteEdges {e}) (low G) y ≤ depth (G.deleteEdges {e}) (low G) x) ∧
        |(depth (G.deleteEdges {e}) (low G) x : ℝ) - L n| ≤ Cost.shape_error A ∧
        ((low G).card : ℝ) - depth (G.deleteEdges {e}) (low G) x ≤ Cost.shape_error A := by
  filter_upwards [few_outside A, Cost.shape_bound, eventually_ge_atTop 60000] with n hf hb hn
  intro G e hc hfail hthin
  obtain ⟨ht, ht'⟩ := hf G hthin
  have hw := hfail ht
  have hne : (low G).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty, mul_zero, add_zero] at hw
    exact (not_lt.mpr (by exact_mod_cast (show 6 ≤ n / 100 / 100 by omega))) hw
  let D := depth (G.deleteEdges {e}) (low G)
  obtain ⟨x, hx, hmax⟩ := (low G).exists_max_image D hne
  have hall (y) : D y ≤ D x := by
    by_cases hy : y ∈ low G
    · exact hmax y hy
    · exact (not_lt.mp (mt (depth_pos_iff hc ht').mp hy)).trans (Nat.zero_le _)
  refine ⟨ht', x, hx, hall, ?_⟩
  obtain ⟨s, u, d, hcard, hex, hd, hm, hr, hsum⟩ := depth_partition_full G e hc ht'
  have hsu : (s : ℝ) + u ≤ 2 * L n := by
    rw [← Nat.cast_add, hcard]
    exact ht
  have hupper : (s : ℝ) + 3 / 4 * u ≤ L n + A := by
    by_contra! h
    exact hthin ⟨s, u, hsu, by simpa using h.le, hex⟩
  have hdmax (i) (hi : i < s) : d i ≤ D x := by
    obtain ⟨y, hy, he⟩ := hm i hi
    exact he.trans_le (hmax y hy)
  rw [hsum] at hw
  have h := hb s u (D x) d A hA hd hdmax ((depth_pos_iff hc ht').mpr hx)
    (hr x hx) hsu hw hupper
  rw [← Nat.cast_add, hcard] at h
  exact h

#print axioms shape_depth

end EdgeLoss
