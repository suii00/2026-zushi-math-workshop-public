module

public import EdgeLoss.Clearance
public import EdgeLoss.Gap

@[expose] public section

/-!
# 問題 13 の派生問題　遠端を残す消去

最大独立集合のうち深さ d 以下の駒を確保する。遠端の駒がそこに
届かないだけの空白を設けると、逆向きの消去費用を深さ d+g までに
限ることができる。遠端に残す駒の配置に独立性は仮定しない。
-/

namespace EdgeLoss
open SimpleGraph Finset Relation
open scoped Classical goldenRatio

/-- Specify the maximum independent set, so the same set can be
used with two different choices of the depth parameters. -/
theorem reach_slice_fixed {n b d g k : ℕ} {H : SimpleGraph (Fin n)} {T : Finset (Fin n)}
    {M : Finset (Fin n)} (hi : H.IsIndepSet (M : Set (Fin n))) (hm : M.card = H.indepNum)
    (hb : 5 ≤ b) (ht : T.card < n) (hc : H.Connected)
    (hdeg : ∀ x ∉ T, 60*b ≤ (Tᶜ.filter (H.Adj x)).card)
    (hcut : ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card → ∃ x ∈ A, ∃ y ∈ B, H.Adj x y)
    (hd : 1 ≤ d) (hkb : k ≤ b) (hhigh : (T.filter (fun x => d < depth H T x)).card ≤ k)
    (hcost : (6:ℝ)+5*(∑ v ∈ T.filter (fun x => depth H T x ≤ d+g), φ ^ depth H T v) ≤ b) :
    ∃ x, ReflTransGen (Jump H) ({x} : Finset (Fin n))ᶜ
      (M.filter (fun v => depth H T v ≤ d) ∪ T.filter (fun v => d+g < depth H T v)) := by
  have hmax : Maximal (fun J : Finset (Fin n) => H.IsIndepSet (J : Set (Fin n))) M := by
    refine ⟨hi,fun J hJ hsub => ?_⟩
    exact (eq_of_subset_of_card_le hsub (hJ.card_le_indepNum.trans_eq hm.symm)).ge
  let I := M.filter (fun x => depth H T x ≤ d)
  let J := T.filter (fun x => d+g < depth H T x)
  let S := T.filter (fun x => depth H T x ≤ d+g)
  have high {x} (hx : d < depth H T x) : x ∈ T.filter (fun y => d < depth H T y) :=
    mem_filter.mpr ⟨(depth_pos_iff hc ht).mp (by omega),hx⟩
  have small : J.card ≤ k := by
    refine (card_le_card ?_).trans hhigh
    exact fun x hx => high (lt_of_le_of_lt (Nat.le_add_right _ _) (mem_filter.mp hx).2)
  have few : (I ∪ J).card < 2*b := by
    have hM : M.card < b := by
      by_contra! h
      obtain ⟨u,hu,v,hv,huv⟩ := hcut M M h h
      exact hi hu hv huv.ne huv
    have : I.card ≤ M.card := card_filter_le _ _
    have := card_union_le I J
    omega
  have dominates (v) (hv : v ∉ T) (hne : v ∉ I ∪ J) : ∃ w ∈ I ∪ J, H.Adj v w := by
    have dv : depth H T v ≤ 0 := (depth_le hv).trans (by simp)
    have hvM : v ∉ M := fun he => hne (mem_union_left _ (mem_filter.mpr ⟨he,by omega⟩))
    obtain ⟨w,hw,e⟩ := neighbor_in_maximal hmax hvM
    have dw := depth_adj_le hc ht e.symm
    exact ⟨w,mem_union_left _ (mem_filter.mpr ⟨hw,by omega⟩),e⟩
  have cost : 6 + ∑ v ∈ S, Cost.M (depth H T v) ≤ b := by
    exact_mod_cast (Cost.total_cost_bound S (depth H T)).trans hcost
  obtain ⟨p,hp,ready,hold⟩ := prepare_shallow hb ht hdeg hcut dominates few
  obtain ⟨q,hq,⟨h₁,h₂⟩,clear,keep⟩ :=
    clear_set hb hdeg hcut hc ht S (filter_subset _ _) (ready.weaken (by omega))
  have empty : Disjoint q T := by
    refine disjoint_left.mpr fun y hy hyT => ?_
    by_cases h : depth H T y ≤ d+g
    · exact disjoint_left.mp clear hy (mem_filter.mpr ⟨hyT,h⟩)
    have hyS : y ∉ S := fun he => h (mem_filter.mp he).2
    have hyP := (keep y hyT hyS (fun x hx =>
      le_trans (mem_filter.mp hx).2 (le_of_not_ge h))).mp hy
    rcases hold y hyP with he | he
    · exact mem_compl.mp he (mem_union_right _ (mem_filter.mpr ⟨hyT,lt_of_not_ge h⟩))
    · omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Tᶜ \ q).card by omega)
  obtain ⟨hxt,hxq⟩ := mem_sdiff.mp hx
  obtain ⟨v,hv⟩ := endgame hb ht hdeg hcut empty (by omega) ⟨x,mem_compl.mp hxt,hxq⟩
  have back := reverse_play ((hp.trans hq).trans hv)
  rw [compl_compl] at back
  exact ⟨v,back⟩

/-- Reach a protected shallow part of a maximum independent set together
with all vertices beyond the cleared strip. The use of the resulting
position is independent of how it was reached. -/
theorem reach_slice {n b d g k : ℕ} {H : SimpleGraph (Fin n)} {T : Finset (Fin n)}
    (hb : 5 ≤ b) (ht : T.card < n) (hc : H.Connected)
    (hdeg : ∀ x ∉ T, 60*b ≤ (Tᶜ.filter (H.Adj x)).card)
    (hcut : ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card → ∃ x ∈ A, ∃ y ∈ B, H.Adj x y)
    (hd : 1 ≤ d) (hkb : k ≤ b) (hhigh : (T.filter (fun x => d < depth H T x)).card ≤ k)
    (hcost : (6:ℝ)+5*(∑ v ∈ T.filter (fun x => depth H T x ≤ d+g), φ ^ depth H T v) ≤ b) :
    ∃ I J : Finset (Fin n), H.IsIndepSet (I : Set (Fin n)) ∧ H.indepNum ≤ I.card + k ∧
      (∀ x ∈ I, depth H T x ≤ d) ∧ (∀ x ∈ J, d + g < depth H T x) ∧ J.card ≤ k ∧
      ∃ x, ReflTransGen (Jump H) ({x} : Finset (Fin n))ᶜ (I ∪ J) := by
  obtain ⟨M,hi,hm⟩ := exists_isNIndepSet_indepNum (G := H)
  let I := M.filter (fun x => depth H T x ≤ d)
  let J := T.filter (fun x => d+g < depth H T x)
  have high {x} (hx : d < depth H T x) : x ∈ T.filter (fun y => d < depth H T y) :=
    mem_filter.mpr ⟨(depth_pos_iff hc ht).mp (by omega),hx⟩
  have small : J.card ≤ k := by
    refine (card_le_card ?_).trans hhigh
    exact fun x hx => high (lt_of_le_of_lt (Nat.le_add_right _ _) (mem_filter.mp hx).2)
  have retained : H.indepNum ≤ I.card + k := by
    have sub : M ⊆ I ∪ T.filter (fun x => d < depth H T x) := by
      intro x hx
      rcases le_or_gt (depth H T x) d with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
      · exact mem_union_right _ (high h)
    rw [← hm]
    exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_left hhigh _)
  have independent : H.IsIndepSet (I : Set (Fin n)) :=
    fun _ hx _ hy => hi (mem_filter.mp hx).1 (mem_filter.mp hy).1
  exact ⟨I, J, independent, retained, fun _ hx => (mem_filter.mp hx).2,
    fun _ hx => (mem_filter.mp hx).2, small, reach_slice_fixed hi hm hb ht hc hdeg hcut hd hkb hhigh hcost⟩

/-- Clearing the first d+g levels suffices for a deficit of at most k
if at most k vertices lie beyond level d and the gap has width g. -/
theorem freeze {n b d g k : ℕ} {H : SimpleGraph (Fin n)} {T : Finset (Fin n)}
    (hb : 5 ≤ b) (ht : T.card < n) (hc : H.Connected)
    (hdeg : ∀ x ∉ T, 60*b ≤ (Tᶜ.filter (H.Adj x)).card)
    (hcut : ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card → ∃ x ∈ A, ∃ y ∈ B, H.Adj x y)
    (hd : 1 ≤ d) (hkb : k ≤ b) (hhigh : (T.filter (fun x => d < depth H T x)).card ≤ k)
    (hg : (k : ℝ) < φ ^ g)
    (hcost : (6:ℝ)+5*(∑ v ∈ T.filter (fun x => depth H T x ≤ d+g), φ ^ depth H T v) ≤ b) :
    H.indepNum ≤ F H + k := by
  obtain ⟨I,J,hi,retained,hl,hh,small,play⟩ :=
    reach_slice hb ht hc hdeg hcut hd hkb hhigh hcost
  exact retained.trans (Nat.add_le_add_right (gap ht hc hi hl hh small hg play) _)

#print axioms reach_slice
#print axioms freeze

end EdgeLoss
