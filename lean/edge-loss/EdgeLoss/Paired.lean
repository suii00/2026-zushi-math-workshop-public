module

public import EdgeLoss.Freeze
public import EdgeLoss.Close
public import EdgeLoss.Reserve

@[expose] public section

/-!
# 問題13　同じ最大独立集合に対する二通りの終局

深さ d までを守ると、損失 k にはその外に最大独立集合の点が k 個要る。
深さ d+g までを整えて遠端を満杯で残すと、その外に最大独立集合に
属さない点が k/2 個以上要る。さらに間の g 層で隣り合う二層ごとに
少なくとも一点が最大独立集合に属さない。
-/

namespace EdgeLoss
open SimpleGraph Finset Relation
open scoped Classical goldenRatio

variable {n d g : ℕ} {H : SimpleGraph (Fin n)} {T M : Finset (Fin n)}

/-- Count disjoint pairs on a shortest path. The upper endpoint need
not be in the independent set. -/
private lemma strip_count (hc : H.Connected) (ht : T.card < n)
    (hi : H.IsIndepSet (M : Set (Fin n)))
    (deep : ∃ x ∈ T, d+g < depth H T x) :
    g/2 ≤ (T.filter (fun x => d < depth H T x ∧ depth H T x ≤ d+g ∧ x ∉ M)).card := by
  let D := depth H T
  induction g using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more g ih _ =>
    let S := T.filter (fun x => d+(g+2) < D x)
    obtain ⟨w,hw,hm⟩ := S.exists_min_image D (show S.Nonempty by
      obtain ⟨x,htx,hx⟩ := deep
      exact ⟨x,mem_filter.mpr ⟨htx,hx⟩⟩)
    obtain ⟨hwT,hd⟩ := mem_filter.mp hw
    obtain ⟨u,_,hu⟩ := depth_step hc ht hwT
    change D u + 1 = D w at hu
    have huT : u ∈ T := (depth_pos_iff hc ht).mp (show 0 < D u by omega)
    have ue : D u = d+(g+2) := by
      by_contra h
      have := hm u (mem_filter.mpr ⟨huT,by omega⟩)
      omega
    obtain ⟨v,uv,hv⟩ := depth_step hc ht huT
    change D v + 1 = D u at hv
    have hvT : v ∈ T := (depth_pos_iff hc ht).mp (show 0 < D v by omega)
    obtain ⟨x,hx,lo,up,ne⟩ : ∃ x ∈ T, d+g < D x ∧ D x ≤ d+(g+2) ∧ x ∉ M := by
      by_cases hm : u ∈ M
      · exact ⟨v,hvT,by omega,by omega,fun h => hi hm h uv.ne uv⟩
      exact ⟨u,huT,by omega,by omega,hm⟩
    let B := T.filter (fun x => d < D x ∧ D x ≤ d+g ∧ x ∉ M)
    have hB : g/2 ≤ B.card := ih ⟨u,huT,show d+g < D u by omega⟩
    have hn : x ∉ B := fun h => lo.not_ge (mem_filter.mp h).2.2.1
    have sub : insert x B ⊆ T.filter (fun y => d < D y ∧ D y ≤ d+(g+2) ∧ y ∉ M) := by
      refine insert_subset (mem_filter.mpr ⟨hx,by omega,up,ne⟩) ?_
      intro y hy
      obtain ⟨hyT,hy₁,hy₂,ny⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hyT,hy₁,by omega,ny⟩
    have hsize := card_le_card sub
    rw [card_insert_of_notMem hn] at hsize
    exact le_trans (by omega : (g+2)/2 ≤ B.card+1) hsize

/-- Compare the shallow solution with a fixed independent set while
keeping all positions beyond d+g occupied in a second play. -/
theorem paired_context {b k q : ℕ}
    (hi : H.IsIndepSet (M : Set (Fin n))) (hm : M.card = H.indepNum)
    (hb : 5 ≤ b) (ht : T.card < n) (hc : H.Connected)
    (hdeg : ∀ x ∉ T, 60*b ≤ (Tᶜ.filter (H.Adj x)).card)
    (hcut : ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card → ∃ x ∈ A, ∃ y ∈ B, H.Adj x y)
    (hd : 1 ≤ d) (hqb : q ≤ b) (hhigh : (T.filter (fun x => d < depth H T x)).card ≤ q)
    (hg : (q : ℝ) < φ ^ g)
    (hcost : (6:ℝ)+5*(∑ v ∈ T.filter (fun x => depth H T x ≤ d+g), φ ^ depth H T v) ≤ b)
    (hk : 0 < k) (hl : F H + k ≤ H.indepNum) :
    (∃ v, ReflTransGen (Jump H) ({v} : Finset (Fin n))ᶜ
      (M ∪ (T.filter (fun x => d+g < depth H T x) \ M))) ∧
    k ≤ 2*(T.filter (fun x => d+g < depth H T x) \ M).card ∧
    ∀ r ≤ g, k + (T.filter (fun x => d+r < depth H T x) \ M).card + r/2 ≤ q := by
  let D := depth H T
  let I := M.filter (fun x => D x ≤ d)
  let J := T.filter (fun x => d+g < D x)
  let U := T.filter (fun x => d < D x)
  have js : J ⊆ U := fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_le_of_lt (Nat.le_add_right _ _) (mem_filter.mp hx).2⟩
  have ju : J.card ≤ q := (card_le_card js).trans hhigh
  have hp := reach_slice_fixed hi hm hb ht hc hdeg hcut hd hqb hhigh hcost
  have ii : H.IsIndepSet (I : Set (Fin n)) :=
    fun _ hx _ hy => hi (mem_filter.mp hx).1 (mem_filter.mp hy).1
  have first : I.card ≤ F H := gap ht hc ii (fun _ hx => (mem_filter.mp hx).2)
    (fun _ hx => (mem_filter.mp hx).2) ju hg hp
  have mi : M \ I ⊆ U := by
    intro x hx
    obtain ⟨hxM,nx⟩ := mem_sdiff.mp hx
    have h : d < D x := lt_of_not_ge fun h => nx (mem_filter.mpr ⟨hxM,h⟩)
    exact mem_filter.mpr ⟨(depth_pos_iff hc ht).mp (show 0 < D x by omega),h⟩
  have large : k ≤ (M \ I).card := by
    have := card_sdiff_add_card_eq_card (show I ⊆ M from filter_subset _ _)
    omega
  have hp' := reach_slice_fixed (d := d+g) (g := 0) hi hm hb ht hc hdeg hcut
    (by omega) hqb ju (by simpa using hcost)
  obtain ⟨v,hv⟩ := hp'
  have eq : M.filter (fun x => D x ≤ d+g) ∪ J = M ∪ (J \ M) := by
    ext x
    by_cases h : D x ≤ d+g
    · simp [J,h,not_lt.mpr h]
    have hx : x ∈ T := (depth_pos_iff hc ht).mp (show 0 < D x by omega)
    simp [J,h,lt_of_not_ge h,hx]
  change ReflTransGen (Jump H) ({v} : Finset (Fin n))ᶜ (M.filter (fun x => D x ≤ d+g) ∪ J) at hv
  have second : M.card ≤ F H + 2*(J \ M).card := by
    apply close_bound hi
    refine ⟨v,?_⟩
    rw [eq] at hv
    convert hv using 1 <;> ext <;> simp
    tauto
  have other : k ≤ 2*(J \ M).card := by omega
  have nonempty : J.Nonempty := card_pos.mp (by
    have := card_le_card (sdiff_subset (s := J) (t := M))
    omega)
  let extra := fun r => T.filter (fun x => d+r < D x) \ M
  have tally (r : ℕ) (hr : r ≤ g) : k + (extra r).card + r/2 ≤ q := by
    let Y := T.filter (fun x => d+r < D x)
    have ys : Y ⊆ U := fun x hx =>
      mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_le_of_lt (Nat.le_add_right _ _) (mem_filter.mp hx).2⟩
    let B := T.filter (fun x => d < D x ∧ D x ≤ d+r ∧ x ∉ M)
    have strip : r/2 ≤ B.card := by
      apply strip_count hc ht hi
      obtain ⟨x,hx⟩ := nonempty
      obtain ⟨he,up⟩ := mem_filter.mp hx
      exact ⟨x,he,show d+r < D x by omega⟩
    have dis : Disjoint (M \ I) (Y \ M) :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_sdiff.mp h).1
    have dis' : Disjoint ((M \ I) ∪ (Y \ M)) B := by
      refine disjoint_left.mpr fun _ h h' => ?_
      obtain ⟨_,_,up,ne⟩ := mem_filter.mp h'
      rcases mem_union.mp h with h | h
      · exact ne (mem_sdiff.mp h).1
      · exact up.not_gt (mem_filter.mp (mem_sdiff.mp h).1).2
    have sub : (M \ I) ∪ (Y \ M) ∪ B ⊆ U := by
      refine union_subset (union_subset mi ((sdiff_subset).trans ys)) ?_
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
    have size := (card_le_card sub).trans hhigh
    rw [card_union_of_disjoint dis',card_union_of_disjoint dis] at size
    change k + (Y \ M).card + r/2 ≤ q
    omega
  rw [eq] at hv
  exact ⟨⟨v,hv⟩,other,tally⟩

/-- Two plays force three disjoint contributions to the number of
vertices beyond depth d. The two plays may start at different holes. -/
theorem paired_freeze {b k q : ℕ}
    (hb : 5 ≤ b) (ht : T.card < n) (hc : H.Connected)
    (hdeg : ∀ x ∉ T, 60*b ≤ (Tᶜ.filter (H.Adj x)).card)
    (hcut : ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card → ∃ x ∈ A, ∃ y ∈ B, H.Adj x y)
    (hd : 1 ≤ d) (hqb : q ≤ b) (hhigh : (T.filter (fun x => d < depth H T x)).card ≤ q)
    (hg : (q : ℝ) < φ ^ g)
    (hcost : (6:ℝ)+5*(∑ v ∈ T.filter (fun x => depth H T x ≤ d+g), φ ^ depth H T v) ≤ b)
    (hk : 0 < k) (hl : F H + k ≤ H.indepNum) :
    3*k + 2*(g/2) ≤ 2*q ∧ 5*k + 3*((g-1)/2) ≤ 3*q := by
  obtain ⟨M,hi,hm⟩ := exists_isNIndepSet_indepNum (G := H)
  obtain ⟨⟨v,hv⟩,other,tally⟩ := paired_context hi hm hb ht hc hdeg hcut hd hqb hhigh hg hcost hk hl
  let D := depth H T
  let J := T.filter (fun x => d+g < D x)
  let extra := fun r => T.filter (fun x => d+r < D x) \ M
  change k ≤ 2*(J \ M).card at other
  have t₁ : k + (J \ M).card + g/2 ≤ q := tally g le_rfl
  refine ⟨by omega,?_⟩
  have gp : 0 < g := by
    by_contra! e
    rw [show g = 0 by omega,pow_zero] at hg
    have hq : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    linarith
  let R := extra (g-1)
  have covered : Reserve H M (J \ M) R := by
    refine ⟨hi,disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a),?_,?_⟩
    · intro x hx
      obtain ⟨hj,hm'⟩ := mem_sdiff.mp hx
      obtain ⟨he,up⟩ := mem_filter.mp hj
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨he,by omega⟩,hm'⟩
    intro i hi' b hb' c ic bc
    have up := (mem_filter.mp (mem_sdiff.mp hb').1).2
    have down : D b ≤ D c + 1 := depth_adj_le hc ht bc
    have hc' : c ∈ T := (depth_pos_iff hc ht).mp (show 0 < D c by omega)
    exact Or.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hc',by omega⟩,fun h => hi hi' h ic.ne ic⟩)
  have bound := reserve_bound covered ⟨v,hv⟩
  have small : (J \ M).card ≤ R.card := card_le_card covered.sub
  have t₂ : k + R.card + (g-1)/2 ≤ q := tally _ (by omega)
  omega

#print axioms paired_freeze
end EdgeLoss
