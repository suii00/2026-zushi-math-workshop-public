module

public import EdgeLoss.Game
public import EdgeLoss.Counting
public import EdgeLoss.Sparse

@[expose] public section

/-!
# 問題13　例外となる標識付きグラフの数

第21巡「When one edge matters in fool's solitaire」第3・4節。
二つの点集合の間の辺が指定されると、その分だけ自由に選べる辺が減る。
辺が全くない場合と、一点の近傍を固定した場合にこの評価を適用する。
-/

namespace EdgeLoss

open SimpleGraph Finset Filter
open scoped Classical

/-- 証人が複数ある場合も含めて和で上から数える。 -/
private theorem count_cover {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → α → Prop) (k : ℕ)
    (cover : ∀ a, P a → ∃ b, Q b a)
    (size : ∀ b, Nat.card {a // Q b a} ≤ k) :
    Nat.card {a // P a} ≤ Nat.card β * k := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card]
  let fiber (b : β) := univ.filter (Q b)
  have sub : univ.filter P ⊆ univ.biUnion fiber := by
    intro a ha
    obtain ⟨b, hb⟩ := cover a (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨b, mem_univ _, mem_filter.mpr ⟨mem_univ _, hb⟩⟩
  calc
    _ ≤ _ := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _b : β, k := by
      apply sum_le_sum
      intro b _
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using size b
    _ = _ := by simp

/-- 互いに素な二組の間の隣接関係を全て指定したときの数。 -/
theorem fixed_cross_bound {n : ℕ} (A B : Finset (Fin n)) (hAB : Disjoint A B)
    (P : SimpleGraph (Fin n) → Prop)
    (agree : ∀ G H, P G → P H → ∀ x ∈ A, ∀ y ∈ B, (G.Adj x y ↔ H.Adj x y)) :
    Nat.card {G // P G} ≤ 2 ^ (n.choose 2 - A.card * B.card) := by
  let pair (p : Fin n × Fin n) := s(p.1, p.2)
  let fixed := (A ×ˢ B).image pair
  let allEdges := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have inj : Set.InjOn pair ↑(A ×ˢ B) := by
    intro x hx y hy h
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact Prod.ext h₁ h₂
    · exact (disjoint_left.mp hAB (mem_product.mp hx).1
        (h₁.symm ▸ (mem_product.mp hy).2)).elim
  have sub : fixed ⊆ allEdges := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    unfold allEdges pair
    rw [mem_edgeFinset, mem_edgeSet, top_adj]
    exact fun h => disjoint_left.mp hAB (mem_product.mp hp).1 (h.symm ▸ (mem_product.mp hp).2)
  have hsize : (allEdges \ fixed).card = n.choose 2 - A.card * B.card := by
    rw [card_sdiff_of_subset sub]
    unfold allEdges fixed
    rw [card_image_of_injOn inj, card_product, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
  let encode (G : {G // P G}) : Set ↥(allEdges \ fixed) :=
    {e | e.val ∈ G.val.edgeSet}
  have he : Function.Injective encode := by
    intro G H h
    apply Subtype.ext
    ext x y
    by_cases hxy : x = y
    · subst y
      simp
    by_cases hf : s(x,y) ∈ fixed
    · obtain ⟨p, hp, heq⟩ := mem_image.mp hf
      have a := agree _ _ G.property H.property _ (mem_product.mp hp).1 _ (mem_product.mp hp).2
      rw [← mem_edgeSet, ← mem_edgeSet] at a ⊢
      rwa [← heq]
    · have hm : s(x,y) ∈ allEdges \ fixed := by
        refine mem_sdiff.mpr ⟨?_, hf⟩
        exact mem_edgeFinset.mpr ((mem_edgeSet _).mpr ((top_adj x y).mpr hxy))
      exact Set.ext_iff.mp h ⟨s(x,y), hm⟩
  have h := Nat.card_le_card_of_injective encode he
  rwa [Nat.card_eq_fintype_card (α := Set _), Fintype.card_set, Fintype.card_coe,
    hsize] at h


private theorem square_le_choose (n : ℕ) : (n / 50000) ^ 2 ≤ n.choose 2 := by
  rw [Nat.choose_two_right, sq]
  have h := Nat.mul_le_mul (show 2 * (n / 50000) ≤ n by omega)
    (show n / 50000 ≤ n - 1 by omega)
  rw [mul_assoc] at h
  omega

/-- 辺のない二組の証人を選ぶ費用は高々 `2n` ビット。 -/
theorem bad_bound (n : ℕ) :
    Nat.card {G : SimpleGraph (Fin n) // EmptyCut G} ≤
      2 ^ (2 * n + n.choose 2 - (n / 50000) ^ 2) := by
  let Q (p : Finset (Fin n) × Finset (Fin n)) (G : SimpleGraph (Fin n)) :=
    p.1.card = n / 50000 ∧ p.2.card = n / 50000 ∧ Disjoint p.1 p.2 ∧
    ∀ x ∈ p.1, ∀ y ∈ p.2, ¬ G.Adj x y
  have cover : ∀ G : SimpleGraph (Fin n), EmptyCut G → ∃ p, Q p G := by
    rintro G ⟨A, B, h⟩
    exact ⟨(A,B), h⟩
  have size (p : Finset (Fin n) × Finset (Fin n)) :
      Nat.card {G // Q p G} ≤ 2 ^ (n.choose 2 - (n / 50000) ^ 2) := by
    by_cases hp : ∃ G, Q p G
    · obtain ⟨G, hA, hB, hd, _⟩ := hp
      have h := fixed_cross_bound p.1 p.2 hd (Q p) (by
        intro H K hH hK x hx y hy
        simp only [hH.2.2.2 x hx y hy, hK.2.2.2 x hx y hy])
      rwa [hA, hB, ← sq] at h
    · have : IsEmpty {G // Q p G} := ⟨fun G => hp ⟨_, G.property⟩⟩
      simp
  have h := count_cover EmptyCut Q _ cover size
  rw [Nat.card_eq_fintype_card (α := _ × _), Fintype.card_prod, Fintype.card_finset,
      Fintype.card_fin, ← pow_add, ← pow_add] at h
  rwa [show n + n + (n.choose 2 - (n / 50000) ^ 2) =
      2 * n + n.choose 2 - (n / 50000) ^ 2 by have := square_le_choose n; omega] at h


/-- 少なくとも一点で次数が `⌊n/100⌋` 以下。 -/
def LowDegree {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ x, (G.neighborSet x).ncard ≤ n / 100

theorem low_bound (n : ℕ) :
    Nat.card {G : SimpleGraph (Fin n) // LowDegree G} ≤
      n * 2 ^ (n / 4) * 2 ^ (n.choose 2 - (n - 1)) := by
  let B := Fin n × {S : Finset (Fin n) // S.card ≤ n / 100}
  let Q (p : B) (G : SimpleGraph (Fin n)) := G.neighborSet p.1 = (p.2.val : Set (Fin n))
  have cover : ∀ G : SimpleGraph (Fin n), LowDegree G → ∃ p, Q p G := by
    rintro G ⟨x, hx⟩
    let hfin := (G.neighborSet x).toFinite
    rw [Set.ncard_eq_toFinset_card _ hfin] at hx
    exact ⟨(x, ⟨hfin.toFinset, hx⟩), hfin.coe_toFinset.symm⟩
  have size (p : B) : Nat.card {G // Q p G} ≤ 2 ^ (n.choose 2 - (n - 1)) := by
    have h := fixed_cross_bound {p.1} (univ.erase p.1) (by simp) (Q p) (by
      intro G H hG hH x hx y _
      rw [mem_singleton] at hx
      rw [hx, ← mem_neighborSet, ← mem_neighborSet, show G.neighborSet p.1 =
        H.neighborSet p.1 from hG.trans hH.symm])
    simpa only [card_singleton, one_mul, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin] using h
  have h := count_cover LowDegree Q _ cover size
  unfold B at h
  rw [Nat.card_prod, Nat.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Sparse.bound_all le_rfl)))

private theorem bad_quarter {n : ℕ} (hn : 10000000000 ≤ n) :
    4 * Nat.card {G : SimpleGraph (Fin n) // EmptyCut G} ≤ 2 ^ n.choose 2 := by
  have hx : 2 * n + 2 ≤ (n / 50000) ^ 2 := by
    have h := Nat.mul_le_mul_right (n / 50000) (show 200000 ≤ n / 50000 by omega)
    rw [sq]
    omega
  apply (Nat.mul_le_mul_left 4 (bad_bound n)).trans
  rw [show 4 = (2 : ℕ) ^ 2 by norm_num, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := square_le_choose n; omega)

private theorem low_quarter {n : ℕ} (hn : 16 ≤ n) :
    4 * Nat.card {G : SimpleGraph (Fin n) // LowDegree G} ≤ 2 ^ n.choose 2 := by
  have hc : n - 1 ≤ n.choose 2 := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul_right (n - 1) (show 2 ≤ n by omega)
    omega
  have hn' : n ≤ 2 ^ (n / 2 + 1) := by
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := n / 2)
    omega
  apply (Nat.mul_le_mul_left 4 (low_bound n)).trans
  calc
    _ ≤ 2 ^ 2 * (2 ^ (n / 2 + 1) * 2 ^ (n / 4) * 2 ^ (n.choose 2 - (n - 1))) :=
      Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn'))
    _ ≤ 2 ^ n.choose 2 := by
      rw [← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)


/-- 任意の二つの例外条件と、そのいずれにも該当しない対象で全体を覆う。 -/
private theorem cover_two {α : Type*} [Fintype α] (P Q : α → Prop) :
    Fintype.card α ≤ Nat.card {a // ¬ P a ∧ ¬ Q a} +
      Nat.card {a // P a} + Nat.card {a // Q a} := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h : univ ⊆ (univ.filter (fun a => ¬ P a ∧ ¬ Q a) ∪ univ.filter P) ∪ univ.filter Q := by
    intro a _
    simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  rw [← card_univ]
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

/-- 十分大きい頂点数では、全標識付きグラフの少なくとも半数を
構成の端に付けるグラフの候補として残せる。 -/
theorem many_cores :
    ∀ᶠ n : ℕ in atTop, 2 ^ n.choose 2 ≤ 2 * Nat.card (Core n) := by
  filter_upwards [eventually_ge_atTop 10000000000] with n hn
  have h := cover_two (@EmptyCut n) LowDegree
  rw [Counting.labelled] at h
  simp only [LowDegree, not_exists, not_le] at h
  have h₁ := bad_quarter hn
  have h₂ := low_quarter (n := n) (by omega)
  unfold LowDegree at h₂
  unfold Core
  omega

#print axioms EdgeLoss.fixed_cross_bound
#print axioms EdgeLoss.bad_bound
#print axioms EdgeLoss.low_bound
#print axioms EdgeLoss.many_cores

end EdgeLoss
