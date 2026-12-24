module

public import EdgeLoss.Classes

@[expose] public section

/-!
# 問題 13 の派生問題における同型類の数え上げ

第 21 巡の原稿第 3 節にある `i(n)` について、主定理に使える有限の上下界を示す。
上界では `d` 点を固定し、残りの `m` 点を固定点への近傍で整列する。
各組の内部の辺と近傍の多重集合を記録すれば同型類を復元できる。
`d` を 2 を底とする対数の整数部分に選べば、近傍の記録は線形ビットで済む。
原稿にある Burnside の補題による漸近同値より弱いが、対数の主項には足りる。
-/

namespace EdgeLoss.Counting

noncomputable section

open SimpleGraph

/-- 単純グラフは相異なる頂点の非順序対の部分集合に対応する。 -/
private def edgeEquiv (n : ℕ) :
    SimpleGraph (Fin n) ≃ Set {e : Sym2 (Fin n) // ¬ e.IsDiag} where
  toFun G := Subtype.val ⁻¹' G.edgeSet
  invFun s := fromEdgeSet (Subtype.val '' s)
  left_inv G := by
    have h : G.edgeSet ⊆ Set.range (Subtype.val : {e : Sym2 (Fin n) // ¬ e.IsDiag} → _) :=
      fun e he => ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩, rfl⟩
    dsimp only
    rw [Set.image_preimage_eq_of_subset h, fromEdgeSet_edgeSet]
  right_inv s := by
    dsimp only
    rw [edgeSet_fromEdgeSet, Set.preimage_sdiff, Set.preimage_image_eq _ Subtype.val_injective]
    ext e
    exact and_iff_left e.property

theorem labelled (n : ℕ) :
    Fintype.card (SimpleGraph (Fin n)) = 2 ^ n.choose 2 := by
  rw [Fintype.card_congr (edgeEquiv n), Fintype.card_set, Sym2.card_subtype_not_diag,
    Fintype.card_fin]

/-- 構成で得た互いに異なる標識付きグラフを `n!` で割れば同型類の下界になる。
一つの同型類に属する全ての標識を構成する必要はない。 -/
theorem classes_lower {α : Type} {n : ℕ} {S : Set (Class n)}
    (f : α → SimpleGraph (Fin n)) (hf : Function.Injective f)
    (hs : ∀ a, toClass (f a) ∈ S) :
    Nat.card α ≤ Nat.card S * n.factorial := by
  let e (a : α) : f a ≃g (toClass (f a)).out :=
    (toClass_eq.mp (Quotient.out_eq (toClass (f a))).symm).some
  let encode (a : α) : S × Equiv.Perm (Fin n) :=
    (⟨toClass (f a), hs a⟩, (e a).toEquiv)
  have key (a : α) : f a = (encode a).1.val.out.comap (encode a).2 := by
    ext u v
    exact (e a).map_adj_iff.symm
  have hinj : Function.Injective encode := by
    intro a b hab
    apply hf
    rw [key a, key b, hab]
  have h := Nat.card_le_card_of_injective encode hinj
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)),
    Fintype.card_perm, Fintype.card_fin] at h

theorem lower (n : ℕ) : 2 ^ n.choose 2 ≤ i n * n.factorial := by
  have h := classes_lower (S := Set.univ) (n := n) id Function.injective_id
    (fun _ => Set.mem_univ _)
  rwa [Nat.card_eq_fintype_card (α := SimpleGraph (Fin n)), labelled,
    Nat.card_congr (Equiv.Set.univ (Class n))] at h

section Sorted

variable {d m : ℕ}

/-- 左側への近傍を一つの整数で表す。 -/
private def number (d : ℕ) : Set (Fin d) ≃ Fin (2 ^ d) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_set, Fintype.card_fin])

private def row (G : SimpleGraph (Fin d ⊕ Fin m)) (j : Fin m) : Fin (2 ^ d) :=
  number d {x | G.Adj (.inl x) (.inr j)}

private def bag (f : Fin m → Fin (2 ^ d)) : Sym (Fin (2 ^ d)) m :=
  ⟨List.ofFn f, by simp⟩

private theorem sorted_eq {f g : Fin m → Fin (2 ^ d)}
    (hf : Monotone f) (hg : Monotone g) (h : bag f = bag g) : f = g := by
  have p : (List.ofFn f).Perm (List.ofFn g) :=
    Multiset.coe_eq_coe.mp (congrArg Subtype.val h)
  exact List.ofFn_injective
    (p.eq_of_pairwise' hf.sortedLE_ofFn.pairwise hg.sortedLE_ofFn.pairwise)

/-- 左側の順序を変えず、右側だけを整列してから標識を振り直す。 -/
private def order (c : Class (d + m)) : Fin d ⊕ Fin m ≃ Fin (d + m) :=
  let G := c.out.comap (finSumFinEquiv : Fin d ⊕ Fin m ≃ _)
  (Equiv.sumCongr (Equiv.refl _) (Tuple.sort (row G))).trans finSumFinEquiv

private def rep (c : Class (d + m)) := c.out.comap (order c)

private theorem rep_sorted (c : Class (d + m)) : Monotone (row (rep c)) :=
  Tuple.monotone_sort (row (c.out.comap (finSumFinEquiv : Fin d ⊕ Fin m ≃ _)))

private def code (c : Class (d + m)) :
    SimpleGraph (Fin d) × SimpleGraph (Fin m) × Sym (Fin (2 ^ d)) m :=
  ((rep c).comap Sum.inl, (rep c).comap Sum.inr, bag (row (rep c)))

private theorem code_injective : Function.Injective (@code d m) := by
  intro a b h
  obtain ⟨hl, hr, hb⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
  have cross (x : Fin d) (y : Fin m) :
      (rep a).Adj (.inl x) (.inr y) ↔ (rep b).Adj (.inl x) (.inr y) := by
    have hy := congrFun (sorted_eq (rep_sorted a) (rep_sorted b) hb) y
    exact Set.ext_iff.mp ((number d).injective hy) x
  have he : rep a = rep b := by
    ext u v
    rcases u with x | x <;> rcases v with y | y
    · exact iff_of_eq (congrArg (fun G : SimpleGraph (Fin d) => G.Adj x y) hl)
    · exact cross x y
    · rw [adj_comm, (rep b).adj_comm]
      exact cross y x
    · exact iff_of_eq (congrArg (fun G : SimpleGraph (Fin m) => G.Adj x y) hr)
  have ha : rep a ≃g a.out := Iso.comap (order a) _
  have hb' : rep b ≃g b.out := Iso.comap (order b) _
  rw [he] at ha
  exact (Quotient.out_eq a).symm.trans
    ((toClass_eq.mpr ⟨ha.symm.trans hb'⟩).trans (Quotient.out_eq b))

end Sorted

/-- 近傍の多重集合の選び方を重複組合せで数えた上界。 -/
theorem upper_choose (d m : ℕ) :
    i (d + m) ≤ 2 ^ d.choose 2 * (2 ^ m.choose 2 * (2 ^ d + m - 1).choose m) := by
  classical
  have h := Nat.card_le_card_of_injective _ (@code_injective d m)
  rwa [Nat.card_eq_fintype_card (α := _ × _), Fintype.card_prod, Fintype.card_prod,
    labelled, labelled, Sym.card_sym_eq_choose, Fintype.card_fin] at h

/-- 各組の内部の辺と、近傍の多重集合に使うビット数を足す。 -/
theorem upper (d m : ℕ) :
    i (d + m) ≤ 2 ^ (d.choose 2 + m.choose 2 + (2 : ℕ)^d + m) := by
  refine (upper_choose d m).trans ?_
  rw [add_assoc _ ((2 : ℕ)^d), pow_add, pow_add, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    ((Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1))))

end

#print axioms labelled
#print axioms classes_lower
#print axioms lower
#print axioms upper_choose
#print axioms upper

end EdgeLoss.Counting
