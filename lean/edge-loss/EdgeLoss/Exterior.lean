module

public import EdgeLoss.Counting

@[expose] public section

/-!
# 問題 13 の派生問題における外側の頂点の記録

第 21 巡の原稿第 3 節、主たる数え上げの不等式の分子を扱う。
深い `s` 点、浅い `u` 点、中心の `m` 点に分け、中心の同型類の代表元に
合わせて頂点名を振る。外側の誘導グラフ、浅い点の中心内での近傍、
深い点から中心への高々 1 本の辺を記録すれば元の同型類が決まる。
分割が複数あってもよい。分割の存在をゲームの性質から導く箇所は別に扱う。
-/

namespace EdgeLoss.Counting

open SimpleGraph

noncomputable section

variable {n s u m : ℕ}

private abbrev Codes (n s u m : ℕ) :=
  Class m × SimpleGraph (Fin s ⊕ Fin u) ×
    (Fin u → {T : Finset (Fin m) // T.card ≤ n / 100}) × Option (Fin s × Fin m)

private abbrev V (s u m : ℕ) := (Fin s ⊕ Fin u) ⊕ Fin m

/-- 記録から読み出した隣接関係。左右の順序を入れ替えても同じものを読む。 -/
private def readEdge (p : Codes n s u m) : V s u m → V s u m → Prop
  | .inl x, .inl y => p.2.1.Adj x y
  | .inr x, .inr y => p.1.out.Adj x y
  | .inl (.inr x), .inr y => y ∈ (p.2.2.1 x).val
  | .inr y, .inl (.inr x) => y ∈ (p.2.2.1 x).val
  | .inl (.inl x), .inr y => p.2.2.2 = some (x, y)
  | .inr y, .inl (.inl x) => p.2.2.2 = some (x, y)

private theorem one_edge {A B : Type} (R : A → B → Prop)
    (h : ∀ x y x' y', R x y → R x' y' → x = x' ∧ y = y') :
    ∃ z : Option (A × B), ∀ x y, R x y ↔ z = some (x, y) := by
  by_cases he : ∃ x y, R x y
  · obtain ⟨a, b, hab⟩ := he
    refine ⟨some (a, b), fun x y => ?_⟩
    rw [Option.some.injEq, Prod.mk.injEq]
    exact ⟨h a b x y hab, fun ⟨hx, hy⟩ => hx ▸ hy ▸ hab⟩
  · exact ⟨none, fun x y => ⟨fun hxy => (he ⟨x, y, hxy⟩).elim, by simp⟩⟩

/-- 与えた中心の頂点名で近傍を記録しても、その個数の上限は変わらない。 -/
private theorem record_neighbors {U S : Finset (Fin n)}
    (G : SimpleGraph (Fin n)) (x : Fin n)
    (bound : Nat.card {y : Fin n // y ∉ U ∧ y ∉ S ∧ G.Adj x y} ≤ n / 100)
    (c : Fin m → Fin n) (hc : Function.Injective c)
    (hc' : ∀ y, c y ∉ U ∧ c y ∉ S) :
    ∃ t : {T : Finset (Fin m) // T.card ≤ n / 100}, ∀ y, G.Adj x (c y) ↔ y ∈ t.val := by
  classical
  let T : Finset (Fin m) := Finset.univ.filter (fun y => G.Adj x (c y))
  have ht (y) : G.Adj x (c y) ↔ y ∈ T := by simp [T]
  let f : T → {y : Fin n // y ∉ U ∧ y ∉ S ∧ G.Adj x y} :=
    fun y => ⟨c y, (hc' y).1, (hc' y).2, (ht y).mpr y.property⟩
  have hf : Function.Injective f := by
    intro y z hyz
    exact Subtype.ext (hc (congrArg Subtype.val hyz))
  have h := (Nat.card_le_card_of_injective f hf).trans bound
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact ⟨⟨T, h⟩, ht⟩

/-- 分割を固定して中心の頂点名だけを同型類の代表元に合わせる。 -/
private theorem exists_code (G : SimpleGraph (Fin n)) (h : Exterior s u G) :
    ∃ (p : Codes n s u (n - (s + u))) (e : V s u (n - (s + u)) ≃ Fin n),
      (G.comap e).Adj = readEdge p := by
  obtain ⟨U, S, hdis, hu, hs, hshallow, hdeep⟩ := h
  let m := n - (s + u)
  let a : Fin s ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hs)).symm
  let b : Fin u ≃ U := (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hu)).symm
  let left := (Equiv.sumCongr a b).trans (Equiv.Finset.union S U hdis.symm)
  let right : Fin m ≃ {x : Fin n // x ∉ S ∪ U} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_coe, Finset.card_union_of_disjoint hdis.symm, hs, hu])).symm
  let H := G.comap (fun y => (right y).val)
  let c := toClass H
  obtain ⟨f⟩ : Nonempty (c.out ≃g H) := toClass_eq.mp (Quotient.out_eq c)
  let core := f.toEquiv.trans right
  let v (y : Fin m) := (core y).val
  have hv : Function.Injective v := Subtype.val_injective.comp core.injective
  have hc (y) : v y ∉ U ∧ v y ∉ S := by
    have hy : v y ∉ S ∪ U := (core y).property
    exact ⟨fun hu' => hy (Finset.mem_union.mpr (Or.inr hu')),
      fun hs' => hy (Finset.mem_union.mpr (Or.inl hs'))⟩
  choose t ht using fun x => record_neighbors G (b x)
    (hshallow (b x) (b x).property) v hv hc
  have single (x y x' y') (h : G.Adj (a x) (v y)) (h' : G.Adj (a x') (v y')) :
      x = x' ∧ y = y' := by
    have eq : ((a x).val, v y) = ((a x').val, v y') :=
      hdeep ⟨(a x).property, (hc y).1, (hc y).2, h⟩
        ⟨(a x').property, (hc y').1, (hc y').2, h'⟩
    exact ⟨a.injective (Subtype.ext (Prod.mk.inj eq).1), hv (Prod.mk.inj eq).2⟩
  obtain ⟨z, hz⟩ := one_edge (fun x y => G.Adj (a x) (v y)) single
  let e := (Equiv.sumCongr left core).trans (Equiv.sumCompl (fun x => x ∈ S ∪ U))
  refine ⟨(c, G.comap (fun x => (left x).val), t, z), e, ?_⟩
  funext x y
  apply propext
  rcases x with (x | x) | x <;> rcases y with (y | y) | y
  · rfl
  · rfl
  · exact hz x y
  · rfl
  · rfl
  · exact ht x y
  · exact (G.adj_comm _ _).trans (hz y x)
  · exact (G.adj_comm _ _).trans (ht y x)
  · exact f.map_adj_iff

private theorem card_codes (n s u m : ℕ) :
    Nat.card (Codes n s u m) =
      i m * 2 ^ (s + u).choose 2 *
      (Nat.card {T : Finset (Fin m) // T.card ≤ n / 100}) ^ u * (s * m + 1) := by
  have h : Nat.card (SimpleGraph (Fin s ⊕ Fin u)) = 2 ^ (s + u).choose 2 := by
    rw [Nat.card_congr (finSumFinEquiv : Fin s ⊕ Fin u ≃ _).simpleGraph,
      Nat.card_eq_fintype_card, labelled]
  have opt : Nat.card (Option (Fin s × Fin m)) = s * m + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  unfold Codes i
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, h, opt, Nat.card_fun, Nat.card_fin]
  simp only [mul_assoc]

/-- `s` 点と `u` 点の分割を少なくとも一つ持つ同型類を数える。
中心の同型類に加え、外側の辺、浅い点の各近傍、深い点からの辺の順に数える。 -/
theorem exterior_count (n s u : ℕ) :
    Nat.card {c : Class n // ∃ G, toClass G = c ∧ Exterior s u G} ≤
      i (n - (s + u)) * 2 ^ (s + u).choose 2 *
      (Nat.card {T : Finset (Fin (n - (s + u))) // T.card ≤ n / 100}) ^ u *
      (s * (n - (s + u)) + 1) := by
  let A := {c : Class n // ∃ G, toClass G = c ∧ Exterior s u G}
  choose G hG h using fun a : A => a.property
  choose p e he using fun a : A => exists_code (G a) (h a)
  have hinj : Function.Injective p := by
    intro a b hab
    have eq : (G a).comap (e a) = (G b).comap (e b) := by
      apply SimpleGraph.ext
      rw [he a, he b, hab]
    have ha := Iso.comap (e a) (G a)
    rw [eq] at ha
    apply Subtype.ext
    rw [← hG a, ← hG b]
    exact toClass_eq.mpr ⟨ha.symm.trans (Iso.comap (e b) (G b))⟩
  rw [← card_codes]
  exact Nat.card_le_card_of_injective p hinj

/-- 近傍の候補数の上界を代入する。深い点からの辺の費用も `2n` ビットに丸める。 -/
theorem exterior_bound {n s u : ℕ} (ht : s + u ≤ n)
    (hsparse : ∀ m : ℕ, m ≤ n →
      Nat.card {T : Finset (Fin m) // T.card ≤ n / 100} ≤ 2 ^ (n / 4)) :
    Nat.card {c : Class n // ∃ G, toClass G = c ∧ Exterior s u G} ≤
      i (n - (s + u)) * 2 ^ ((s + u).choose 2 + (n / 4) * u + 2 * n) := by
  have hedge : s * (n - (s + u)) + 1 ≤ 2 ^ (2 * n) := by
    rw [two_mul, pow_add, Nat.add_one_le_iff]
    exact Nat.mul_lt_mul_of_lt_of_lt
      (lt_of_le_of_lt (by omega : s ≤ n) Nat.lt_two_pow_self)
      (lt_of_le_of_lt (Nat.sub_le _ _) Nat.lt_two_pow_self)
  refine (exterior_count n s u).trans ?_
  rw [pow_add, pow_add, pow_mul, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hsparse _ (Nat.sub_le _ _)) u)) hedge

end

#print axioms exterior_count
#print axioms exterior_bound

end EdgeLoss.Counting
