module

public import EdgeLoss.Odd

@[expose] public section

/-!
# 問題13　奇数長の道で必要な枝数と深さを減らす

最初に根が一つ空くと重みが一つ増えるが、その場合に限って最初の手で
必ずそれ以上失う。終局で道に半数の駒が残る場合は、連続する二点ごとに
駒が一つある。両端の制約を使い、道で失う重みを φ 未満に抑える。
-/

noncomputable section
namespace EdgeLoss
open SimpleGraph Finset Relation Counting Gadget
open scoped goldenRatio Classical

namespace Path
variable {l m : ℕ} {Q : Type} [DecidableEq Q] [Fintype Q]
  {G : SimpleGraph Q} {c : Q} {S T : Board l m Q}

private theorem intact (h : OneHole S) (hs : 0 < score S.2) (i : Index m) :
    (S.2 i).2.val = 0 := by
  by_contra hi
  have strict : score S.2 < (holes S.2 : ℤ) := by
    unfold score holes
    rw [Nat.cast_sum]
    apply sum_lt_sum
    · intro j _
      simp only [w]
      have hb : (S.2 j).1.toNat ≤ 1 := by cases (S.2 j).1 <;> decide
      split <;> omega
    · refine ⟨i,mem_univ _,?_⟩
      simp only [w,hi,↓reduceIte]
      have hb : (S.2 i).1.toNat ≤ 1 := by cases (S.2 i).1 <;> decide
      omega
  unfold OneHole at h
  omega

theorem first_drop (h : OneHole S) (hs : 0 < score S.2)
    (j : Move G c S T) : potential T + 1 ≤ potential S := by
  have he : S.1 = univ := by
    have := score_le_holes S.2
    unfold OneHole at h
    exact univ_subset_iff.mp (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
  have all (x : V l Q) : x ∈ S.1 := he ▸ mem_univ _
  have hz := intact h hs
  clear h hs he
  cases j with
  | spine s B x y z a b xy xz yz hx hy hz' =>
    have := all z
    simp [xz.symm,yz.symm,hz'] at this
  | leafRootLeaf s B i =>
    have := hz i
    simp at this
  | leafRootHub s B i j k e h =>
    exact (h (all _)).elim
  | hubRootLeaf s B i j k e h =>
    have := hz i
    simp at this
    omega
  | rootHubRoot s B i u j k ne _ hs =>
    have h₁ := hz i
    have h₂ := hz u
    simp [Function.update_of_ne ne.symm] at h₁ h₂
    simp only [potential,update_score,Function.update_of_ne ne,sum_insert hs,weight_hub,
      w,h₁,h₂]
    push_cast
    norm_num
    linarith
  | rootHubD s B i j hs hd =>
    exact (hd (by simpa [d,hub] using all d)).elim
  | dHubRoot s B i j hs hd =>
    have h₁ := hz i
    simp at h₁
    have hd' : d ∉ insert (hub i.1) s := by simp [d, hub, show Sum.inl none ∉ s from hd]
    simp only [potential, update_score, sum_insert hs, sum_insert hd', weight_hub, weight_d,w,h₁]
    push_cast
    norm_num
    linarith

theorem played_bound_from (start : OneHole S) (finish : Independent G c T)
    (mono : potential T ≤ potential S)
    (drop : 0 < score S.2 → S = T ∨ potential T + 1 ≤ potential S) :
    potential T ≤ 7 + (1 - (φ⁻¹)^l) * φ ^ 2 + Fintype.card Q * (φ⁻¹)^l := by
  have hs : potential T ≤ 2 + ∑ v ∈ S.1, weight v := by
    by_cases h : 0 < score S.2
    · rcases drop h with eq | hl
      · subst T
        have h₀ := score_le_holes S.2
        unfold OneHole at start
        have he : S.1 = univ :=
          univ_subset_iff.mp (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
        exact (finish.spine (hub true) (he ▸ mem_univ _) d (he ▸ mem_univ _)
          (.inl (.trunk true))).elim
      have hh := score_le_holes S.2
      have h₁ : (score S.2 : ℝ) ≤ 1 := by
        exact_mod_cast (show score S.2 ≤ 1 by unfold OneHole at start; omega)
      unfold potential at hl ⊢
      linarith
    have h₁ : (score S.2 : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp h)
    apply mono.trans
    unfold potential
    linarith
  have hu : ∑ v ∈ S.1, weight v ≤ ∑ v : V l Q, weight v := by
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => ?_
    exact (pow_nonneg inv_pos_phi.le _).trans (depth_weight i)
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool, Fintype.sum_sum_type] at hu
  change _ ≤ weight (d : V l Q) + (weight (hub true : V l Q) + weight (hub false : V l Q)) +
    ((∑ i : Fin l, weight (path i : V l Q)) + (∑ q : Q, weight (core q : V l Q))) at hu
  simp only [weight_d, weight_hub, weight_path, weight_core, sum_const, card_univ, nsmul_eq_mul,
    path_sum] at hu
  linarith

/-- Starting with a vacant root cannot increase the effective initial budget. -/
theorem played_bound (start : OneHole S) (play : ReflTransGen (Move G c) S T)
    (finish : Independent G c T) :
    potential T ≤ 7 + (1 - (φ⁻¹)^l) * φ ^ 2 + Fintype.card Q * (φ⁻¹)^l := by
  apply played_bound_from start finish (play_nonincrease play)
  intro h
  rcases play.cases_head with eq | ⟨U,hj,hrest⟩
  · exact Or.inl eq
  exact Or.inr ((add_le_add_left (play_nonincrease hrest) 1).trans (first_drop start h hj))

/-- Keep the weight of the pegs left on the path. -/
private theorem terminal_path (h : Independent G c S) :
    2 * (m : ℝ) + 3 * ((gadgetPegs S : ℝ) - 4 * m) +
      (∑ i ∈ internal S.1, (φ⁻¹)^i.val) ≤ potential S := by
  have hb := branches_lower h
  have ht := trunk_terminal _ _ _ (hub_d h true) (hub_d h false)
  rify at hb ht
  unfold potential gadgetPegs
  push_cast
  rw [split_sum]
  have ho : 0 ≤ ∑ q ∈ remote S.1, weight (core q : V l Q) := by
    apply sum_nonneg
    intro i _
    exact (pow_nonneg inv_pos_phi.le _).trans (depth_weight _)
  simp only [weight_hub, weight_d, weight_path, bit] at *
  split_ifs at * <;> norm_num at * <;> linarith

omit [Fintype Q] in
private theorem pair_bound (h : Independent G c S) (hl : Even l)
    (hf : (internal S.1).card = l/2) :
    1 - (φ⁻¹)^l ≤ ∑ i ∈ internal S.1, (φ⁻¹)^i.val := by
  rw [Nat.even_iff] at hl
  let f (i : Fin l) := i.val / 2
  have hi : Set.InjOn f (internal S.1 : Set (Fin l)) := by
    intro i hi j hj he
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    have hij : i.val + 1 ≠ j.val :=
      fun e => h.spine _ hi' _ hj' (Or.inl (.along i j e))
    have hji : j.val + 1 ≠ i.val :=
      fun e => h.spine _ hj' _ hi' (Or.inl (.along j i e))
    change i.val / 2 = j.val / 2 at he
    exact Fin.ext (by omega)
  have hm : (internal S.1).image f = range (l/2) := by
    apply eq_of_subset_of_card_le
    · intro i hx
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hx
      rw [mem_range]
      unfold f
      omega
    rw [card_image_of_injOn hi,card_range,hf]
  have eq : 1 - (φ⁻¹)^l =
      ∑ j ∈ range (l/2), ((φ⁻¹)^2)^j * φ⁻¹ := by
    rw [← sum_mul]
    nth_rw 3 [show φ⁻¹ = 1 - (φ⁻¹)^2 by linarith [partition]]
    rw [geom_sum_mul_neg, ← pow_mul, show 2 * (l/2) = l by omega]
  rw [eq,← hm,sum_image hi]
  apply sum_le_sum
  intro i _
  rw [← pow_mul,← pow_succ]
  apply pow_le_pow_of_le_one inv_pos_phi.le (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le
  unfold f
  omega

omit [Fintype Q] in
/-- The missing pegs on a path cost less than φ in total weight at
maximum path occupancy. If fewer survive, charge three per lost peg. -/
private theorem omitted (h : Independent G c S) (hl : Even l) :
    (1 - (φ⁻¹)^l) * φ ^ 2 <
      (∑ i ∈ internal S.1, (φ⁻¹)^i.val) + φ + 3 * ((↑(l/2 : ℕ) : ℝ) - (internal S.1).card) := by
  have hp := pow_pos inv_pos_phi l
  have hφ := Real.goldenRatio_pos
  rw [Real.goldenRatio_sq]
  by_cases he : (internal S.1).card = l/2
  · have hx := pair_bound h hl he
    rw [he]
    linarith [mul_pos hp hφ]
  rw [Nat.even_iff] at hl
  have hs := internal_bound h
  have ht : ((internal S.1).card : ℝ) + 1 ≤ (↑(l/2 : ℕ) : ℝ) := by
    exact_mod_cast (show (internal S.1).card + 1 ≤ l / 2 by omega)
  have ho : 0 ≤ ∑ i ∈ internal S.1, (φ⁻¹)^i.val :=
    sum_nonneg (fun _ _ => pow_nonneg inv_pos_phi.le _)
  linarith [mul_pos hp hφ]

theorem terminal_from_upper {k : ℕ} (hl : Even l)
    (hc : Fintype.card Q * (φ⁻¹)^l + φ + 1 + 3*k ≤ (2:ℝ)*m)
    (finish : Independent G c T)
    (hu : potential T ≤ 7 + (1 - (φ⁻¹)^l) * φ ^ 2 + Fintype.card Q * (φ⁻¹)^l) :
    pegs T + k ≤ 4*m + l/2 + 1 + G.indepNum := by
  rw [pegs_parts]
  have h : (gadgetPegs T : ℝ) + (internal T.1).card + k <
      4*m + (↑(l/2 : ℕ) : ℝ) + 2 := by
    linarith only [terminal_path finish,hu,omitted finish hl,hc]
  have h' : gadgetPegs T + (internal T.1).card + k < 4*m + l/2 + 2 := by exact_mod_cast h
  have := remote_bound finish
  omega

theorem terminal_sharp {k : ℕ} (hl : Even l)
    (hc : Fintype.card Q * (φ⁻¹)^l + φ + 1 + 3*k ≤ (2:ℝ)*m)
    (start : OneHole S) (play : ReflTransGen (Move G c) S T) (finish : Independent G c T) :
    pegs T + k ≤ 4*m + l/2 + 1 + G.indepNum :=
  terminal_from_upper hl hc finish (played_bound start play finish)

end Path

open EdgeLoss.Path

theorem after_sharp {l m k : ℕ} {Q : Type} [Fintype Q] {G : SimpleGraph Q} {c : Q}
    (hm : 3*k+3 ≤ 2*m) (hl : Even l) (hp : 2 ≤ l) (hc : G.Connected)
    (hln : Fintype.card Q * (φ⁻¹)^l + φ + 1 + 3*k ≤ (2:ℝ)*m) :
    F (board l m G c false) + k ≤ 4*m + l/2 + 1 + G.indepNum := by
  have hk : k ≤ 4*m + l/2 + 1 + G.indepNum := by omega
  rw [← Nat.le_sub_iff_add_le hk]
  apply F_le
  intro p h
  have hind := project_independent (finish_independent (board_connected (by omega) hc) h)
  obtain ⟨x,hj⟩ := h.1
  have hj' : Relation.ReflTransGen (Jump (board l m G c false)) (univ.erase x) p := by
    convert hj using 1
    ext
    simp
  rw [Nat.le_sub_iff_add_le hk, ← project_pegs]
  exact terminal_sharp hl hln (project_start x) (project_play hj') hind

theorem odd_loss_sharp {Q : Type} [Fintype Q] {G : SimpleGraph Q} {k m l : ℕ}
    (_hk : 0 < k) (hm : 3*k+3 ≤ 2*m) (hl : Even l) (hp : 2 ≤ l)
    (hln : Fintype.card Q * (φ⁻¹)^l + φ + 1 + 3*k ≤ (2:ℝ)*m)
    (hc : G.Connected) (hG : F G = G.indepNum)
    (h₀ : ∀ y : Q, ¬ G.IsIndepSet (↑(univ.erase y) : Set Q)) :
    ∃ c, Loss k (board l m G c true) := by
  obtain ⟨c, hb⟩ := before_odd_optimal m hl hp hc hG h₀
  refine ⟨c, board_connected (by omega) hc, bridge, bridge_mem, ?_⟩
  rw [delete_bridge]
  exact ⟨board_connected (by omega) hc, (after_sharp hm hl hp hc hln).trans hb⟩

/-- 遠端の盤ごとに接続点を一つ選ぶ。標識の付与には全ての盤で同じ
全単射を使うため、接続点の選択によらず元の標識付きグラフを復元できる。 -/
theorem lower_odd_sharp (k n m l N : ℕ) (hk : 0 < k) (hm : 3*k+3 ≤ 2*m) (hl : Even l) (hp : 2 ≤ l)
    (hln : (N:ℝ) * (φ⁻¹)^l + φ + 1 + 3*k ≤ (2:ℝ)*m) (he : n = 6*m + 3 + l + N) (hN : 3 ≤ N)
    (hcore : ∀ q : Core N, q.val.Connected ∧ F q.val = q.val.indepNum) :
    Nat.card (Core N) ≤ ED k n * n.factorial := by
  have hsize : Fintype.card (Node l m (Fin N)) = n := by
    rw [card_node, Fintype.card_fin, he]
  let e := Fintype.equivFinOfCardEq hsize
  have hex (q : Core N) : ∃ c, Loss k (board l m q.val c true) := by
    refine odd_loss_sharp hk hm hl hp ?_ (hcore q).1 (hcore q).2 ?_
    · rwa [Fintype.card_fin]
    · intro y
      convert core_first hN q y using 1
      have hd : (fun a b : Fin N => Classical.propDecidable (a = b)) =
          (inferInstance : DecidableEq (Fin N)) := Subsingleton.elim _ _
      rw [hd]
  choose c hc using hex
  let encode (q : Core N) : SimpleGraph (Fin n) :=
    (board l m q.val (c q) true).comap e.symm
  have inj : Function.Injective encode := by
    intro q r h
    apply Subtype.ext
    ext x y
    have hh : (encode q).Adj (e (sp (Path.core x))) (e (sp (Path.core y))) ↔
        (encode r).Adj (e (sp (Path.core x))) (e (sp (Path.core y))) := by rw [h]
    simpa only [encode, comap_adj, Equiv.symm_apply_apply, Gadget.core_adj] using hh
  apply classes_lower (S := exceptions k n) encode inj
  intro q
  exact ⟨encode q, rfl, (hc q).map_iso (Iso.comap e.symm _).symm⟩

#print axioms Path.played_bound
#print axioms Path.terminal_sharp
#print axioms odd_loss_sharp
#print axioms lower_odd_sharp

end EdgeLoss
end
