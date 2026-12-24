module

public import EdgeLoss.Odd

@[expose] public section

/-!
# 問題13　奇数長の道で必要な枝数と深さを減らす

最初に根が一つ空くと重みが一つ増えるが、その場合は最初の手で
少なくとも二つ失う。初期の空きが外にあるときも、幹が最初に変化する手で
一つ以上失う。終局で道に半数の駒が残る場合は、連続する二点ごとに
駒が一つある。両端の制約を使い、道で失う重みを φ 未満に抑える。
-/

noncomputable section
namespace EdgeLoss
open SimpleGraph Finset Relation Counting Gadget
open scoped goldenRatio Classical

namespace Path
variable {l m : ℕ} {Q : Type} [DecidableEq Q] [Fintype Q]
  {G : SimpleGraph Q} {c : Q} {S T : Board l m Q}

private theorem intact (h : OneHole S) (hs : 0 ≤ score S.2) (i : Index m) :
    (S.2 i).2.val = 0 := by
  have bound : score S.2 + 2 * ∑ j, ((S.2 j).2.val : ℤ) ≤ (holes S.2 : ℤ) := by
    unfold score holes
    rw [Nat.cast_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    simp only [w]
    have hb : (S.2 j).1.toNat ≤ 1 := by cases (S.2 j).1 <;> decide
    split <;> omega
  have hi : ((S.2 i).2.val : ℤ) ≤ ∑ j, ((S.2 j).2.val : ℤ) :=
    single_le_sum (f := fun j => ((S.2 j).2.val : ℤ)) (fun _ _ => by positivity) (mem_univ _)
  unfold OneHole at h
  omega

/-- Both hubs, the central vertex, every root and every leaf are occupied. -/
def IntactGadget (S : Board l m Q) : Prop :=
  (∀ o : Option Bool, Sum.inl o ∈ S.1) ∧
  ∀ i, (S.2 i).1 = true ∧ (S.2 i).2.val = 0

/-- The first disturbance of a full gadget costs at least one unit. -/
def Progress (S T : Board l m Q) : Prop :=
  potential T ≤ potential S ∧
  (IntactGadget S → IntactGadget T ∨ potential T + 1 ≤ potential S)

omit [Fintype Q] [DecidableEq Q] in
theorem Progress.trans {U : Board l m Q} (a : Progress S T) (b : Progress T U) :
    Progress S U := by
  refine ⟨b.1.trans a.1, fun hs => ?_⟩
  rcases a.2 hs with ht | ha
  · exact (b.2 ht).imp_right fun h => h.trans a.1
  exact Or.inr ((add_le_add_left b.1 1).trans ha)

omit [Fintype Q] [DecidableEq Q] in
private theorem trunk_pair {o : Option Bool} {v : V l Q} (a : Adj G c (.inl o) v) :
    2 ≤ weight (Sum.inl o : V l Q) + weight v := by
  cases o with
  | some b =>
    change 2 ≤ weight (hub b : V l Q) + _
    rw [weight_hub]
    exact le_add_of_nonneg_right ((pow_nonneg inv_pos_phi.le _).trans (depth_weight _))
  | none =>
    have he : depth v = 0 := by
      rcases a with a | a <;> cases a <;> simp [depth, *]
    have hv := depth_weight v
    rw [he,pow_zero] at hv
    change 2 ≤ weight (d : V l Q) + _
    rw [weight_d]
    linarith

omit [Fintype Q] in
theorem move_progress (j : Move G c S T) : Progress S T := by
  refine ⟨move_nonincrease j, ?_⟩
  rintro ⟨all,hb⟩
  cases j with
  | spine s B x y z a b xy xz yz hx hy hz =>
    have hxy : x ∉ insert y s := by simp [xy, hx]
    have h₁ : weight z ≤ 1 := by
      rcases z with z | (i | q)
      · have := all z
        simp [xz.symm,yz.symm,hz] at this
      · exact (weight_path i).le.trans
          (pow_le_one₀ inv_pos_phi.le (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le)
      · exact (weight_core q).le.trans
          (pow_le_one₀ inv_pos_phi.le (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le)
    by_cases ht : 2 ≤ weight x + weight y
    · right
      simp only [potential,sum_insert hxy,sum_insert hy,sum_insert hz]
      linarith
    refine Or.inl ⟨fun o => mem_insert_of_mem ?_,hb⟩
    have ax : Sum.inl o ≠ x := by
      rintro rfl
      exact ht (trunk_pair a)
    have ay : Sum.inl o ≠ y := by
      rintro rfl
      exact ht (by rw [add_comm]; exact trunk_pair a.symm)
    simpa [ax,ay] using all o
  | leafRootLeaf s B i => have := hb i; simp at this
  | leafRootHub s B i j k e h => exact (h (all _)).elim
  | hubRootLeaf s B i j k e h =>
    have := hb i
    simp at this
    omega
  | rootHubRoot s B i u j k ne _ hs => have := hb u; simp at this
  | rootHubD s B i j hs hd => exact (hd (by simpa [hub] using all none)).elim
  | dHubRoot s B i j hs hd => have := hb i; simp at this

theorem first_drop (h : OneHole S) (hs : 0 < score S.2)
    (j : Move G c S T) : potential T + 2 ≤ potential S := by
  have he : S.1 = univ := by
    have := score_le_holes S.2
    unfold OneHole at h
    exact univ_subset_iff.mp (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
  have all (x : V l Q) : x ∈ S.1 := he ▸ mem_univ _
  have hz := intact h hs.le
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
    (prog : Progress S T)
    (drop : 0 < score S.2 → S = T ∨ potential T + 2 ≤ potential S) :
    potential T ≤ 6 + (1 - (φ⁻¹)^l) * φ ^ 2 + Fintype.card Q * (φ⁻¹)^l := by
  have bound (s : Finset (V l Q)) : ∑ v ∈ s, weight v ≤ ∑ v : V l Q, weight v := by
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => ?_
    exact (pow_nonneg inv_pos_phi.le _).trans (depth_weight i)
  have hu : potential T ≤ 1 + ∑ v : V l Q, weight v := by
    have hm := prog.1
    have h₀ := bound S.1
    unfold potential
    rcases lt_trichotomy (score S.2) 0 with neg | zero | pos
    · have h₁ : (score S.2 : ℝ) ≤ -1 := by exact_mod_cast (show score S.2 ≤ -1 by omega)
      unfold potential at hm
      linarith
    · unfold potential at hm
      rw [zero, Int.cast_zero] at hm
      by_cases h : ∀ o : Option Bool, Sum.inl o ∈ S.1
      · have hi := intact start zero.ge
        have hb : IntactGadget S := by
          refine ⟨h,fun i => ⟨?_,hi i⟩⟩
          have hle : w (S.2 i).1 (S.2 i).2.val ≤ score S.2 := by
            refine single_le_sum (f := fun j => w (S.2 j).1 (S.2 j).2.val) ?_ (mem_univ i)
            intro j _
            cases e : (S.2 j).1 <;> simp [w,hi]
          cases e : (S.2 i).1 <;> simp [w,hi,e] at hle ⊢
          omega
        rcases prog.2 hb with ht | ht
        · exact (finish.spine (hub true) (ht.1 _) d (ht.1 _) (.inl (.trunk true))).elim
        unfold potential at ht
        rw [zero, Int.cast_zero] at ht
        linarith
      push Not at h
      obtain ⟨o,ho⟩ := h
      have h' := bound (insert (Sum.inl o) S.1)
      rw [sum_insert ho] at h'
      have hx : 1 ≤ weight (Sum.inl o : V l Q) := by
        cases o <;> norm_num [weight,depth]
      linarith
    · rcases drop pos with eq | hl
      · subst T
        have h₁ := score_le_holes S.2
        unfold OneHole at start
        have he : S.1 = univ :=
          univ_subset_iff.mp (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
        exact (finish.spine (hub true) (he ▸ mem_univ _) d (he ▸ mem_univ _)
          (.inl (.trunk true))).elim
      have hh := score_le_holes S.2
      have h₁ : (score S.2 : ℝ) ≤ 1 := by
        exact_mod_cast (show score S.2 ≤ 1 by unfold OneHole at start; omega)
      unfold potential at hl
      linarith
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool, Fintype.sum_sum_type] at hu
  change _ ≤ 1 + (weight (d : V l Q) + (weight (hub true : V l Q) + weight (hub false : V l Q)) +
    ((∑ i : Fin l, weight (path i : V l Q)) + (∑ q : Q, weight (core q : V l Q)))) at hu
  simp only [weight_d, weight_hub, weight_path, weight_core, sum_const, card_univ, nsmul_eq_mul,
    path_sum] at hu
  linarith

/-- A root hole initially adds one unit but the first jump costs at least two.
If the hole is outside the gadget, use the first jump touching it instead. -/
theorem played_bound (start : OneHole S) (play : ReflTransGen (Move G c) S T)
    (finish : Independent G c T) :
    potential T ≤ 6 + (1 - (φ⁻¹)^l) * φ ^ 2 + Fintype.card Q * (φ⁻¹)^l := by
  have progresses {U V : Board l m Q} (h : ReflTransGen (Move G c) U V) : Progress U V := by
    induction h with
    | refl => exact ⟨le_rfl,Or.inl⟩
    | tail _ step ih => exact ih.trans (move_progress step)
  apply played_bound_from start finish (progresses play)
  intro h
  rcases play.cases_head with eq | ⟨U,hj,hrest⟩
  · exact Or.inl eq
  exact Or.inr ((add_le_add_left (play_nonincrease hrest) 2).trans (first_drop start h hj))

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
    (hc : Fintype.card Q * (φ⁻¹)^l + φ + 3*k ≤ (2:ℝ)*m)
    (finish : Independent G c T)
    (hu : potential T ≤ 6 + (1 - (φ⁻¹)^l) * φ ^ 2 + Fintype.card Q * (φ⁻¹)^l) :
    pegs T + k ≤ 4*m + l/2 + 1 + G.indepNum := by
  rw [pegs_parts]
  have h : (gadgetPegs T : ℝ) + (internal T.1).card + k <
      4*m + (↑(l/2 : ℕ) : ℝ) + 2 := by
    linarith only [terminal_path finish,hu,omitted finish hl,hc]
  have h' : gadgetPegs T + (internal T.1).card + k < 4*m + l/2 + 2 := by exact_mod_cast h
  have := remote_bound finish
  omega

theorem terminal_sharp {k : ℕ} (hl : Even l)
    (hc : Fintype.card Q * (φ⁻¹)^l + φ + 3*k ≤ (2:ℝ)*m)
    (start : OneHole S) (play : ReflTransGen (Move G c) S T) (finish : Independent G c T) :
    pegs T + k ≤ 4*m + l/2 + 1 + G.indepNum :=
  terminal_from_upper hl hc finish (played_bound start play finish)

end Path

open EdgeLoss.Path

theorem after_sharp {l m k : ℕ} {Q : Type} [Fintype Q] {G : SimpleGraph Q} {c : Q}
    (hm : 3*k+2 ≤ 2*m) (hl : Even l) (hp : 2 ≤ l) (hc : G.Connected)
    (hln : Fintype.card Q * (φ⁻¹)^l + φ + 3*k ≤ (2:ℝ)*m) :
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
    (_hk : 0 < k) (hm : 3*k+2 ≤ 2*m) (hl : Even l) (hp : 2 ≤ l)
    (hln : Fintype.card Q * (φ⁻¹)^l + φ + 3*k ≤ (2:ℝ)*m)
    (hc : G.Connected) (hG : F G = G.indepNum)
    (h₀ : ∀ y : Q, ¬ G.IsIndepSet (↑(univ.erase y) : Set Q)) :
    ∃ c, Loss k (board l m G c true) := by
  obtain ⟨c, hb⟩ := before_odd_optimal m hl hp hc hG h₀
  refine ⟨c, board_connected (by omega) hc, bridge, bridge_mem, ?_⟩
  rw [delete_bridge]
  exact ⟨board_connected (by omega) hc, (after_sharp hm hl hp hc hln).trans hb⟩

/-- 遠端の盤ごとに接続点を一つ選ぶ。標識の付与には全ての盤で同じ
全単射を使うため、接続点の選択によらず元の標識付きグラフを復元できる。 -/
theorem lower_odd (k n m l N : ℕ) (hk : 0 < k) (hm : 3*k+2 ≤ 2*m) (hl : Even l) (hp : 2 ≤ l)
    (hln : (N:ℝ) * (φ⁻¹)^l + φ + 3*k ≤ (2:ℝ)*m) (he : n = 6*m + 3 + l + N) (hN : 3 ≤ N)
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

/-- 従来の枝数と重みの条件からも同じ個数の下界を得る。 -/
theorem lower_odd_sharp (k n m l N : ℕ) (hk : 0 < k) (hm : 3*k+3 ≤ 2*m) (hl : Even l) (hp : 2 ≤ l)
    (hln : (N:ℝ) * (φ⁻¹)^l + φ + 1 + 3*k ≤ (2:ℝ)*m) (he : n = 6*m + 3 + l + N) (hN : 3 ≤ N)
    (hcore : ∀ q : Core N, q.val.Connected ∧ F q.val = q.val.indepNum) :
    Nat.card (Core N) ≤ ED k n * n.factorial :=
  lower_odd k n m l N hk (by omega) hl hp (by linarith) he hN hcore

#print axioms Path.played_bound
#print axioms Path.terminal_sharp
#print axioms odd_loss_sharp
#print axioms lower_odd
#print axioms lower_odd_sharp

end EdgeLoss
end
