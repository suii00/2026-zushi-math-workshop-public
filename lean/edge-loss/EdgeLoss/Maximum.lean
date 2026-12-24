module

public import EdgeLoss.Construction
public import EdgeLoss.Exceptional
public import EdgeLoss.Dense

@[expose] public section

/-!
# 問題13　一辺の削除による最大損失

第21巡「When one edge matters in fool's solitaire」第1節の最大損失に関する主張。
下界にも第4節の道を持つ構成を使い、損失幅 k を頂点数の 1/100 まで大きくする。
同じパラメータの選択は固定した k に対する頻度の下界にも使える。
-/

namespace EdgeLoss

open Filter Finset
open scoped Classical

/-- 枝を `m = 3*k+8` 本ずつとり、内部頂点数 `l` を奇数に丸める。
遠端の盤には任意に指定した定数以上の頂点が残る。 -/
theorem construction_parameters (N₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ n/100 →
      ∃ m l N : ℕ, 3*k+8 ≤ 2*m ∧ Odd l ∧ L n + 4 ≤ (l : ℝ)+1 ∧
        n = 6*m+3+l+N ∧ 2 ≤ N ∧ N₀ ≤ N ∧
        (n : ℝ) - N ≤ L n + (18*k+60 : ℝ) := by
  filter_upwards [scales, eventually_ge_atTop (4*N₀+1024)] with n hs hn
  obtain ⟨_,hL,_,hsq,_,_⟩ := hs
  intro k hk
  let m := 3*k+8
  let l := 2 * ⌈(L n+4)/2⌉₊ + 1
  let d := 6*m+3+l
  have hk' : (100 : ℝ)*k ≤ n := by exact_mod_cast (show 100*k ≤ n by omega)
  have hn' : (4 : ℝ)*N₀+1024 ≤ n := by exact_mod_cast hn
  have hlo : L n + 4 ≤ (l : ℝ)+1 := by
    unfold l
    push_cast
    linarith [Nat.le_ceil ((L n+4)/2)]
  have hhi : (d : ℝ) ≤ L n + (18*k+60 : ℝ) := by
    unfold d m l
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (L n+4)/2 by positivity)]
  have hsize : d + N₀ + 2 ≤ n := by
    have h : (d : ℝ) + N₀ + 2 ≤ n := by
      nlinarith only [hhi, hn', hk', hsq, sq_nonneg (L n - 2), Nat.cast_nonneg (α := ℝ) N₀]
    exact_mod_cast h
  refine ⟨m,l,n-d,by unfold m; omega, ⟨_,rfl⟩,hlo,?_,by omega,by omega,?_⟩
  · exact (Nat.add_sub_of_le (by omega : d ≤ n)).symm
  · rw [Nat.cast_sub (by omega : d ≤ n), sub_sub_cancel]
    exact hhi

/-- どの盤でも、失う駒の数は頂点数以下。 -/
theorem loss_le_order {n k : ℕ} {G : SimpleGraph (Fin n)} (h : Loss k G) : k ≤ n := by
  obtain ⟨_,_,_,_,hle⟩ := h
  have hu : F G ≤ n := F_le fun p _ => by simpa using card_le_univ p
  omega

/-- 全ての十分大きい頂点数で、頂点数に比例する損失を持つ盤が存在する。 -/
theorem maximum_lower :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), Loss (n/100) G := by
  obtain ⟨N₀,hgood⟩ := eventually_atTop.mp (typical_core.and many_cores)
  filter_upwards [construction_parameters N₀] with n h
  obtain ⟨m,l,N,hm,hl,hln,he,hN,hN₀,_⟩ := h (n/100) le_rfl
  obtain ⟨hcore,hcount⟩ := hgood N hN₀
  have hED := lower_construct (n/100) n m l N hm hl hln he hN hcore
  have hpos : 0 < ED (n/100) n := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, zero_mul] at hED
    exact (Nat.two_pow_pos _).not_ge (by omega : 2 ^ N.choose 2 ≤ 0)
  obtain ⟨q⟩ := (Nat.card_pos_iff.mp hpos).1
  obtain ⟨G,_,hG⟩ := q.property
  exact ⟨G,hG⟩


/-- 損失の最大値。正の損失が一度もなければ 0 とする。
`loss_le_order` により頂点数を超える候補を除いてよい。 -/
noncomputable def maxLoss (n : ℕ) : ℕ :=
  ((range (n+1)).filter fun k => ∃ G : SimpleGraph (Fin n), Loss k G).sup id

theorem Loss.le_maxLoss {n k : ℕ} {G : SimpleGraph (Fin n)} (h : Loss k G) :
    k ≤ maxLoss n :=
  le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (loss_le_order h)),
    ⟨G,h⟩⟩)

theorem maxLoss_le (n : ℕ) : maxLoss n ≤ n := by
  apply Finset.sup_le
  intro k hk
  obtain ⟨G,hG⟩ := (mem_filter.mp hk).2
  exact loss_le_order hG

/-- 正の閾値について、最大値の定義と実際の盤の存在が一致する。 -/
theorem le_maxLoss_iff {n k : ℕ} (hk : 0 < k) :
    k ≤ maxLoss n ↔ ∃ G : SimpleGraph (Fin n), Loss k G := by
  refine ⟨?_,fun ⟨_,h⟩ => h.le_maxLoss⟩
  intro h
  let s := (range (n+1)).filter fun j => ∃ G : SimpleGraph (Fin n), Loss j G
  change k ≤ s.sup id at h
  have hn : s.Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty.mp h', sup_empty, Nat.bot_eq_zero] at h
    omega
  obtain ⟨j,hj,he⟩ := exists_mem_eq_sup _ hn id
  obtain ⟨G,hc,e,heG,hd,hl⟩ := (mem_filter.mp hj).2
  rw [he,id_eq] at h
  exact ⟨G,hc,e,heG,hd,(Nat.add_le_add_left h _).trans hl⟩

open Asymptotics

/-- 一辺削除による最大損失は頂点数と同じオーダー。 -/
theorem maximum_theta :
    (fun n : ℕ => (maxLoss n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) := by
  constructor
  · refine isBigO_iff.mpr ⟨1, Eventually.of_forall fun n => ?_⟩
    simpa using maxLoss_le n
  · refine isBigO_iff.mpr ⟨200, ?_⟩
    filter_upwards [maximum_lower, eventually_ge_atTop 100] with n h hn
    obtain ⟨G,hG⟩ := h
    have := hG.le_maxLoss
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (show n ≤ 200 * maxLoss n by omega)

#print axioms EdgeLoss.construction_parameters
#print axioms EdgeLoss.loss_le_order
#print axioms EdgeLoss.maximum_lower
#print axioms EdgeLoss.le_maxLoss_iff
#print axioms EdgeLoss.maximum_theta

end EdgeLoss
