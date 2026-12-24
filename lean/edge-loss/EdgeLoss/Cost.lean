module

public import Mathlib

@[expose] public section

/-!
# 問題13　外部の消去費用と深さ

第21巡「When one edge matters in fool's solitaire」第2・3・5節の数値部分。
深さ1の点が `u` 個、深さ2以上の点が `s` 個あるとする。後者の深さは
添字0からの列 `d` で与え、添字 `s` 以降は使わない。予算不足から深い点の
個数の下界を導き、数え上げから得る条件の下で最大深さを評価する。
実際の跳躍の存在や、条件に反する同型類の割合は別の議論を要する。
-/

namespace EdgeLoss.Cost

open Filter Finset Real
open scoped goldenRatio

/-- 一つの点の占有状態を設定する際の再帰的な費用上界。 -/
def M : ℕ → ℕ
  | 0 => 2
  | 1 => 5
  | j + 2 => M (j + 1) + M j + 2

private theorem phi_ge : (3 : ℝ) / 2 ≤ φ := by
  nlinarith [goldenRatio_sq, one_lt_goldenRatio]

theorem cost_bound (j : ℕ) : (M j : ℝ) + 2 ≤ 5 * φ ^ j := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [M]
  | one =>
    norm_num [M]
    linarith [phi_ge]
  | more j h₀ h₁ =>
    rw [M]
    push_cast
    linarith [goldenRatio_pow_sub_goldenRatio_pow j]

/-- 6手の準備と各頂点の呼出しの合計を予算式で抑える。 -/
theorem total_cost_bound {V : Type*} (S : Finset V) (d : V → ℕ) :
    ((6 + ∑ v ∈ S, M (d v) : ℕ) : ℝ) ≤ 6 + 5 * ∑ v ∈ S, φ ^ (d v) := by
  push_cast
  rw [mul_sum]
  gcongr with v
  linarith [cost_bound (d v)]

/-- 添字は0始まり。深さ2から途中の各深さが現れるときの上界。 -/
theorem depth_sum_bound {s : ℕ} {d : ℕ → ℕ} (hd : ∀ i < s, d i ≤ i + 2) :
    ∑ i ∈ range s, φ ^ (d i) ≤ φ ^ (s + 3) := by
  induction s with
  | zero =>
    rw [sum_range_zero]
    exact pow_nonneg goldenRatio_pos.le _
  | succ s ih =>
    rw [sum_range_succ]
    have hlast := pow_le_pow_right₀ one_lt_goldenRatio.le (hd s (by omega))
    have hsum := ih (fun i hi => hd i (by omega))
    linarith [goldenRatio_pow_sub_goldenRatio_pow (s + 2)]

/-- 予算 `b = ⌊⌊n/100⌋/100⌋` の丸めと深さ1の全費用を吸収する。 -/
theorem deep_weight_tight :
    ∀ᶠ n : ℕ in atTop, ∀ (s u : ℕ) (w : ℝ),
      (s : ℝ) + u ≤ 2 * logb φ n →
      ((n / 100 / 100 : ℕ) : ℝ) < 6 + 5 * ((u : ℝ) * φ + w) →
      (n : ℝ) ≤ 51000 * w := by
  have small := (isLittleO_logb_id_atTop (b := φ)).def
    (show (0 : ℝ) < 1 / 80000000 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually small,
    eventually_ge_atTop 28000000] with n hlog hn
  rw [id_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hlog
  have hsize : (28000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hfloor : (n : ℝ) ≤ 10000 * ((n / 100 / 100 : ℕ) : ℝ) + 10000 := by
    exact_mod_cast (show n ≤ 10000 * (n / 100 / 100) + 10000 by omega)
  intro s u w ht hfail
  have hu := mul_le_mul_of_nonneg_left goldenRatio_lt_two.le (Nat.cast_nonneg (α := ℝ) u)
  linarith [le_abs_self (logb φ n), Nat.cast_nonneg (α := ℝ) s]

theorem deep_weight :
    ∀ᶠ n : ℕ in atTop, ∀ (s u : ℕ) (w : ℝ),
      (s : ℝ) + u ≤ 2 * logb φ n →
      ((n / 100 / 100 : ℕ) : ℝ) < 6 + 5 * ((u : ℝ) * φ + w) →
      (n : ℝ) ≤ 100000 * w := by
  filter_upwards [deep_weight_tight, eventually_gt_atTop 0] with n h hn
  intro s u w ht hf
  linarith [h s u w ht hf,Nat.cast_pos (α := ℝ) |>.mpr hn]

theorem deep_bound :
    ∀ᶠ n : ℕ in atTop, ∀ (s u : ℕ) (d : ℕ → ℕ),
      (∀ i < s, d i ≤ i + 2) →
      (s : ℝ) + u ≤ 2 * logb φ n →
      ((n / 100 / 100 : ℕ) : ℝ) <
        6 + 5 * ((u : ℝ) * φ + ∑ i ∈ range s, φ ^ (d i)) →
      logb φ n - (logb φ 100000 + 3) ≤ s := by
  filter_upwards [deep_weight, eventually_gt_atTop 0] with n hweight hn
  intro s u d hd ht hfail
  have h : (n : ℝ) ≤ 100000 * φ ^ (s + 3) := by
    exact (hweight s u _ ht hfail).trans
      (mul_le_mul_of_nonneg_left (depth_sum_bound hd) (by norm_num))
  have hlog := logb_le_logb_of_le one_lt_goldenRatio (Nat.cast_pos.mpr hn) h
  rw [logb_mul (by norm_num) (pow_ne_zero _ goldenRatio_ne_zero),
    logb_pow, logb_self_eq_one one_lt_goldenRatio] at hlog
  push_cast at hlog
  linarith

/-- 最初の `r - 1` 項の後に残る `s + 1 - r` 項は全て深さ `r` と見積もる。 -/
theorem depth_sum_max_bound {s r : ℕ} {d : ℕ → ℕ}
    (hd : ∀ i < s, d i ≤ i + 2) (hmax : ∀ i < s, d i ≤ r)
    (hr : 1 ≤ r) (hrs : r ≤ s + 1) :
    ∑ i ∈ range s, φ ^ (d i) ≤ (((s + 1 - r : ℕ) : ℝ) + φ ^ 2) * φ ^ r := by
  have hprefix := depth_sum_bound (s := r - 1) (d := d)
    (fun i hi => hd i (by omega))
  rw [show r - 1 + 3 = r + 2 by omega, pow_add] at hprefix
  have htail : ∑ i ∈ range (s + 1 - r), φ ^ (d (r - 1 + i)) ≤
      ((s + 1 - r : ℕ) : ℝ) * φ ^ r := by
    calc
      _ ≤ ∑ _i ∈ range (s + 1 - r), φ ^ r := by
        apply sum_le_sum
        intro i hi
        rw [mem_range] at hi
        exact pow_le_pow_right₀ one_lt_goldenRatio.le (hmax _ (by omega))
      _ = _ := by simp
  have hsplit := sum_range_add (fun i => φ ^ (d i)) (r - 1) (s + 1 - r)
  rw [show r - 1 + (s + 1 - r) = s by omega] at hsplit
  rw [hsplit]
  linarith

private theorem phi_log_ge : (1 : ℝ) / 3 ≤ log φ := by
  have hinv : φ⁻¹ ≤ 2 / 3 := by
    apply inv_le_of_inv_le₀ (by norm_num)
    norm_num
    linarith [phi_ge]
  linarith [one_sub_inv_le_log_of_pos goldenRatio_pos]

/-- `log x ≤ x - 1` を `x = (z + 3) / 6` に適用して対数を一次式で抑える。 -/
theorem log_duplicates_le {z : ℝ} (hz : 0 ≤ z) :
    logb φ (z + 3) ≤ logb φ 6 + z / 2 := by
  have h : logb φ ((z + 3) / 6) ≤ z / 2 := by
    rw [logb, div_le_iff₀ (log_pos one_lt_goldenRatio)]
    have hlog := log_le_sub_one_of_pos (show 0 < (z + 3) / 6 by positivity)
    linarith [mul_le_mul_of_nonneg_left phi_log_ge hz]
  rw [logb_div (by positivity) (by norm_num)] at h
  linarith

/-- 第5節で `s + 3u/4 ≤ L+A` を満たす場合の一様な誤差。 -/
noncomputable def shape_error (A : ℝ) : ℝ :=
  2 * (A + 1 + logb φ 100000 + logb φ 6)

/-- 最大深さの誤差と道から外れる点の個数を同じ定数で抑える。
`r` は最大深さを想定する。実際には深さが全て `r` 以下で
`1 ≤ r ≤ s + 1` なら十分。 -/
theorem shape_bound :
    ∀ᶠ n : ℕ in atTop, ∀ (s u r : ℕ) (d : ℕ → ℕ) (A : ℝ),
      0 ≤ A → (∀ i < s, d i ≤ i + 2) → (∀ i < s, d i ≤ r) →
      1 ≤ r → r ≤ s + 1 →
      (s : ℝ) + u ≤ 2 * logb φ n →
      ((n / 100 / 100 : ℕ) : ℝ) <
        6 + 5 * ((u : ℝ) * φ + ∑ i ∈ range s, φ ^ (d i)) →
      (s : ℝ) + 3 / 4 * u ≤ logb φ n + A →
      |(r : ℝ) - logb φ n| ≤ shape_error A ∧
      (s : ℝ) + u - r ≤ shape_error A := by
  filter_upwards [deep_weight, eventually_gt_atTop 0] with n hweight hn
  intro s u r d A hA hd hmax hr hrs ht hfail htyp
  let z : ℝ := ((s + 1 - r : ℕ) : ℝ)
  have hz : 0 ≤ z := Nat.cast_nonneg _
  have hz_eq : z = (s : ℝ) + 1 - r := by
    unfold z
    rw [Nat.cast_sub hrs]
    push_cast
    rfl
  have h : (n : ℝ) ≤ 100000 * ((z + 3) * φ ^ r) := by
    refine (hweight s u _ ht hfail).trans (mul_le_mul_of_nonneg_left
      ((depth_sum_max_bound hd hmax hr hrs).trans ?_) (by norm_num))
    exact mul_le_mul_of_nonneg_right
      (add_le_add (le_refl z) (by linarith [goldenRatio_sq, goldenRatio_lt_two]))
      (pow_nonneg goldenRatio_pos.le _)
  have hlog := logb_le_logb_of_le one_lt_goldenRatio (Nat.cast_pos.mpr hn) h
  have hpow := pow_pos goldenRatio_pos r
  rw [logb_mul (by norm_num) (by positivity), logb_mul (by positivity) hpow.ne',
    logb_pow, logb_self_eq_one one_lt_goldenRatio] at hlog
  have hdup := log_duplicates_le hz
  have hu := Nat.cast_nonneg (α := ℝ) u
  have hc := logb_nonneg one_lt_goldenRatio (show (1 : ℝ) ≤ 100000 by norm_num)
  have hc' := logb_nonneg one_lt_goldenRatio (show (1 : ℝ) ≤ 6 by norm_num)
  unfold shape_error
  rw [abs_le]
  constructor
  · constructor <;> linarith
  · linarith

#print axioms EdgeLoss.Cost.cost_bound
#print axioms EdgeLoss.Cost.total_cost_bound
#print axioms EdgeLoss.Cost.depth_sum_bound
#print axioms EdgeLoss.Cost.deep_weight
#print axioms EdgeLoss.Cost.deep_bound
#print axioms EdgeLoss.Cost.depth_sum_max_bound
#print axioms EdgeLoss.Cost.shape_bound

end EdgeLoss.Cost
