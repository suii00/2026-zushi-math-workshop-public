module

public import EdgeLoss.Phase

@[expose] public section

/-!
## 問題 13　損失の閾値が増えるときの下界

偶奇ごとの二つの長さ補正だけで済むため、構成に必要な頂点数の
条件を満たす全ての k に対して一様に評価できる。元の固定 k の
下界と同様に、丸め誤差は構成に由来する。
-/

namespace EdgeLoss
open Real Filter
open scoped goldenRatio

/-- The explicit rounding term remains valid for growing k. -/
theorem uniform_phase :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → 9*(k:ℝ) + 2*L n ≤ n →
      0 < ED k n ∧
      -(9*(k:ℝ) + parityCost k) - rounding (parityShift k) n -
        (1 + 10*D n^2)/n ≤ remainder k n := by
  filter_upwards [phase_range 2, phase_range (-logb φ (3-φ))] with n ho he
  intro k hk hr
  let b := (3*k+3)/2
  have hb : 3*k+2 ≤ 2*b := by unfold b; omega
  have hb' : 6*(b:ℝ) ≤ 9*(k:ℝ)+12 := by
    exact_mod_cast (show 6*b ≤ 9*k+12 by unfold b; omega)
  have room : 6*(b:ℝ)+2*L n ≤ n+12 := by linarith
  obtain ⟨ha,hcost⟩ := parity_parameters k
  rw [← hcost,neg_add,← sub_eq_add_neg]
  by_cases h : Even k
  · rw [parityShift, ite_eq_left h] at ha ⊢
    exact ho k b hk hb ha room
  · rw [parityShift, ite_eq_right h] at ha ⊢
    exact he k b hk hb ha room

/-- At worst the choice of an even internal length costs two more
vertices. The threshold on n here is independent of k. -/
theorem uniform_parity :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → 9*(k:ℝ) + 2*L n ≤ n →
      0 < ED k n ∧
      -(9*(k:ℝ) + parityCost k) - 2 - (1 + 10*D n^2)/n ≤ remainder k n := by
  filter_upwards [uniform_phase, rounding_bounds 2,
    rounding_bounds (-logb φ (3-φ))] with n h ho he
  intro k hk hr
  obtain ⟨hp,hl⟩ := h k hk hr
  have hm : rounding (parityShift k) n < 2 := by
    unfold parityShift
    split
    · exact ho.2
    · exact he.2
  exact ⟨hp,by linarith⟩

/-- A simpler bound for all positive thresholds up to the golden logarithm. -/
theorem uniform_lower :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ) ≤ L n →
      0 < ED k n ∧ -(9*(k:ℝ)+13) - (1+10*D n^2)/n ≤ remainder k n := by
  filter_upwards [uniform_parity, scales, eventually_ge_atTop 121] with n h hs hn
  intro k hk hl
  have hn' : (121:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 9*(k:ℝ)+2*L n ≤ n := by
    nlinarith [hs.2.2.2.1, sq_nonneg (L n - 11)]
  have hc : parityCost k ≤ 11 := by
    unfold parityCost
    split
    · norm_num
    · exact sub_le_self _ (logb_nonneg one_lt_goldenRatio (by linarith [goldenRatio_lt_two]))
  obtain ⟨hp,hm⟩ := h k hk hr
  exact ⟨hp,by linarith⟩

/-- A single witness suffices at the largest threshold in the uniform range. -/
theorem maxLoss_floor :
    ∀ᶠ n : ℕ in atTop, ⌊((n:ℝ) - 2*L n)/9⌋₊ ≤ maxLoss n := by
  filter_upwards [uniform_parity, scales] with n h hs
  let k := ⌊((n:ℝ) - 2*L n)/9⌋₊
  by_cases hk : 0 < k
  · have hf : (k:ℝ) ≤ ((n:ℝ) - 2*L n)/9 :=
      Nat.floor_le (by linarith [hs.2.2.2.2.2,hs.2.2.1])
    have hp := (h k hk (by linarith)).1
    obtain ⟨c⟩ := (Nat.card_pos_iff.mp hp).1
    obtain ⟨G,_,hG⟩ := c.property
    exact hG.le_maxLoss
  · exact (Nat.eq_zero_of_not_pos hk).le.trans (Nat.zero_le _)

open scoped Topology

theorem maxLoss_liminf :
    (1:ℝ)/9 ≤ liminf (fun n : ℕ => (maxLoss n : ℝ)/n) atTop := by
  have hL : Tendsto (fun n : ℕ => L n / n) atTop (𝓝 0) :=
    (isLittleO_logb_id_atTop (b := φ)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : Tendsto (fun n : ℕ => (1 - 2*(L n / n))/9 - 1/n) atTop (𝓝 (1/9 : ℝ)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub (hL.const_mul 2)).div_const 9).sub
      tendsto_one_div_atTop_nhds_zero_nat
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (maxLoss n : ℝ)/n) := by
    refine ⟨1,eventually_map.mpr ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_one (by positivity : 0 < (n:ℝ))).mpr (Nat.cast_le.mpr (maxLoss_le n))
  refine hl.liminf_eq.ge.trans (liminf_le_liminf ?_ hl.isBoundedUnder_ge hu.isCoboundedUnder_ge)
  filter_upwards [maxLoss_floor, eventually_gt_atTop 0] with n h hn
  have hf := (Nat.lt_floor_add_one (((n:ℝ)-2*L n)/9)).trans_le (add_le_add_left
    (Nat.cast_le.mpr h) 1)
  change (1 - 2*(L n / n))/9 - 1/n ≤ (maxLoss n : ℝ)/n
  field_simp
  linarith

#print axioms maxLoss_floor
#print axioms maxLoss_liminf
#print axioms uniform_phase
#print axioms uniform_parity
#print axioms uniform_lower

end EdgeLoss
