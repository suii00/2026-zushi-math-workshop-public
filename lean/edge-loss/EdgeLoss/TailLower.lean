module

public import EdgeLoss.LossTail

@[expose] public section

/-!
# Lower tail estimate uniform up to a linear loss

Normalize by classes admitting at least one losing deletion. The
upper bound for this denominator needs only the case k = 1. Beyond
the construction range we use existence up to the actual maximum.
-/

namespace EdgeLoss
open Real Filter
open scoped goldenRatio Topology

private lemma one_offset : depthOffset 1 - 3/4 ≤ 51/2 := by
  have hv : (1618:ℝ)/1000 ≤ φ := by nlinarith [one_lt_goldenRatio,goldenRatio_sq]
  have hl : logb φ 51000 ≤ 23 := by
    apply (logb_le_iff_le_rpow one_lt_goldenRatio (by norm_num)).mpr
    rw [show (23:ℝ) = ((23:ℕ):ℝ) by norm_num,rpow_natCast]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hv _)
  norm_num [depthOffset,buffer,L,logb_pow,logb_self_eq_one one_lt_goldenRatio]
  rw [← goldenRatio_sq,logb_pow,logb_self_eq_one one_lt_goldenRatio]
  push_cast
  linarith

/-- No dependence on a fixed loss threshold in the choice of n. -/
theorem tail_lower_explicit :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → 9*(k:ℝ) + 2*L n ≤ n →
      (2:ℝ)^(-(9*(k:ℝ)+39)*n) ≤ (ED k n : ℝ) / ED 1 n := by
  have hl : Tendsto L atTop atTop :=
    (tendsto_logb_atTop one_lt_goldenRatio).comp tendsto_natCast_atTop_atTop
  filter_upwards [uniform_parity,uniform_bounds,class_bits,hl.eventually (eventually_ge_atTop 2),
    (sharp_error.add upper_error).eventually (gt_mem_nhds (by norm_num : (0:ℝ)+0 < 1/2)),
    eventually_gt_atTop 0] with n hp hu hi hL he hn
  intro k hk hr
  have h₁ : ((1:ℕ):ℝ) ≤ L n / 2 := by push_cast; linarith
  obtain ⟨ha,_,ha'⟩ := hu 1 one_pos h₁
  obtain ⟨hb,hb'⟩ := hp k hk hr
  have hc : parityCost k ≤ 11 := by
    unfold parityCost
    split
    · norm_num
    · exact sub_le_self _ (logb_nonneg one_lt_goldenRatio (by linarith [goldenRatio_lt_two]))
  have hoff := (ceiling_bounds one_pos h₁).2.trans one_offset
  change (1 + 10*D n^2)/n + 48*D n^2/n < 1/2 at he
  have h : -(9*(k:ℝ)+39) ≤ remainder k n - remainder 1 n := by
    linarith only [ha',hb',hc,hoff,he]
  have := hi.1
  apply (le_logb_iff_rpow_le (by norm_num) (by positivity)).mp
  unfold remainder at h
  rw [logb_div (by positivity) (by positivity),logb_div (by positivity) (by positivity)] at h
  rw [logb_div (by positivity) (by positivity)]
  field_simp at h
  linarith only [h]

theorem tail_lower :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 39 ≤ k → 9*(k:ℝ) + 2*L n ≤ n →
      (2:ℝ)^(-10*(k:ℝ)*n) ≤ (ED k n : ℝ) / ED 1 n := by
  filter_upwards [tail_lower_explicit] with n h
  intro k hk hr
  refine le_trans ?_ (h k (by omega) hr)
  exact rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (by linarith [show (39:ℝ) ≤ k by exact_mod_cast hk])
      (Nat.cast_nonneg n))

/-- A nonempty tail has at least one class among at most 2^(n choose 2)
classes. This suffices beyond the range of the odd-length construction. -/
private theorem last_range {k n : ℕ} (hk : 0 < k) (ha : k ≤ maxLoss n)
    (hp : 0 < ED 1 n) (hn : (n:ℝ) ≤ 18*(k:ℝ)) :
    (2:ℝ)^(-(9*(k:ℝ)+39)*n) ≤ (ED k n : ℝ) / ED 1 n := by
  obtain ⟨G,hG⟩ := (le_maxLoss_iff hk).mp ha
  have hpos : 0 < ED k n :=
    Nat.card_pos_iff.mpr ⟨⟨⟨Counting.toClass G,G,rfl,hG⟩⟩,inferInstance⟩
  have hlo : (1:ℝ) ≤ ED k n := by exact_mod_cast hpos
  have h : ED 1 n ≤ 2^n.choose 2 := by
    rw [← Counting.labelled,← Nat.card_eq_fintype_card]
    exact (Nat.card_le_card_of_injective (fun c : exceptions 1 n => c.val) Subtype.val_injective).trans
      (Nat.card_le_card_of_surjective _ Counting.toClass_surjective)
  have h' : (ED 1 n : ℝ) ≤ (2:ℝ)^n.choose 2 := by exact_mod_cast h
  have hb : ((n.choose 2:ℕ):ℝ) ≤ (9*(k:ℝ)+39)*n := by
    rw [Nat.cast_choose_two]
    nlinarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) n)]
  rw [neg_mul,rpow_neg (by norm_num : (0:ℝ) ≤ 2),← one_div]
  refine div_le_div₀ (Nat.cast_nonneg _) hlo (Nat.cast_pos.mpr hp) ?_
  exact h'.trans (by rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le (by norm_num) hb)

/-- Beyond the range 9k + 2L ≤ n, we have n ≤ 18k for all sufficiently
large n. The same lower bound therefore holds up to the maximum loss. -/
theorem tail_lower_all_explicit :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → k ≤ maxLoss n →
      (2:ℝ)^(-(9*(k:ℝ)+39)*n) ≤ (ED k n : ℝ) / ED 1 n := by
  filter_upwards [tail_lower_explicit,scales,conditional_paired,eventually_ge_atTop 16]
    with n h hs hp hn
  intro k hk ha
  by_cases hr : 9*(k:ℝ) + 2*L n ≤ n
  · exact h k hk hr
  refine last_range hk ha hp.1 ?_
  nlinarith [hs.2.2.2.1,sq_nonneg (L n - 4),show (16:ℝ) ≤ n by exact_mod_cast hn]

theorem tail_lower_all :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 39 ≤ k → k ≤ maxLoss n →
      (2:ℝ)^(-10*(k:ℝ)*n) ≤ (ED k n : ℝ) / ED 1 n := by
  filter_upwards [tail_lower_all_explicit] with n h
  intro k hk ha
  refine le_trans ?_ (h k (by omega) ha)
  exact rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (by linarith [show (39:ℝ) ≤ k by exact_mod_cast hk])
      (Nat.cast_nonneg n))

#print axioms tail_lower_explicit
#print axioms tail_lower
#print axioms tail_lower_all_explicit
#print axioms tail_lower_all
end EdgeLoss
