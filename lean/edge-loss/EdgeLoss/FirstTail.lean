module

public import EdgeLoss.FullTail

@[expose] public section

/-!
# The remaining threshold

Omit.md proves the input for k = 2 by a combinatorial argument and
finite enumeration. This file isolates that hypothesis. It checks both
the uniform conclusion and the failure of the upper bound at k = 1.
-/

namespace EdgeLoss
open Real Filter Counting

theorem first_tail_of_two
    (two : ∀ᶠ n : ℕ in atTop, (ED 2 n : ℝ) / ED 1 n ≤ 2 ^ (-(n:ℝ))) :
    ∀ᶠ n : ℕ in atTop, 0 < ED 1 n ∧
      (∀ k : ℕ, 0 < k →
        ((ED k n : ℝ) / ED 1 n ≤ 2 ^ (-(k:ℝ)*n/10^18) ↔ 2 ≤ k)) ∧
      ∀ k : ℕ, 0 < k → k ≤ maxLoss n →
        (2:ℝ)^(-(9*(k:ℝ)+39)*n) ≤ (ED k n : ℝ) / ED 1 n := by
  filter_upwards [two,tail_upper_all,tail_lower_all_explicit,conditional_reserve,
    eventually_gt_atTop 0] with n h₂ hu hl hp hn
  refine ⟨hp.1, ?_, hl⟩
  intro k hk
  constructor
  · intro h
    by_contra! he
    have : k = 1 := by omega
    subst k
    have hpos := hp.1
    rw [div_self (by positivity), Nat.cast_one] at h
    have ht : (2:ℝ)^(-(1:ℝ)*n/10^18) < 1 := by
      apply rpow_lt_one_of_one_lt_of_neg (by norm_num)
      have : 0 < (n:ℝ) := by positivity
      linarith
    exact (not_lt.mpr h) ht
  · intro hk₂
    by_cases hbig : 35 ≤ k
    · exact hu k hbig
    have he : (ED k n : ℝ) ≤ ED 2 n := by exact_mod_cast ed_antitone n hk₂
    refine (div_le_div_of_nonneg_right he (by positivity)).trans (h₂.trans ?_)
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have hlk : (k:ℝ) ≤ 34 := by exact_mod_cast (show k ≤ 34 by omega)
    linarith only [mul_le_mul_of_nonneg_right hlk (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_nonneg (α := ℝ) n]

#print axioms first_tail_of_two
end EdgeLoss
