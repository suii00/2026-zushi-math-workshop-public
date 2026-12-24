module

public import EdgeLoss.CliqueLoss
public import EdgeLoss.Parry
public import EdgeLoss.HighCount
public import EdgeLoss.MidTail
public import EdgeLoss.TailLower
public import EdgeLoss.Main

@[expose] public section

/-!
# Conditional probability of a large loss, through the maximum

Given that some edge causes a loss, the base-two logarithm of the
reciprocal probability of a loss of at least k is Θ(kn), uniformly
for all attainable thresholds k ≥ 35. Neither constant is optimized.
-/

namespace EdgeLoss
open Real Filter Counting SimpleGraph
open scoped goldenRatio Classical

theorem many_low {k n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 1000000 ≤ n) (h : Loss k G) :
    EmptyCut G ∨ k ≤ 1000000 * (low G).card := by
  by_cases bad : EmptyCut G
  · exact Or.inl bad
  right
  by_cases ht : (low G).card ≤ n/1000000
  · obtain ⟨hg,e,_,hc,hl⟩ := h
    have hi := hl.trans (F_le_subgraph_indepNum hg (deleteEdges_le {e}))
    have := parry_bound hn ht hc (dense_degree (by omega) e (by omega)) (dense_cut (by omega) bad e)
    omega
  have := loss_le_order h
  omega

private theorem high_tail :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 10^14 * L n ≤ (k:ℝ) →
      (ED k n : ℝ) / ED 1 n ≤ 2 ^ (-(k:ℝ)*n/10^18) := by
  have hl : Tendsto L atTop atTop :=
    (tendsto_logb_atTop one_lt_goldenRatio).comp tendsto_natCast_atTop_atTop
  filter_upwards [high_count,ed_lower 1,hl.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1000000] with n h ⟨hp,hb⟩ hn hN
  intro k hk
  by_cases he : 0 < ED k n
  case neg =>
    rw [Nat.eq_zero_of_not_pos he,Nat.cast_zero,zero_div]
    positivity
  obtain ⟨c⟩ := (Nat.card_pos_iff.mp he).1
  obtain ⟨G,_,hg⟩ := c.property
  have hu : (ED k n : ℝ) ≤ 2^(bits n - n*L n - (k:ℝ)*n/10^12) := by
    apply h k (loss_le_order hg) hk (exceptions k n)
    rintro w ⟨W,hw,ha⟩
    exact ⟨W,hw,many_low hN ha⟩
  have hu' := (logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (Nat.cast_pos.mpr he)).mpr hu
  apply (logb_le_iff_le_rpow (by norm_num) (by positivity)).mp
  rw [logb_div (by positivity) (by positivity)]
  have ha : 79 - (k:ℝ)/10^12 ≤ -(k:ℝ)/10^18 := by linarith only [hk,hn]
  norm_num at hb
  linarith only [hu',hb,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) n)]

/-- No assumption of attainability is needed for the upper estimate. -/
theorem tail_upper_all :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 35 ≤ k →
      (ED k n : ℝ) / ED 1 n ≤ 2 ^ (-(k:ℝ)*n/10^18) := by
  filter_upwards [mid_tail,high_tail] with n h₁ h₂
  intro k hk
  exact (le_total (k:ℝ) (10^14 * L n)).elim (h₁ k hk) (h₂ k)

/-- From 35 to the extreme value. The explicit exponent also
retains the coefficient 9 for growing loss. -/
theorem reserve_tail :
    ∀ᶠ n : ℕ in atTop, 0 < ED 1 n ∧ ∀ k : ℕ, 35 ≤ k → k ≤ maxLoss n →
      (2:ℝ)^(-(9*(k:ℝ)+39)*n) ≤ (ED k n : ℝ) / ED 1 n ∧
      (ED k n : ℝ) / ED 1 n ≤ 2 ^ (-(k:ℝ)*n/10^18) := by
  filter_upwards [conditional_reserve,tail_lower_all_explicit,tail_upper_all] with n h h₁ h₂
  exact ⟨h.1,fun k hk ha => ⟨h₁ k (by omega) ha,h₂ k hk⟩⟩

/-- All nonempty tails from 39 to the extreme value. The quantifier
on n is outside the one on k. -/
theorem full_tail :
    ∀ᶠ n : ℕ in atTop, 0 < ED 1 n ∧ ∀ k : ℕ, 39 ≤ k → k ≤ maxLoss n →
      (2:ℝ)^(-10*(k:ℝ)*n) ≤ (ED k n : ℝ) / ED 1 n ∧
      (ED k n : ℝ) / ED 1 n ≤ 2 ^ (-(k:ℝ)*n/10^18) := by
  filter_upwards [conditional_reserve,tail_lower_all,tail_upper_all] with n h h₁ h₂
  exact ⟨h.1,fun k hk ha => ⟨h₁ k hk ha,h₂ k (by omega)⟩⟩

/-- Losing at least a tenth of the board, rounded down, is possible
at every sufficiently large order. The exponent is quadratic. -/
theorem tenth_tail :
    ∀ᶠ n : ℕ in atTop, 0 < ED 1 n ∧ n/10 ≤ maxLoss n ∧
      (2:ℝ)^(-((n:ℝ)^2)) ≤ (ED (n/10) n : ℝ) / ED 1 n ∧
      (ED (n/10) n : ℝ) / ED 1 n ≤ 2 ^ (-((n:ℝ)^2)/(11*10^18)) := by
  filter_upwards [full_tail,eventually_ge_atTop 630] with n h hn
  have ha : n/10 ≤ maxLoss n := le_trans (by omega) (maxLoss_constant n)
  obtain ⟨hl,hu⟩ := h.2 (n/10) (by omega) ha
  have h₁ : 10*((n/10:ℕ):ℝ) ≤ n := by exact_mod_cast (show 10*(n/10) ≤ n by omega)
  have h₂ : (n:ℝ) ≤ 11*((n/10:ℕ):ℝ) := by exact_mod_cast (show n ≤ 11*(n/10) by omega)
  refine ⟨h.1,ha,le_trans ?_ hl,hu.trans ?_⟩
  · apply rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) n)]
  · apply rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) n)]

#print axioms tenth_tail
#print axioms many_low
#print axioms tail_upper_all
#print axioms reserve_tail
#print axioms full_tail
end EdgeLoss
