module

public import EdgeLoss.LossTail

@[expose] public section

/-!
# A conditional bound uniform up to any fixed multiple of log n

We take a small fraction of the requested loss, so the logarithmic
window suffices. The numerical factor is chosen to overlap with
the estimate for larger losses obtained by counting low degree vertices.
-/

namespace EdgeLoss
open Real Filter Counting
open scoped goldenRatio Topology

theorem ed_antitone (n : ℕ) : Antitone (fun k => ED k n) := by
  intro j k hj
  apply Nat.card_mono (Set.toFinite _)
  rintro c ⟨G,hg,hc,e,he,hd,hl⟩
  exact ⟨G,hg,hc,e,he,hd,by omega⟩

private lemma log_linear (j : ℕ) (hj : 0 < j) :
    L j ≤ 8 + (j:ℝ)/5 := by
  let p := j/10
  have h₂ : 2 ≤ φ^2 := by linarith [goldenRatio_sq, one_lt_goldenRatio]
  have h₈ : 10 ≤ φ^8 := by
    rw [show φ^8 = (φ^2)^4 from pow_mul φ 2 4]
    exact le_trans (by norm_num : (10:ℝ) ≤ 2^4) (pow_le_pow_left₀ (by norm_num) h₂ _)
  have h : (j:ℝ) ≤ φ^(8+2*p) := by
    rw [pow_add,pow_mul]
    have ht : (p:ℝ)+1 ≤ (2:ℝ)^p := by exact_mod_cast Nat.lt_two_pow_self (n := p)
    have hs : (j:ℝ) ≤ 10*((p:ℝ)+1) := by
      exact_mod_cast (show j ≤ 10*(p+1) by unfold p; omega)
    exact hs.trans (mul_le_mul h₈ (ht.trans (pow_le_pow_left₀ (by norm_num) h₂ _))
      (by positivity) (by positivity))
  have he := logb_le_logb_of_le one_lt_goldenRatio (by positivity) h
  rw [logb_pow,logb_self_eq_one one_lt_goldenRatio] at he
  have hp : 10*(p:ℝ) ≤ j := by exact_mod_cast (show 10*p ≤ j by unfold p; omega)
  push_cast at he
  unfold L
  linarith

private lemma large_offset (j : ℕ) (hj : 1000 ≤ j) :
    depthOffset j ≤ -20 - ((j/2 : ℕ):ℝ) := by
  have hφ : logb φ 51000 ≤ 32 := by
    have h₂ : 2 ≤ φ^2 := by linarith [goldenRatio_sq,one_lt_goldenRatio]
    have h : (51000:ℝ) ≤ φ^32 := by
      rw [show 32 = 2*16 by rfl,pow_mul]
      exact le_trans (by norm_num : (51000:ℝ) ≤ 2^16) (pow_le_pow_left₀ (by norm_num) h₂ _)
    have := logb_le_logb_of_le one_lt_goldenRatio (by norm_num) h
    rwa [logb_pow,logb_self_eq_one one_lt_goldenRatio,Nat.cast_ofNat,mul_one] at this
  have h₁ : 2*((j/2 : ℕ):ℝ) ≤ j := by exact_mod_cast (show 2*(j/2) ≤ j by omega)
  have h₂ : (1000:ℝ) ≤ j := by exact_mod_cast hj
  linarith [log_linear j (by omega),smooth_bound (k := j) (by omega)]

theorem mid_tail :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 35 ≤ k → (k:ℝ) ≤ 10^14 * L n →
      (ED k n : ℝ) / ED 1 n ≤ 2 ^ (-(k:ℝ)*n/10^18) := by
  filter_upwards [conditional_reserve,tail_bits, eventually_gt_atTop 0,
    (sharp_error.add upper_error).eventually (gt_mem_nhds (by norm_num : (0:ℝ)+0 < 1))]
    with n h ht hn he
  intro k hk hkl
  have down {j : ℕ} (h : j ≤ k) : (ED k n : ℝ) / ED 1 n ≤ (ED j n : ℝ) / ED 1 n :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (ed_antitone n h)) (by positivity)
  by_cases hs : k ≤ 500000000000000000
  · refine (down hk).trans (h.2.1.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_))
    have hx : (k:ℝ) ≤ 500000000000000000 := by exact_mod_cast hs
    linarith only [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) n)]
  let j := k/200000000000000
  have hj : 1000 ≤ j := by unfold j; omega
  have h₁ : 200000000000000*(j:ℝ) ≤ k :=
    by exact_mod_cast (show 200000000000000*j ≤ k by unfold j; omega)
  have h₂ : (k:ℝ) ≤ 400000000000000*(((j/2 : ℕ):ℝ)+1) :=
    by exact_mod_cast (show k ≤ 400000000000000*(j/2+1) by unfold j; omega)
  obtain ⟨hp,hj',hu⟩ := ht j (j/2) (by omega) (by linarith only [h₁,hkl]) (large_offset j hj)
  apply (down (show j ≤ k by unfold j; omega)).trans
  apply (logb_le_iff_le_rpow (by norm_num) (by positivity)).mp
  change (1 + 10*D n^2)/n + 48*D n^2/n < 1 at he
  field_simp at he
  have hx : 500 ≤ ((j/2 : ℕ):ℝ) := by exact_mod_cast (show 500 ≤ j/2 by omega)
  have hh : (1/4 - ((j/2:ℕ):ℝ)) + 1 ≤ -(k:ℝ)/10^18 := by linarith only [h₂,hx]
  linarith only [he,hu,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) n)]

#print axioms mid_tail
end EdgeLoss
