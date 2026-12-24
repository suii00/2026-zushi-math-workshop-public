module

public import EdgeLoss.Geometry
public import EdgeLoss.Probability

@[expose] public section

/-!
# The cost of having many low-degree vertices

Record a subset of ⌊k/1000000⌋ low-degree vertices as the shallow
exterior. Even the labelled count of the remaining graph is enough
once k dominates the logarithm. The second class is charged for a
missing cut of size quadratic in n.
-/

namespace EdgeLoss
open Real Filter Counting
open scoped Classical goldenRatio

private lemma large_exterior {n u : ℕ} (hu : 2*u ≤ n) :
    Nat.card {c : Class n // ∃ G, toClass G = c ∧ Exterior 0 u G} ≤
      2 ^ ((n-u).choose 2 + u.choose 2 + (n/4)*u + 2*n) := by
  have h : i (n-u) ≤ 2 ^ (n-u).choose 2 := by
    rw [← labelled, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective _ toClass_surjective
  have bound := exterior_bound (s := 0) (u := u) (n := n) (by omega)
    (fun _ hm => Sparse.bound_all hm)
  rw [zero_add] at bound
  refine bound.trans ?_
  rw [show (n-u).choose 2 + u.choose 2 + (n/4)*u + 2*n =
        (n-u).choose 2 + (u.choose 2 + (n/4)*u + 2*n) by omega,
    pow_add 2 ((n-u).choose 2)]
  exact Nat.mul_le_mul_right _ h

private lemma large_bits {n k : ℕ} (hn : 16 ≤ n) (hk : k ≤ n)
    (hlog : (10^14:ℝ)*L n ≤ k) :
    let u := k / 1000000
    let X := bits n - n * L n - (k:ℝ)*n/10^12 - 1
    ((2*n+n.choose 2-(n/50000)^2 : ℕ):ℝ) ≤ X ∧
    (((n-u).choose 2 + u.choose 2 + (n/4)*u + 2*n : ℕ):ℝ) ≤ X := by
  intro u X
  have hn' : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hD : D n ≤ L n := by
    unfold D L logb
    exact div_le_div_of_nonneg_left (log_nonneg (by linarith)) (log_pos one_lt_goldenRatio)
      (log_le_log goldenRatio_pos goldenRatio_lt_two.le)
  have hL : 1 ≤ L n := by
    rw [← logb_self_eq_one one_lt_goldenRatio]
    exact logb_le_logb_of_le one_lt_goldenRatio goldenRatio_pos (by linarith [goldenRatio_lt_two])
  have hsmall : D n + L n + (k:ℝ)/10^12 + 3 ≤ (k:ℝ)/10^10 := by
    linarith only [hlog,hD,hL]
  have hpay := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α:=ℝ) n)
  unfold X bits
  constructor
  · have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
    have hbig : 100000 ≤ n := by
      exact_mod_cast (show (100000:ℝ) ≤ n by linarith only [hk',hlog,hL])
    have hcut : (n:ℝ) ≤ 100000*((n/50000:ℕ):ℝ) := by
      exact_mod_cast (show n ≤ 100000*(n/50000) by omega)
    have h2 := pow_le_pow_left₀ (by positivity) hcut 2
    have hm : (n/50000)^2 ≤ 2*n + n.choose 2 := by
      rw [Nat.choose_two_right, sq]
      have h' := Nat.mul_le_mul (show 2 * (n/50000) ≤ n by omega)
        (show n/50000 ≤ n-1 by omega)
      rw [mul_assoc] at h'
      omega
    rw [Nat.cast_sub hm, Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith only [hpay,h2,hn',mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α:=ℝ) n)]
  · have hu : 2*u ≤ n := by unfold u; omega
    have hu' : 2*(u:ℝ) ≤ n := by exact_mod_cast hu
    have hlo : (k:ℝ) ≤ 1000000*((u:ℝ)+1) := by
      exact_mod_cast (show k ≤ 1000000*(u+1) by unfold u; omega)
    have hku : (k:ℝ)/10^10 ≤ (u:ℝ)/4 := by linarith only [hlo,hlog,hL]
    have hfour : 4*((n/4:ℕ):ℝ) ≤ n := by exact_mod_cast (show 4*(n/4) ≤ n by omega)
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_choose_two,
      Nat.cast_sub (show u ≤ n by omega)]
    nlinarith only [hpay,hn',mul_le_mul_of_nonneg_left hku (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) u),
      mul_le_mul_of_nonneg_left hfour (Nat.cast_nonneg (α:=ℝ) u)]

theorem high_count :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ n → (10^14:ℝ)*L n ≤ k →
      ∀ S : Set (Class n),
        (∀ c ∈ S, ∃ G, toClass G = c ∧ (EmptyCut G ∨ k ≤ 1000000 * (low G).card)) →
        (Nat.card S : ℝ) ≤ (2:ℝ)^(bits n - n * L n - (k:ℝ)*n/10^12) := by
  filter_upwards [eventually_ge_atTop 16] with n hn
  intro k hk hlog S cov
  let u := k / 1000000
  let X := bits n - n * L n - (k:ℝ)*n/10^12 - 1
  let pieces : Bool → Set (Class n)
    | false => {c | ∃ G, toClass G = c ∧ EmptyCut G}
    | true => {c | ∃ G, toClass G = c ∧ Exterior 0 u G}
  have cv (c) (hmem : c ∈ S) : ∃ b, c ∈ pieces b := by
    obtain ⟨G,he,h|h⟩ := cov c hmem
    · exact ⟨false,G,he,h⟩
    · exact ⟨true,G,he,exterior_of_low (by unfold u; omega)⟩
  have charge {a e : ℕ} (h : a ≤ 2^e) (he : (e:ℝ) ≤ X) : (a:ℝ) ≤ (2:ℝ)^X := by
    apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr h)
    rw [Nat.cast_pow,Nat.cast_ofNat,← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) he
  have sz (b) : (Nat.card (pieces b):ℝ) ≤ (2:ℝ)^X := by
    obtain ⟨he,hu⟩ := large_bits hn hk hlog
    cases b
    · exact charge (empty_classes n) he
    · exact charge (large_exterior (n := n) (u := u) (by unfold u; omega)) hu
  refine (count_real S pieces _ cv sz).trans ?_
  rw [show bits n - n * L n - (k:ℝ)*n/10^12 = 1 + X by unfold X; ring,
      rpow_add (by norm_num : (0:ℝ)<2) 1 X, rpow_one]
  simp

#print axioms high_count
end EdgeLoss
