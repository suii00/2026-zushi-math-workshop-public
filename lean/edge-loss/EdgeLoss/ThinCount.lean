module

public import EdgeLoss.SharpCount

@[expose] public section

/-! ## Charging the thin cover against the actual class count

Keep factorials through the comparison of the two core sizes. Polynomial
factors for the restored edge and for the choice of sizes then contribute
only logarithmically to the exponent. -/

noncomputable section
namespace EdgeLoss
open Counting Filter Real Finset
open scoped Classical goldenRatio Topology

private lemma thin_scales : ∀ᶠ n : ℕ in atTop, 1 ≤ D n ∧ L n ≤ 2 * D n := by
  filter_upwards [scales] with n h
  obtain ⟨hn,_,hD,_⟩ := h
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  constructor
  · rw [← logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    exact logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
  · apply (logb_le_iff_le_rpow one_lt_goldenRatio hp).mpr
    rw [rpow_mul goldenRatio_pos.le, rpow_two, goldenRatio_sq]
    calc
      (n:ℝ) = (2:ℝ) ^ D n := (rpow_logb (by norm_num) (by norm_num) hp).symm
      _ ≤ _ := rpow_le_rpow (by norm_num) (by linarith [one_lt_goldenRatio]) hD

private theorem core_compare : ∀ᶠ n : ℕ in atTop, ∀ m t : ℕ, n = m + t → (t:ℝ) ≤ 2 * L n →
    0 < i m ∧ logb 2 (i m) ≤ logb 2 (i n) - n*t + 32*(D n)^2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (sharp_count.and class_bits)
  have hlog : Tendsto D atTop atTop :=
    (tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [scales,thin_scales,class_bits,hlog.eventually (eventually_ge_atTop (N:ℝ))]
    with n hs ⟨hd,hL⟩ hi hD
  obtain ⟨hn,_,_,_,_,hsum⟩ := hs
  intro m t hnt ht
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he : (n:ℝ) = m + (t:ℝ) := by exact_mod_cast hnt
  have hm' : (1:ℝ) ≤ m := by linarith
  have hm : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  obtain ⟨hu,hi'⟩ := hN m (by exact_mod_cast (show (N:ℝ) ≤ m by linarith))
  have h₁ : 0 ≤ D m := logb_nonneg (by norm_num) hm'
  have h₂ : D m ≤ D n := logb_le_logb_of_le (by norm_num) (by positivity)
    (by exact_mod_cast (by omega : m ≤ n))
  have hf : n.factorial ≤ m.factorial * n^t := by
    rw [← Nat.factorial_mul_descFactorial (by omega : t ≤ n), show n - t = m by omega]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n t)
  have hfr : (n.factorial:ℝ) ≤ (m.factorial:ℝ) * (n:ℝ)^t := by exact_mod_cast hf
  have hlr : (2:ℝ)^n.choose 2 ≤ (i n:ℝ) * n.factorial := by exact_mod_cast lower n
  have fn := Nat.factorial_pos n
  have fm := Nat.factorial_pos m
  have hip := hi.1
  have hf' := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hfr
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hlr
  rw [logb_mul (by positivity) (by positivity),logb_pow,← show D n = logb 2 n from rfl] at hf'
  rw [pow2_log, logb_mul (by positivity) (by positivity),Nat.cast_choose_two] at hl
  rw [Nat.cast_choose_two] at hu
  have ht' : (t:ℝ) ≤ 4 * D n := by linarith only [ht,hL]
  refine ⟨hi'.1,?_⟩
  nlinarith only [hu,hl,hf',congrArg (fun x : ℝ => x^2) he,he,ht',
    pow_le_pow_left₀ h₁ h₂ 2, pow_le_pow_left₀ (by positivity) ht' 2,
    mul_le_mul_of_nonneg_right ht' (show 0 ≤ D n by linarith),hd]

private def thinSize (n s u : ℕ) : ℕ :=
  i (n - (s+u)) * 2 ^ ((s+u).choose 2 + (n/4)*u) * n^3

private theorem thin_size {n s u : ℕ} (hn : 16 ≤ n) (ht : s + u ≤ n) :
    Nat.card {c : Class n // ∃ G, toClass G = c ∧ Exterior s u G} ≤ thinSize n s u := by
  have hedge : s * (n - (s + u)) + 1 ≤ n^3 := by
    nlinarith [Nat.mul_le_mul (by omega : s ≤ n) (Nat.sub_le n (s+u)),
      Nat.mul_le_mul_right (n^2) hn]
  refine (exterior_count n s u).trans ?_
  unfold thinSize
  rw [pow_add, pow_mul, ← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Sparse.bound_all (Nat.sub_le _ _)) u)) hedge

private theorem thin_log : ∀ᶠ n : ℕ in atTop, ∀ s u : ℕ, (s:ℝ)+u ≤ 2 * L n →
    0 < thinSize n s u ∧
    logb 2 (thinSize n s u) ≤ logb 2 (i n) - n*((s:ℝ)+3/4*u) + 45*(D n)^2 := by
  filter_upwards [scales,thin_scales,core_compare] with n h ⟨hd,hL⟩ hc
  obtain ⟨hn,_,_,_,_,hsum⟩ := h
  intro s u ht
  have hn' : 0 < n := by omega
  have ht' : ((s+u:ℕ):ℝ) ≤ 2*L n := by push_cast; exact ht
  have htn : s+u ≤ n := by exact_mod_cast (show ((s+u:ℕ):ℝ) ≤ n by linarith)
  obtain ⟨hi,hb⟩ := hc (n-(s+u)) (s+u) (by omega) ht'
  unfold thinSize
  refine ⟨by positivity, ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
    pow2_log,logb_pow,← show D n = logb 2 n from rfl]
  have hdiv : ((n/4:ℕ):ℝ) * 4 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 4
  have hs := pow_le_pow_left₀ (by positivity) (show (s:ℝ)+u ≤ 4*D n by linarith) 2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_choose_two, Nat.cast_ofNat] at hb ⊢
  nlinarith only [hb,hs,hd,Nat.cast_nonneg (α:=ℝ) s,Nat.cast_nonneg (α:=ℝ) u,
    mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg (α:=ℝ) u)]

/-- Uniform squared-logarithm overhead for a cover of thin classes. -/
theorem thin_explicit :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, -L n ≤ A → ∀ S : Set (Class n),
    (∀ c ∈ S, ∃ G, toClass G = c ∧ (EmptyCut G ∨ Thin A G)) →
    (Nat.card S : ℝ) ≤ (2:ℝ)^(logb 2 (i n) - n * L n + A*n + 48*(D n)^2) := by
  filter_upwards [scales,thin_log,empty_bits,class_bits,thin_scales] with n h hc he hi hscale
  obtain ⟨hn,_,hD,_,_,hsum⟩ := h
  intro A hA S cov
  let X := logb 2 (i n) - n * L n + A*n + 45*(D n)^2
  let pieces : Option (Fin (n+1) × Fin (n+1)) → Set (Class n)
    | none => {c | ∃ G, toClass G = c ∧ EmptyCut G}
    | some (s,u) => {c | ((s.val:ℝ)+u.val ≤ 2*L n ∧ L n - A ≤ (s.val:ℝ)+3/4*u.val)
      ∧ ∃ G, toClass G = c ∧ Exterior s u G}
  have cv (c) (hmem : c ∈ S) : ∃ b, c ∈ pieces b := by
    obtain ⟨G,eq,hg|⟨s,u,ht,hq,hg⟩⟩ := cov c hmem
    · exact ⟨none,G,eq,hg⟩
    · have htn : s+u ≤ n := by exact_mod_cast (show (s:ℝ)+u ≤ n by linarith)
      exact ⟨some (⟨s,by omega⟩,⟨u,by omega⟩),⟨ht,hq⟩,G,eq,hg⟩
  have sz (b) : (Nat.card (pieces b):ℝ) ≤ (2:ℝ)^X := by
    match b with
    | none =>
      have hb : Nat.card (pieces none) ≤ 2 ^ (2*n+n.choose 2-(n/50000)^2) := empty_classes n
      apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr hb)
      rw [Nat.cast_pow,Nat.cast_ofNat,← rpow_natCast]
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      unfold X
      have hA : -A ≤ L n := by linarith only [hA]
      nlinarith only [he,hi.2.1,sq_nonneg (D n),
        mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α:=ℝ) n)]
    | some (s,u) =>
      by_cases hp : (pieces (some (s,u))).Nonempty
      · obtain ⟨c,⟨ht,hq⟩,_⟩ := hp
        have ht' : s.val + u.val ≤ n := by
          exact_mod_cast (show (s.val:ℝ)+u.val ≤ n by linarith)
        have hb : Nat.card (pieces (some (s,u))) ≤ thinSize n s u := by
          refine le_trans ?_ (thin_size hn ht')
          exact Nat.card_le_card_of_injective (fun x => ⟨x.val,x.property.2⟩)
            (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
        obtain ⟨hpos,hu⟩ := hc s u ht
        apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr hb)
        apply (logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (Nat.cast_pos.mpr hpos)).mp
        unfold X
        linarith only [hu, mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) n)]
      · rw [Set.not_nonempty_iff_eq_empty.mp hp]
        simp [Nat.card_eq_fintype_card, Real.rpow_nonneg]
  have aux : Fintype.card (Option (Fin (n+1) × Fin (n+1))) ≤ n^3 := by
    simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_right (n^2) hn]
  have hn' : 0 < n := by omega
  refine (count_real S pieces _ cv sz).trans ?_
  refine le_trans (b := (n:ℝ)^3 * (2:ℝ)^X)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast aux) (by positivity)) ?_
  apply (logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity)).mp
  rw [logb_mul (by positivity) (by positivity), logb_pow, logb_rpow (by norm_num) (by norm_num),
      ← show D n = logb 2 n from rfl, Nat.cast_ofNat]
  unfold X
  nlinarith only [hscale.1]

/-- The linear correction to the exponent is at most A, up to arbitrary ε. -/
theorem thin_sharp (A ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (Class n),
    (∀ c ∈ S, ∃ G, toClass G = c ∧ (EmptyCut G ∨ Thin A G)) →
    (Nat.card S : ℝ) ≤ (2:ℝ)^(logb 2 (i n) - n * L n + (A+ε)*n) := by
  have hL : Tendsto L atTop atTop :=
    (tendsto_logb_atTop one_lt_goldenRatio).comp tendsto_natCast_atTop_atTop
  filter_upwards [thin_explicit, hL.eventually (eventually_ge_atTop (-A)), eventually_gt_atTop 0,
    sharp_error.eventually (gt_mem_nhds (show 0 < ε/5 by positivity))] with n h hA hn hs
  intro S hc
  apply (h A (by linarith only [hA]) S hc).trans
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have hsmall := (div_lt_iff₀ (show (0:ℝ)<n by positivity)).mp hs
  nlinarith only [hsmall,sq_nonneg (D n)]

#print axioms thin_explicit
#print axioms thin_sharp

end EdgeLoss
