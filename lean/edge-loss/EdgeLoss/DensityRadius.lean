module

public import EdgeLoss.FullRadius

@[expose] public section

/-!
# The delivery radius at arbitrary limiting port density

The integer rounding effect survives divergent but sublinear error
margins. Even if the graph varies arbitrarily with the arm length,
any admissible radius has the same limiting upper and lower corrections.
The proof needs no monotonicity in the number of spares.
-/

namespace EdgeLoss.Delivery
open Filter Real
open scoped goldenRatio Topology
noncomputable section

/-- Competing limits from all spares and from those adjoining the port. -/
def densityPeak (δ : ℝ) : ℝ :=
  min (logb φ (√5) - 3) (logb φ ((1+δ)*√5) - 4)

/-- The correction saturates at its full-clique value exactly from density
`1/φ` onwards, including equality. -/
theorem densityPeak_eq_iff {δ : ℝ} (hd : 0 ≤ δ) :
    densityPeak δ = logb φ (√5) - 3 ↔ φ⁻¹ ≤ δ := by
  have h : 1 ≤ logb φ (1 + δ) ↔ φ⁻¹ ≤ δ := by
    rw [le_logb_iff_rpow_le one_lt_goldenRatio (by positivity), rpow_one, inv_goldenRatio]
    constructor <;> intro <;> linarith [goldenRatio_add_goldenConj]
  rw [densityPeak, min_eq_left_iff, logb_mul (by positivity) (by positivity), ← h]
  constructor <;> intro <;> linarith

/-- An integer-valued function confined to a drifting unit-width interval
has to approach both endpoints if the drift is unbounded but slow. -/
theorem endpoints (R : ℕ → ℕ) (u v : ℕ → ℝ) (P : ℝ)
    (hu : Tendsto u atTop (𝓝 P)) (hv : Tendsto v atTop (𝓝 P))
    (h : ∀ᶠ n : ℕ in atTop, v n - 1 ≤ (R n:ℝ) - L n ∧ (R n:ℝ) - L n ≤ u n) :
    limsup (fun n => (R n:ℝ) - L n) atTop = P ∧
    liminf (fun n => (R n:ℝ) - L n) atTop = P - 1 := by
  let D := fun n => (R n:ℝ) - L n
  have lo : (fun n => v n - 1) ≤ᶠ[atTop] D := h.mono fun _ a => a.1
  have up : D ≤ᶠ[atTop] u := h.mono fun _ a => a.2
  have hl := (hv.sub_const 1).isBoundedUnder_ge.mono_ge lo
  have hh := hu.isBoundedUnder_le.mono_le up
  have hL : Tendsto L atTop atTop :=
    (tendsto_logb_atTop one_lt_goldenRatio).comp tendsto_natCast_atTop_atTop
  have jumps : ∃ᶠ n in atTop, R n < R (n+1) := by
    by_contra hj
    obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp hj)
    have bound (n : ℕ) (hn : N ≤ n) : R n ≤ R N := by
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => exact (not_lt.mp (hN n hn)).trans ih
    obtain ⟨n,hb,hn,hv',hL'⟩ :=
      (h.and ((eventually_ge_atTop N).and ((hv.eventually (lt_mem_nhds (sub_lt_self P one_pos))).and
        (hL.eventually (eventually_gt_atTop ((R N:ℝ)+2-P)))))).exists
    have : (R n : ℝ) ≤ R N := by exact_mod_cast bound n hn
    linarith [hb.1]
  have inc : Tendsto (fun n => L (n+1) - L n) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => 1 + 1/(n:ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add 1
    have h₁ := ht.logb (b := φ) one_ne_zero
    rw [logb_one] at h₁
    apply h₁.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp only [L]
    rw [← logb_div (by positivity) (by positivity)]
    push_cast
    field_simp
  have touch (ε : ℝ) (he : 0 < ε) : ∃ᶠ n in atTop, P - ε ≤ D (n+1) ∧ D n ≤ P - 1 + ε := by
    have ha := inc.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by linarith))
    have hb := hv.eventually (lt_mem_nhds (show P-ε/2 < P by linarith))
    have hc := hu.eventually (gt_mem_nhds (show P < P+ε/2 by linarith))
    have hd := (tendsto_add_atTop_nat 1).eventually (h.and hc)
    refine jumps.mp ?_
    filter_upwards [h,ha,hb,hd] with n hn hi hn' hn₁
    intro hj
    have hj' : (R n:ℝ) + 1 ≤ R (n+1) := by exact_mod_cast hj
    simp only [D]
    constructor <;> linarith [hn.1,hn₁.1.2,hn₁.2]
  refine ⟨le_antisymm ?_ ?_,le_antisymm ?_ ?_⟩
  · exact (limsup_le_limsup up hl.isCoboundedUnder_le hu.isBoundedUnder_le).trans_eq hu.limsup_eq
  · apply le_of_forall_pos_le_add
    intro ε he
    rw [← sub_le_iff_le_add]
    apply le_limsup_of_frequently_le _ hh
    refine frequently_atTop.mpr fun m => ?_
    obtain ⟨n,h₁,h₂⟩ := frequently_atTop.mp (touch ε he) m
    exact ⟨n+1,by omega,h₂.1⟩
  · apply le_of_forall_pos_le_add
    intro ε he
    exact liminf_le_of_frequently_le ((touch ε he).mono fun _ a => a.2) hl
  · exact (hv.sub_const 1).liminf_eq.ge.trans
      (liminf_le_liminf lo (hv.sub_const 1).isBoundedUnder_ge hh.isCoboundedUnder_ge)

private lemma fib_interval (n : ℕ) :
    ((Nat.fib n:ℝ)-1)*√5 ≤ φ^n ∧ φ^n ≤ ((Nat.fib n:ℝ)+1)*√5 := by
  have h : |ψ| ≤ 1 := abs_le.mpr ⟨neg_one_lt_goldenConj.le,by linarith [goldenConj_neg]⟩
  have hd := abs_le.mp (show |ψ^n| ≤ 1 by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h)
  have hs := one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 5)
  have hf : (Nat.fib n:ℝ)*√5 = φ^n - ψ^n := by
    rw [coe_fib_eq,div_mul_cancel₀ _ (by positivity)]
  constructor <;> linarith

private lemma ratio_log (n j : ℕ) (hn : 0 < n) :
    logb φ (φ^j / (n:ℝ)) = j - L n := by
  rw [logb_div (by positivity) (by positivity),logb_pow,logb_self_eq_one one_lt_goldenRatio]
  simp [L]

private lemma upper (n j : ℕ) (hn : 0 < n) (x : ℝ) (h : (Nat.fib j:ℝ) + 1 ≤ x*n) :
    (j:ℝ) - L n ≤ logb φ (x * √5) := by
  rw [← ratio_log n j hn]
  apply logb_le_logb_of_le one_lt_goldenRatio (by positivity)
  apply (div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr
  exact ((fib_interval j).2.trans (mul_le_mul_of_nonneg_right h (by positivity))).trans_eq
    (by ring)

private lemma lower (n j : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 < x)
    (h : x*n ≤ (Nat.fib j:ℝ) - 1) : logb φ (x * √5) ≤ (j:ℝ) - L n := by
  rw [← ratio_log n j hn]
  apply logb_le_logb_of_le one_lt_goldenRatio (by positivity)
  apply (le_div_iff₀ (by positivity : (0:ℝ)<n)).mpr
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right h
    (by positivity : (0:ℝ) ≤ √5)).trans (fib_interval j).1)

private def envelope (x y : ℝ) :=
  min (logb φ (x * √5) - 3) (logb φ ((x+y)*√5) - 4)

private theorem envelope_limit {u v : ℕ → ℝ} {δ : ℝ} (hd : 0 ≤ δ)
    (hu : Tendsto u atTop (𝓝 1)) (hv : Tendsto v atTop (𝓝 δ)) :
    Tendsto (fun n => envelope (u n) (v n)) atTop (𝓝 (densityPeak δ)) := by
  have a := (((hu.mul_const (√5)).logb (b := φ) (by positivity)).sub_const 3)
  have b := ((((hu.add hv).mul_const (√5)).logb (b := φ) (by positivity)).sub_const 4)
  simpa only [envelope,densityPeak,one_mul] using a.min b

/-- The two necessary tests and the failure of their relaxed versions
at the next integer suffice. R need not be monotone. -/
theorem density_radius (R m b : ℕ → ℕ) {δ : ℝ} (hd : 0 ≤ δ)
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 δ))
    (hb : Tendsto (fun n => (b n:ℝ)/n) atTop (𝓝 0))
    (hbound : ∀ᶠ n : ℕ in atTop,
      Nat.fib (R n+3) ≤ n+2 ∧ Nat.fib (R n+4) ≤ n+m n+3 ∧
      ¬ (Nat.fib (R n+4) + 3*b n ≤ n+2 ∧ Nat.fib (R n+5) + 4*b n ≤ n+m n+3)) :
    limsup (fun n => (R n:ℝ) - L n) atTop = densityPeak δ ∧
    liminf (fun n => (R n:ℝ) - L n) atTop = densityPeak δ - 1 := by
  let u := fun n : ℕ => 1 + 4/(n:ℝ)
  let v := fun n : ℕ => 1 - 4*((b n:ℝ)/n)
  have hu : Tendsto u atTop (𝓝 1) := by
    simpa [u] using ((tendsto_const_nhds (x := (4:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_add 1
  have hv : Tendsto v atTop (𝓝 1) := by
    simpa [v] using (hb.const_mul 4).const_sub 1
  apply endpoints R _ _ _ (envelope_limit hd hu hm) (envelope_limit hd hv hm)
  filter_upwards [eventually_gt_atTop 0,hbound,hv.eventually (lt_mem_nhds one_pos)]
    with n hn h hvn
  have nu : u n * n = (n:ℝ) + 4 := by unfold u; field_simp
  have nv : v n * n = (n:ℝ) - 4*b n := by unfold v; field_simp
  have ne : (m n:ℝ)/n*n = m n := div_mul_cancel₀ _ (by positivity)
  obtain ⟨h₁,h₂,h₃⟩ := h
  constructor
  · rcases not_and_or.mp h₃ with a|a
    · have ha : (n:ℝ)+2 < Nat.fib (R n+4) + 3*(b n:ℝ) := by exact_mod_cast not_le.mp a
      have hz := lower n (R n+4) hn _ hvn (by linarith [Nat.cast_nonneg (α:=ℝ) (b n)])
      push_cast at hz
      unfold envelope
      linarith [min_le_left (logb φ (v n * √5) - 3)
        (logb φ ((v n + (m n:ℝ)/n)*√5) - 4)]
    · have ha : (n:ℝ)+m n+3 < Nat.fib (R n+5) + 4*(b n:ℝ) := by exact_mod_cast not_le.mp a
      have hz := lower n (R n+5) hn (v n + (m n:ℝ)/n) (by positivity)
        (by rw [add_mul]; linarith)
      push_cast at hz
      unfold envelope
      linarith [min_le_right (logb φ (v n * √5) - 3)
        (logb φ ((v n + (m n:ℝ)/n)*√5) - 4)]
  · have ha : (Nat.fib (R n+3):ℝ) ≤ n+2 := by exact_mod_cast h₁
    have hc : (Nat.fib (R n+4):ℝ) ≤ (n:ℝ)+m n+3 := by exact_mod_cast h₂
    have hz := upper n (R n+3) hn (u n) (by linarith)
    have hw := upper n (R n+4) hn (u n + (m n:ℝ)/n) (by rw [add_mul]; linarith)
    push_cast at hz hw
    exact le_min (by linarith) (by linarith)

#print axioms densityPeak_eq_iff
#print axioms density_radius

/-- Delivery on actual supply boards. All lengths use the same
number of neighbours, though the neighbour sets may vary. -/
theorem fullRadius_limits (H : ∀ n, ArmFamily n) (m b : ℕ → ℕ) {δ : ℝ}
    (hd : 0 ≤ δ) (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 δ))
    (hb : Tendsto (fun n => (b n:ℝ)/n) atTop (𝓝 0))
    (hH : ∀ᶠ n in atTop, ∀ r, Supply (H n r) (b n) ∧ (neighbours (H n r)).card = m n) :
    limsup (fun n => (fullRadius (H n) : ℝ) - L n) atTop = densityPeak δ ∧
    liminf (fun n => (fullRadius (H n) : ℝ) - L n) atTop = densityPeak δ - 1 :=
  density_radius _ m b hd hm hb (hH.mono fun n h => fullRadius_bounds (H n) h)

theorem margin_small :
    Tendsto (fun n => (margin n:ℝ)/n) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    exact Eventually.of_forall fun n => hy.trans_le (by positivity)
  intro ε he
  filter_upwards [scales,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (144/ε^2))] with n hs hn
  have hpos : 0 < n := by have := hs.1; omega
  have hp : 0 < (n:ℝ) := by positivity
  have hk : (144:ℝ) < n * ε^2 := (div_lt_iff₀ (by positivity)).mp hn
  have h₁ : 16 ≤ (n:ℝ) := by exact_mod_cast hs.1
  have h₂ := hs.2.2.2.2.1
  have hm : ((margin n:ℝ))^2 ≤ 144*(n:ℝ) := by
    unfold margin digits
    push_cast
    have h₃ := pow_le_pow_left₀ (show (0:ℝ) ≤ Nat.log 2 n by positivity)
      (digit_bounds n hpos).1 2
    nlinarith [sq_nonneg ((Nat.log 2 n:ℝ)-1)]
  apply (div_lt_iff₀ hp).mpr
  by_contra! hh
  have h₄ := pow_le_pow_left₀ (by positivity) hh 2
  nlinarith only [hm,h₄,mul_lt_mul_of_pos_right hk hp]

/-- Apply the uniform finite counting theorem along any eventually
good sequence of labelled spare graphs and sufficiently large masks. -/
theorem masked_limits (G : ∀ n, SimpleGraph (Fin n)) (U : ∀ n, Finset (Fin n))
    {δ : ℝ} (hd : 0 ≤ δ)
    (hm : Tendsto (fun n => ((U n).card:ℝ)/n) atTop (𝓝 δ))
    (hg : ∀ᶠ n in atTop, UniformSupply (G n) (margin n))
    (hu : ∀ᶠ n in atTop, 2 * margin n ≤ (U n).card) :
    let R := fun n => (fullRadius (maskedArm (G n) (U n)) : ℝ) - L n
    limsup R atTop = densityPeak δ ∧ liminf R atTop = densityPeak δ - 1 := by
  exact fullRadius_limits (fun n => maskedArm (G n) (U n)) (fun n => (U n).card)
    margin hd hm margin_small ((hg.and hu).mono fun _ h => h.1.masked h.2)

#print axioms fullRadius_limits
#print axioms masked_limits

end
end EdgeLoss.Delivery
