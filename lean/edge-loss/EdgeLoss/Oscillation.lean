module

public import EdgeLoss.Delivery
public import EdgeLoss.Scale

@[expose] public section

/-!
# Oscillation at the exact clique-to-path threshold

N counts the spare vertices: the clique itself has order N+1.
This concerns the delivery problem only. It is not an assertion
about the second-order asymptotics of the number of graph classes.
-/

namespace EdgeLoss.Delivery
open Real Filter Relation
open scoped goldenRatio Topology
noncomputable section

/-- Largest arm length reached with N spares and the connector occupied. -/
def radius (N : ℕ) : ℕ := Nat.findGreatest (fun r => Nat.fib (r+3) ≤ N+2) (N+2)

theorem le_radius {r N : ℕ} :
    r ≤ radius N ↔ Nat.fib (r+3) ≤ N+2 := by
  constructor
  · intro h
    have spec : Nat.fib (radius N + 3) ≤ N+2 :=
      Nat.findGreatest_spec (P := fun t => Nat.fib (t+3) ≤ N+2)
        (Nat.zero_le _) (show Nat.fib (0+3) ≤ N+2 by change 2 ≤ _; omega)
    exact (Nat.fib_mono (by omega : r+3 ≤ radius N + 3)).trans spec
  · intro h
    have hr : r ≤ N+2 := by
      by_cases h₅ : 5 ≤ r+3
      · have := Nat.le_fib_self h₅
        omega
      omega
    exact Nat.le_findGreatest (P := fun t => Nat.fib (t+3) ≤ N+2) hr h

/-- The definition via Fibonacci numbers agrees with literal jumps. -/
theorem radius_spec (N r : ℕ) :
    r ≤ radius N ↔
      ∃ q, ReflTransGen (Jump (board (Fin N) r)) (full r) q ∧ target (Fin N) r ∈ q := by
  rw [le_radius,full_iff,Fintype.card_fin]

def firstSize (r : ℕ) := Nat.fib (r+3) - 2
def lastSize (r : ℕ) := Nat.fib (r+4) - 3

private lemma plateau (r : ℕ) :
    2 ≤ Nat.fib (r+3) ∧ Nat.fib (r+3) < Nat.fib (r+4) :=
  ⟨Nat.fib_mono (by omega : 3 ≤ r+3), Nat.fib_lt_fib_succ (by omega : 2 ≤ r+3)⟩

theorem radius_eq {N r : ℕ} :
    radius N = r ↔ firstSize r ≤ N ∧ N ≤ lastSize r := by
  have := @le_radius r N
  have h := @le_radius (r+1) N
  rw [show r+1+3 = r+4 by rfl] at h
  have hp := plateau r
  unfold firstSize lastSize
  omega

theorem radius_first (r : ℕ) : radius (firstSize r) = r := by
  apply radius_eq.mpr
  unfold firstSize lastSize
  have h := plateau r
  omega

theorem radius_last (r : ℕ) : radius (lastSize r) = r := by
  apply radius_eq.mpr
  unfold firstSize lastSize
  have h := plateau r
  omega

theorem radius_atTop : Tendsto radius atTop atTop := by
  apply tendsto_atTop.2
  intro r
  filter_upwards [eventually_ge_atTop (Nat.fib (r+3))] with N h
  exact le_radius.mpr (by omega)

theorem firstSize_atTop : Tendsto firstSize atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_ge_atTop 2] with r hr
  have h := Nat.le_fib_self (show 5 ≤ r+3 by omega)
  change r ≤ Nat.fib (r+3) - 2
  omega

theorem lastSize_atTop : Tendsto lastSize atTop atTop :=
  tendsto_atTop_mono (fun r => (radius_eq.mp (radius_last r)).1) firstSize_atTop

/-- Constant shifts of the Fibonacci sequence have the same logarithmic correction. -/
theorem fib_shift (a b : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ) - L (Nat.fib (n+a) - b)) atTop
      (𝓝 (logb φ (√5) - a)) := by
  have hp := one_lt_goldenRatio
  have hψ : |ψ| < 1 := abs_lt.mpr ⟨neg_one_lt_goldenConj,by linarith [goldenConj_neg]⟩
  have h₁ := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hψ).comp (tendsto_add_atTop_nat a)
  have h₂ := (tendsto_pow_atTop_atTop_of_one_lt hp).comp (tendsto_add_atTop_nat a)
  have h₃ := ((h₁.div_const (√5)).add_const (b : ℝ)).div_atTop h₂
  have h₄ : Tendsto (fun n : ℕ => (√5)⁻¹ - (ψ ^ (n+a) / √5 + b) / φ ^ (n+a))
      atTop (𝓝 ((√5)⁻¹ : ℝ)) := by
    simpa only [Function.comp_def,sub_zero] using h₃.const_sub (√5)⁻¹
  have h₅ := (h₄.logb (b := φ) (by positivity)).neg.sub_const (a:ℝ)
  rw [logb_inv,neg_neg] at h₅
  apply h₅.congr'
  filter_upwards [eventually_ge_atTop (b+5)] with n hn
  have hf := Nat.le_fib_self (show 5 ≤ n+a by omega)
  have hne : 0 < Nat.fib (n+a) - b := by omega
  have eq : (√5)⁻¹ - (ψ ^ (n+a) / √5 + b) / φ ^ (n+a) =
      ((Nat.fib (n+a) - b : ℕ) : ℝ) / φ ^ (n+a) := by
    rw [Nat.cast_sub (by omega),coe_fib_eq]
    field_simp
    ring
  dsimp only [L]
  rw [eq,logb_div (by positivity) (by positivity),logb_pow,logb_self_eq_one hp]
  push_cast
  ring

def correction (N : ℕ) : ℝ := radius N - L N

theorem correction_first :
    Tendsto (correction ∘ firstSize) atTop (𝓝 (logb φ (√5) - 3)) := by
  simp only [Function.comp_def,correction,radius_first]
  simpa only [firstSize,Nat.cast_ofNat] using fib_shift 3 2

theorem correction_last :
    Tendsto (correction ∘ lastSize) atTop (𝓝 (logb φ (√5) - 4)) := by
  simp only [Function.comp_def,correction,radius_last]
  simpa only [lastSize,Nat.cast_ofNat] using fib_shift 4 3

lemma plateau_bounds :
    ∀ᶠ N in atTop, correction (lastSize (radius N)) ≤ correction N ∧
      correction N ≤ correction (firstSize (radius N)) := by
  filter_upwards [(firstSize_atTop.comp radius_atTop).eventually (eventually_gt_atTop 0)]
    with N h
  obtain ⟨h₁,h₂⟩ := radius_eq.mp (rfl : radius N = radius N)
  have hp : 0 < firstSize (radius N) := h
  unfold correction L
  rw [radius_first,radius_last]
  exact ⟨sub_le_sub_left (logb_le_logb_of_le one_lt_goldenRatio
      (Nat.cast_pos.mpr (hp.trans_le h₁)) (Nat.cast_le.mpr h₂)) _,
    sub_le_sub_left (logb_le_logb_of_le one_lt_goldenRatio
      (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr h₁)) _⟩

/-- Exact extremes. The oscillation is one natural unit of distance. -/
theorem oscillation :
    limsup correction atTop = logb φ (√5) - 3 ∧
    liminf correction atTop = logb φ (√5) - 4 := by
  have hu := correction_first.comp radius_atTop
  have hl := correction_last.comp radius_atTop
  have up : correction ≤ᶠ[atTop] (correction ∘ firstSize) ∘ radius :=
    plateau_bounds.mono fun _ h => h.2
  have lo : (correction ∘ lastSize) ∘ radius ≤ᶠ[atTop] correction :=
    plateau_bounds.mono fun _ h => h.1
  have hhi := hu.isBoundedUnder_le.mono_le up
  have hlo := hl.isBoundedUnder_ge.mono_ge lo
  have h₁ := tendsto_map'_iff.mpr correction_first
  have h₂ := tendsto_map'_iff.mpr correction_last
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact (limsup_le_limsup up hlo.isCoboundedUnder_le hu.isBoundedUnder_le).trans_eq hu.limsup_eq
  · exact h₁.limsup_eq.ge.trans (limsup_le_limsup_of_le firstSize_atTop
      h₁.isBoundedUnder_ge.isCoboundedUnder_le hhi)
  · exact (liminf_le_liminf_of_le lastSize_atTop hlo
      h₂.isBoundedUnder_le.isCoboundedUnder_ge).trans_eq h₂.liminf_eq
  · exact hl.liminf_eq.ge.trans (liminf_le_liminf lo hl.isBoundedUnder_ge hhi.isCoboundedUnder_ge)

theorem no_limit (x : ℝ) : ¬ Tendsto correction atTop (𝓝 x) := by
  intro h
  have h₁ := tendsto_nhds_unique (h.comp firstSize_atTop) correction_first
  have h₂ := tendsto_nhds_unique (h.comp lastSize_atTop) correction_last
  linarith

#print axioms radius_spec
#print axioms oscillation
#print axioms no_limit

end
end EdgeLoss.Delivery
