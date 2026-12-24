module

public import EdgeLoss.SharpCount
public import EdgeLoss.SharpOdd

@[expose] public section

/-!
## 問題13　頂点数に応じて奇数長の道を選んだときの下界

`L n + a` を直上の偶数（すでに偶数ならそのまま）に丸める。
係数 a は `φ^(-a) + φ + 1 + 3*k ≤ 2*m` を満たす任意の実数。
下界に現れる二進対数の正規化後の丸め誤差は、隣り合う盤の大きさで
ほぼ 0 からほぼ 2 まで跳ぶ。このことだけでは実際の割合の振動は言えない。
-/

noncomputable section
namespace EdgeLoss
open Real Filter
open scoped goldenRatio Topology

/-- The number of internal vertices, one less than the odd path length. -/
def evenLength (a : ℝ) (n : ℕ) : ℕ := 2 * ⌈(L n + a) / 2⌉₊

def rounding (a : ℝ) (n : ℕ) : ℝ := (evenLength a n : ℝ) - L n - a

private theorem tendsto_L : Tendsto L atTop atTop :=
  (tendsto_logb_atTop one_lt_goldenRatio).comp tendsto_natCast_atTop_atTop

theorem rounding_bounds (a : ℝ) : ∀ᶠ n : ℕ in atTop, 0 ≤ rounding a n ∧ rounding a n < 2 := by
  filter_upwards [tendsto_L.eventually (eventually_gt_atTop (-a))] with n hn
  unfold rounding evenLength
  push_cast
  have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ (L n + a) / 2)
  have hl := Nat.le_ceil ((L n + a) / 2)
  constructor <;> linarith

private theorem length_bounds (a : ℝ) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ evenLength a n ∧ evenLength a n + b ≤ n := by
  filter_upwards [scales, rounding_bounds a,
    tendsto_L.eventually (eventually_gt_atTop (2-a)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(a+(b:ℝ)+3)))]
    with n hs hr hl hn
  obtain ⟨_,_,_,hsq,_⟩ := hs
  unfold rounding at hr
  have h₁ : (2 : ℝ) ≤ evenLength a n := by linarith
  have h₂ : (evenLength a n : ℝ) + b ≤ n := by nlinarith [sq_nonneg (L n - 1)]
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

private theorem weight_le {N n : ℕ} {a : ℝ} (hn : 0 < n) (hN : N ≤ n)
    (hr : 0 ≤ rounding a n) : (N : ℝ) * (φ⁻¹)^(evenLength a n) ≤ φ^(-a) := by
  have he : (n : ℝ) = φ ^ L n :=
    (rpow_logb goldenRatio_pos one_lt_goldenRatio.ne' (by positivity)).symm
  calc
    _ ≤ (n : ℝ) * (φ⁻¹)^(evenLength a n) := by
      have := goldenRatio_pos
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (by positivity)
    _ = φ ^ (L n - (evenLength a n : ℝ)) := by
      rw [he, inv_pow, rpow_sub goldenRatio_pos, rpow_natCast, div_eq_mul_inv]
    _ ≤ _ := rpow_le_rpow_of_exponent_le one_lt_goldenRatio.le
      (by unfold rounding at hr; linarith)

variable {k m : ℕ} {a : ℝ}
  (hk : 0 < k) (hm : 3*k+3 ≤ 2*m)
  (ha : φ^(-a) + φ + 1 + 3*k ≤ (2:ℝ)*m)

include hk hm ha in
theorem phase_lower :
    ∀ᶠ n : ℕ in atTop,
      -(6*(m:ℝ)+3) - a - rounding a n - (1 + 10 * D n ^ 2) / n ≤ remainder k n := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (many_cores.and typical_core)
  filter_upwards [remainder_lower, rounding_bounds a, length_bounds a (6*m+6+N₀)]
    with n h hr hl
  let l := evenLength a n
  have hsize : 6*m + 3 + l ≤ n := by unfold l; omega
  obtain ⟨N, he⟩ := Nat.exists_eq_add_of_le hsize
  have hN : 3 ≤ N ∧ N₀ ≤ N := by unfold l at he; omega
  obtain ⟨hc,hcore⟩ := hN₀ N hN.2
  have hw := weight_le (N := N) (by omega : 0 < n) (by omega) hr.1
  have hl' : Even l := even_two_mul _
  have hu := lower_odd_sharp k n m l N hk hm hl' hl.1 (by unfold l; linarith) he hN.1 hcore
  have hh : 2^N.choose 2 ≤ 2 * ED k n * n.factorial := by
    rw [mul_assoc]
    exact hc.trans (Nat.mul_le_mul_left _ hu)
  have hn : (n : ℝ) = 6 * (m : ℝ) + 3 + (l : ℝ) + N := by exact_mod_cast he
  refine le_trans (le_of_eq ?_) (h k N (by omega) hh)
  unfold rounding
  unfold l at hn
  linarith

include hk hm ha in
theorem phase_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, -(6*(m:ℝ)+5) - a - ε ≤ remainder k n := by
  filter_upwards [phase_lower hk hm ha, rounding_bounds a,
    sharp_error.eventually (gt_mem_nhds hε)] with n h hr he
  linarith

/-- The phase resets sharply across a single integer. Take
n = floor(φ^(2j − a)), so that the even threshold lies between
L n + a and L (n+1) + a. The gap between these tends to zero. -/
theorem rounding_jump (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, rounding a n ≤ ε ∧ 2 - ε ≤ rounding a (n+1) := by
  rw [frequently_atTop]
  intro B
  have hφ : 0 < φ ^ ε - 1 := sub_pos.mpr (one_lt_rpow one_lt_goldenRatio hε)
  let M := B + ⌈1 / (φ^ε - 1)⌉₊ + 1
  have hm : 0 < M := by unfold M; omega
  let j := ⌈(L M + a) / 2⌉₊
  let x : ℝ := φ ^ (2*(j:ℝ)-a)
  let n := ⌊x⌋₊
  have hM : M ≤ n := by
    apply Nat.le_floor
    apply (logb_le_iff_le_rpow one_lt_goldenRatio (by positivity)).mp
    have h : (L M + a) / 2 ≤ (j : ℝ) := Nat.le_ceil _
    unfold L at h
    linarith
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans_le hM)
  have hl : L n ≤ 2*(j:ℝ)-a :=
    (logb_le_iff_le_rpow one_lt_goldenRatio hn).mpr
      (Nat.floor_le (rpow_pos_of_pos goldenRatio_pos _).le)
  have hu : 2*(j:ℝ)-a < L (n+1) := by
    by_contra! h
    have hh : ((n+1 : ℕ) : ℝ) ≤ x :=
      (logb_le_iff_le_rpow one_lt_goldenRatio (by positivity)).mp h
    have hx : x < (n : ℝ)+1 := Nat.lt_floor_add_one _
    push_cast at hh
    linarith
  have gap : L (n+1) ≤ L n + ε := by
    have hs : (1 : ℝ) / (φ^ε-1) ≤ n := by
      apply (Nat.le_ceil _).trans
      exact Nat.cast_le.mpr (by unfold M at hM; omega)
    have hh := (div_le_iff₀ hφ).mp hs
    apply (logb_le_iff_le_rpow one_lt_goldenRatio (by positivity)).mpr
    unfold L
    rw [rpow_add goldenRatio_pos, rpow_logb goldenRatio_pos one_lt_goldenRatio.ne' hn]
    push_cast
    linarith
  refine ⟨n, by unfold M at hM; omega, ?_, ?_⟩
  · have h : ⌈(L n + a)/2⌉₊ ≤ j := Nat.ceil_le.mpr (by linarith)
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    unfold rounding evenLength
    push_cast
    linarith
  · have h : j < ⌈(L (n+1) + a)/2⌉₊ := Nat.lt_ceil.mpr (by linarith)
    have h' := Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt h)
    unfold rounding evenLength
    push_cast at h' ⊢
    linarith

include hk hm ha in
theorem phase_frequently {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, -(6*(m:ℝ)+3) - a - ε ≤ remainder k n := by
  have h := (rounding_jump a (half_pos hε)).and_eventually
    ((phase_lower hk hm ha).and (sharp_error.eventually (gt_mem_nhds (half_pos hε))))
  apply h.mono
  rintro n ⟨⟨hr,_⟩,hl,he⟩
  linarith

/-- Cost beyond 9k for the rounded construction at a favorable phase. -/
def parityCost (k : ℕ) : ℝ :=
  if Odd k then 14 else 15 - logb φ (3 - φ)

private lemma odd_slack : φ ^ (-(2:ℝ)) = 2 - φ := by
  rw [rpow_neg goldenRatio_pos.le, rpow_two, goldenRatio_sq]
  have hp : 0 < φ + 1 := by linarith [goldenRatio_pos]
  rw [inv_eq_one_div, div_eq_iff hp.ne']
  nlinarith [goldenRatio_sq]

include hk in
/-- Choose the fewest pairs of branches allowed by the sharp weight
bound, then take equality in the slack constraint. -/
theorem phase_parity {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ n : ℕ in atTop, -(9*(k:ℝ) + parityCost k) - 2 - ε ≤ remainder k n) ∧
    (∃ᶠ n : ℕ in atTop, -(9*(k:ℝ) + parityCost k) - ε ≤ remainder k n) := by
  let b := (3*k+4)/2
  have hb : 3*k+3 ≤ 2*b := by unfold b; omega
  obtain ⟨t, ht, he⟩ : ∃ t : ℝ, φ^(-t) + φ + 1 + 3*k ≤ (2:ℝ)*b ∧
      6*(b:ℝ) + 3 + t = 9*(k:ℝ) + parityCost k := by
    by_cases h : Odd k
    · have ho := Nat.odd_iff.mp h
      have he : (2:ℝ)*b = 3*(k:ℝ)+3 := by
        exact_mod_cast (show 2*b = 3*k+3 by unfold b; omega)
      refine ⟨2, ?_, ?_⟩
      · rw [odd_slack]
        linarith
      · rw [parityCost, ite_eq_left h]
        linarith
    · have ho := mt Nat.odd_iff.mpr h
      have he : (2:ℝ)*b = 3*(k:ℝ)+4 := by
        exact_mod_cast (show 2*b = 3*k+4 by unfold b; omega)
      refine ⟨-logb φ (3-φ), ?_, ?_⟩
      · rw [neg_neg, rpow_logb goldenRatio_pos one_lt_goldenRatio.ne'
          (by linarith [goldenRatio_lt_two])]
        linarith
      · rw [parityCost, ite_eq_right h]
        linarith
  rw [← he]
  constructor
  · filter_upwards [phase_eventually hk hb ht hε] with n h
    linarith
  · exact (phase_frequently hk hb ht hε).mono fun n h => by linarith

#print axioms phase_parity
#print axioms rounding_jump
#print axioms phase_frequently
#print axioms phase_lower
#print axioms phase_eventually

end EdgeLoss
