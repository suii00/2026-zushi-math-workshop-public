module

public import EdgeLoss.SharpCount
public import EdgeLoss.FreeCount

@[expose] public section

/-!
## 問題13　頂点数に応じて奇数長の道を選んだときの下界

`L n + a` を直上の偶数（すでに偶数ならそのまま）に丸める。
係数 a は `φ^(-a) + φ + 3*k ≤ 2*m` を満たす任意の実数。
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

/-- Varying the attachment set supplies N free bits except for one
distinguished vertex and the independent set that must stay clear.
Together with the choice of core this pays for N+1 vertices, up to
a factor polynomial in n. -/
theorem attachment_bits {N k n : ℕ}
    (hc : 2^N.choose 2 ≤ 4 * Nat.card (Good N))
    (hu : Nat.card (Good N) * 2^(N - (⌊5*D N⌋₊+1)) ≤ ED k n * n.factorial) :
    2^(N+1).choose 2 ≤ 2^(⌊5*D N⌋₊+3) * ED k n * n.factorial := by
  let u := ⌊5*D N⌋₊+1
  have he : (N+1).choose 2 = N + N.choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  calc
    _ ≤ 2^(u + (N - u) + N.choose 2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^u * 2^(N-u) * 2^N.choose 2 := by rw [pow_add, pow_add]
    _ ≤ 2^u * 2^(N-u) * (4 * Nat.card (Good N)) := Nat.mul_le_mul_left _ hc
    _ = 2^(u+2) * (Nat.card (Good N) * 2^(N-u)) := by rw [pow_add]; ring
    _ ≤ 2^(⌊5*D N⌋₊+3) * ED k n * n.factorial := by
      rw [mul_assoc (2^(⌊5*D N⌋₊+3))]
      exact Nat.mul_le_mul_left _ hu

/-- Reinsert the cost of the reserved vertices into the explicit
nonlinear overhead of the sorted-row count. -/
private theorem free_count_bits :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 1 ≤ N → N ≤ n →
      logb 2 (Counting.i n) + logb 2 n.factorial + ((⌊5*D N⌋₊+3 : ℕ) : ℝ) ≤
        (n.choose 2 : ℝ) + (1 + 10*D n^2) := by
  have hlog : Tendsto D atTop atTop :=
    (tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [scales, class_bits, hlog.eventually (eventually_ge_atTop 2)] with n hs hi hD
  obtain ⟨hn,_,_,_,hd,_⟩ := hs
  have hn' : (16:ℝ) ≤ n := by exact_mod_cast hn
  intro N hp hN
  have h₁ : 0 ≤ D N := logb_nonneg (by norm_num) (by exact_mod_cast hp)
  have h₂ : D N ≤ D n := logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hN)
  have hf := Nat.floor_le (show 0 ≤ 5 * D N by linarith)
  let d := 2 * (Nat.log 2 n + 1)
  have hsize : (d : ℝ) ≤ 2 * (D n + 1) := by
    unfold d
    push_cast
    linarith [(digit_bounds n (by omega)).1]
  have hdn : d ≤ n := by
    exact_mod_cast (show (d : ℝ) ≤ n by nlinarith [sq_nonneg (D n - 2)])
  obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le hdn
  have hm : m^2 ≤ 2^d := by
    unfold d
    rw [mul_comm 2, pow_mul]
    exact Nat.pow_le_pow_left ((show m ≤ n by omega).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le) 2
  have hu := distinguished_bits (by omega) he hm hi.1
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsize (by linarith : 0 ≤ D n)]

theorem remainder_free : ∀ᶠ n : ℕ in atTop, ∀ (k N : ℕ), 1 ≤ N → N+1 ≤ n →
    2^(N+1).choose 2 ≤ 2^(⌊5*D N⌋₊+3) * ED k n * n.factorial →
    L n - (n - ((N+1:ℕ):ℝ)) - (1 + 10 * D n ^ 2) / n ≤ remainder k n := by
  filter_upwards [free_count_bits, class_bits, eventually_gt_atTop 0] with n hd hi hn
  intro k N hp hN hc
  have h := hd N hp (by omega)
  have hi' := hi.1
  have he := (log_lower _ (ED k n) _ n hn hc).1
  have hf := Nat.factorial_pos n
  have hl : (2 : ℝ)^(N+1).choose 2 ≤ 2^(⌊5*D N⌋₊+3) * (ED k n : ℝ) * n.factorial := by
    exact_mod_cast hc
  have hr := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hl
  rw [pow2_log, logb_mul (by positivity) (by positivity),
    logb_mul (by positivity) (by positivity), pow2_log] at hr
  have hn' : (0 : ℝ) < n := by positivity
  have hN' : ((N+1:ℕ) : ℝ) ≤ n := by exact_mod_cast hN
  rw [Nat.cast_choose_two] at h hr
  unfold remainder
  rw [logb_div (by positivity) (by positivity)]
  field_simp
  nlinarith only [h, hr, hN', sq_nonneg ((n:ℝ) - ((N+1:ℕ):ℝ))]

variable {k m : ℕ} {a : ℝ}
  (hk : 0 < k) (hm : 3*k+2 ≤ 2*m)
  (ha : φ^(-a) + φ + 3*k ≤ (2:ℝ)*m)

/-- A fixed shift works simultaneously for every admissible pair
of branch count and loss. The margin of 12 accommodates the rounding
of 3k+2 to an even number when 9k+2L ≤ n. -/
theorem phase_range (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ k m : ℕ, 0 < k → 3*k+2 ≤ 2*m →
      φ^(-a) + φ + 3*k ≤ (2:ℝ)*m → 6*(m:ℝ) + 2*L n ≤ n+12 →
      0 < ED k n ∧
      -(6*(m:ℝ)+2) - a - rounding a n - (1 + 10 * D n ^ 2) / n ≤ remainder k n := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (many_good.and typical_core)
  filter_upwards [remainder_free, rounding_bounds a, length_bounds a 0,
    tendsto_L.eventually (eventually_ge_atTop (a+N₀+20))] with n h hr hl hL
  intro k m hk hm ha hroom
  have room : 6*m+6+N₀ + evenLength a n ≤ n := by
    unfold rounding at hr
    exact_mod_cast (show 6*(m:ℝ)+6+N₀ + evenLength a n ≤ n by linarith)
  let l := evenLength a n
  have hsize : 6*m + 3 + l ≤ n := by unfold l; omega
  obtain ⟨N, he⟩ := Nat.exists_eq_add_of_le hsize
  have hN : 3 ≤ N ∧ N₀ ≤ N := by unfold l at he; omega
  obtain ⟨hc,hcore⟩ := hN₀ N hN.2
  have hw := weight_le (N := N) (by omega : 0 < n) (by omega) hr.1
  have hl' : Even l := even_two_mul _
  have hu := lower_free k n m l N hk hm hl' hl.1 (by unfold l; linarith) he hN.1 hcore
  have hh := attachment_bits hc hu
  have hn : (n : ℝ) = 6 * (m : ℝ) + 3 + (l : ℝ) + N := by exact_mod_cast he
  refine ⟨(log_lower _ _ _ _ (by omega : 0 < n) hh).1, ?_⟩
  refine le_trans (le_of_eq ?_) (h k N (by omega) (by omega) hh)
  unfold rounding
  unfold l at hn
  push_cast
  linarith

include hk hm ha in
theorem phase_lower :
    ∀ᶠ n : ℕ in atTop,
      -(6*(m:ℝ)+2) - a - rounding a n - (1 + 10 * D n ^ 2) / n ≤ remainder k n := by
  filter_upwards [phase_range a, scales, eventually_ge_atTop (12*m)] with n h hs hn
  have hm' : 12*(m:ℝ) ≤ n := by exact_mod_cast hn
  exact (h k m hk hm ha (by nlinarith [hs.2.2.2.1, sq_nonneg (L n - 2)])).2

include hk hm ha in
theorem phase_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, -(6*(m:ℝ)+4) - a - ε ≤ remainder k n := by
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
    ∃ᶠ n : ℕ in atTop, -(6*(m:ℝ)+2) - a - ε ≤ remainder k n := by
  have h := (rounding_jump a (half_pos hε)).and_eventually
    ((phase_lower hk hm ha).and (sharp_error.eventually (gt_mem_nhds (half_pos hε))))
  apply h.mono
  rintro n ⟨⟨hr,_⟩,hl,he⟩
  linarith

/-- Cost beyond 9k for the rounded construction at a favorable phase. -/
def parityCost (k : ℕ) : ℝ :=
  if Even k then 10 else 11 - logb φ (3 - φ)

private lemma even_slack : φ ^ (-(2:ℝ)) = 2 - φ := by
  rw [rpow_neg goldenRatio_pos.le, rpow_two, goldenRatio_sq]
  have hp : 0 < φ + 1 := by linarith [goldenRatio_pos]
  rw [inv_eq_one_div, div_eq_iff hp.ne']
  nlinarith [goldenRatio_sq]

/-- The shift realizing equality in the slack constraint. -/
def parityShift (k : ℕ) : ℝ :=
  if Even k then 2 else -logb φ (3-φ)

theorem parity_parameters (k : ℕ) :
    let b := (3*k+3)/2
    φ^(-parityShift k) + φ + 3*k ≤ (2:ℝ)*b ∧
      6*(b:ℝ) + 2 + parityShift k = 9*(k:ℝ) + parityCost k := by
  let b := (3*k+3)/2
  by_cases h : Even k
  · have ho := Nat.even_iff.mp h
    have he : (2:ℝ)*b = 3*(k:ℝ)+2 := by
      exact_mod_cast (show 2*b = 3*k+2 by unfold b; omega)
    change _ ≤ (2:ℝ)*b ∧ 6*(b:ℝ) + 2 + _ = _
    rw [parityShift, parityCost, ite_eq_left h, ite_eq_left h, even_slack]
    constructor <;> linarith
  · have ho := mt Nat.even_iff.mpr h
    have he : (2:ℝ)*b = 3*(k:ℝ)+3 := by
      exact_mod_cast (show 2*b = 3*k+3 by unfold b; omega)
    change _ ≤ (2:ℝ)*b ∧ 6*(b:ℝ) + 2 + _ = _
    rw [parityShift, parityCost, ite_eq_right h, ite_eq_right h, neg_neg,
      rpow_logb goldenRatio_pos one_lt_goldenRatio.ne' (by linarith [goldenRatio_lt_two])]
    constructor <;> linarith

include hk in
/-- Choose the fewest pairs of branches allowed by the sharp weight
bound, then take equality in the slack constraint. -/
theorem phase_parity {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ n : ℕ in atTop, -(9*(k:ℝ) + parityCost k) - 2 - ε ≤ remainder k n) ∧
    (∃ᶠ n : ℕ in atTop, -(9*(k:ℝ) + parityCost k) - ε ≤ remainder k n) := by
  let b := (3*k+3)/2
  have hb : 3*k+2 ≤ 2*b := by unfold b; omega
  obtain ⟨ht, he⟩ := parity_parameters k
  rw [← he]
  constructor
  · filter_upwards [phase_eventually hk hb ht hε] with n h
    linarith
  · exact (phase_frequently hk hb ht hε).mono fun n h => by linarith

include hk in
theorem remainder_bdd : IsBoundedUnder (· ≤ ·) atTop (remainder k) := by
  refine ⟨offset + 17, eventually_map.mpr ?_⟩
  filter_upwards [class_bits, ed_bits k hk, eventually_gt_atTop 0] with n hi he hn
  have h₀ := hi.1
  have h₁ := he.1
  change remainder k n ≤ _
  unfold remainder
  rw [logb_div (by positivity) (by positivity), ← le_sub_iff_add_le,
      div_le_iff₀ (by positivity : 0 < (n : ℝ))]
  linarith [hi.2.1,he.2.2]

include hk in
theorem phase_limits :
    -(9*(k:ℝ)+parityCost k) - 2 ≤ liminf (remainder k) atTop ∧
    -(9*(k:ℝ)+parityCost k) ≤ limsup (remainder k) atTop := by
  have hb := remainder_bdd hk
  constructor
  · apply le_of_forall_pos_le_add
    intro ε hε
    exact sub_le_iff_le_add.mp (le_liminf_of_le hb.isCoboundedUnder_ge (phase_parity hk hε).1)
  · apply le_of_forall_pos_le_add
    intro ε hε
    exact sub_le_iff_le_add.mp (le_limsup_of_frequently_le (phase_parity hk hε).2 hb)

theorem phase_one :
    logb φ (3-φ) - 22 ≤ liminf (remainder 1) atTop ∧
    logb φ (3-φ) - 20 ≤ limsup (remainder 1) atTop := by
  have h := phase_limits (k := 1) one_pos
  norm_num [parityCost] at h
  constructor <;> linarith

#print axioms phase_limits
#print axioms phase_one
#print axioms attachment_bits
#print axioms remainder_free
#print axioms phase_parity
#print axioms rounding_jump
#print axioms phase_frequently
#print axioms phase_range
#print axioms phase_lower
#print axioms phase_eventually

end EdgeLoss
