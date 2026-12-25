module

public import EdgeLoss.Scale

@[expose] public section

/-! The entropy profile in the fixed-loss count. The periodic extension
is taken only after restricting the clipped profile to [0,1]. -/

noncomputable section
namespace EdgeLoss.Profile
open Real Set Filter
open scoped goldenRatio Topology

def cap := logb φ (3/2)

private lemma phi_half : (3:ℝ)/2 < φ := by
  nlinarith [one_lt_goldenRatio, goldenRatio_sq]

theorem cap_range : 0 < cap ∧ cap < 1 := by
  unfold cap
  refine ⟨logb_pos one_lt_goldenRatio (by norm_num), ?_⟩
  rw [logb_lt_iff_lt_rpow one_lt_goldenRatio (by norm_num), rpow_one]
  exact phi_half

def q (t : ℝ) := φ ^ t - 1
def raw (t : ℝ) := binEntropy (q t) / log 2
def profile (t : ℝ) := raw (min t cap) - t

private lemma q_cap : q cap = 2⁻¹ := by
  rw [q,cap,rpow_logb goldenRatio_pos one_lt_goldenRatio.ne' (by norm_num)]
  norm_num

private lemma q_mono : StrictMono q :=
  fun _ _ h => sub_lt_sub_right (rpow_lt_rpow_of_exponent_lt one_lt_goldenRatio h) _

private lemma q_zero : q 0 = 0 := by simp [q]

theorem profile_formula (t : ℝ) :
    profile t = binEntropy (min (1/2) (φ ^ t - 1)) / log 2 - t := by
  unfold profile raw
  rw [q_mono.monotone.map_min, q_cap, min_comm]
  simp [q]

private lemma cont : Continuous raw :=
  (binEntropy_continuous.comp
    ((continuous_const_rpow goldenRatio_ne_zero).sub continuous_const)).div_const _

theorem profile_continuous : Continuous profile :=
  (cont.comp (continuous_id.min continuous_const)).sub continuous_id

@[simp] theorem profile_zero : profile 0 = 0 := by
  simp [profile, min_eq_left cap_range.1.le, raw, q_zero]

private lemma raw_cap : raw cap = 1 := by
  rw [raw,q_cap,binEntropy_two_inv,div_self (log_pos (by norm_num : (1:ℝ)<2)).ne']

@[simp] theorem profile_one : profile 1 = 0 := by
  rw [profile,min_eq_right cap_range.2.le,raw_cap,sub_self]

private def speed (t : ℝ) := log φ * φ ^ t

private lemma exp_deriv (t : ℝ) : HasDerivAt (fun x : ℝ => φ ^ x) (speed t) t := by
  simpa [speed] using HasDerivAt.const_rpow goldenRatio_pos (hasDerivAt_id' t)

private lemma q_deriv (t : ℝ) : HasDerivAt q (speed t) t :=
  (exp_deriv t).sub_const 1

private def slope (t : ℝ) := (log (1-q t) - log (q t)) * speed t / log 2

private def second (t : ℝ) :=
  ((-speed t / (1-q t) - speed t / q t) * speed t +
    (log (1-q t) - log (q t)) * (log φ * speed t)) / log 2

private lemma q_range {t : ℝ} (ht : t ∈ interior (Icc 0 cap)) :
    0 < q t ∧ q t < 1 := by
  rw [interior_Icc] at ht
  constructor
  · simpa [q_zero] using q_mono ht.1
  · have := q_mono ht.2
    rw [q_cap] at this
    linarith

private lemma second_nonpos {t : ℝ} (ht : t ∈ interior (Icc 0 cap)) :
    second t ≤ 0 := by
  obtain ⟨hp,hu⟩ := q_range ht
  have hc := log_pos one_lt_goldenRatio
  have ht' := rpow_pos_of_pos goldenRatio_pos t
  have hs : 0 < speed t := mul_pos hc ht'
  have hd : log (1-q t) - log (q t) ≤ φ ^ t / q t := by
    rw [← log_div (by linarith) hp.ne']
    apply (log_le_sub_one_of_pos (div_pos (by linarith) hp)).trans
    have h : (1-q t) / q t ≤ φ ^ t / q t := by
      apply div_le_div_of_nonneg_right _ hp.le
      unfold q at *
      linarith
    linarith
  have he := mul_le_mul_of_nonneg_right hd (mul_pos hc hs).le
  rw [show φ ^ t / q t * (log φ * speed t) = speed t / q t * speed t by
    unfold speed
    ring] at he
  apply div_nonpos_of_nonpos_of_nonneg _ (log_pos (by norm_num : (1:ℝ)<2)).le
  have h₀ := mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (sub_nonneg.mpr hu.le)) hs.le
  linarith

private lemma raw_concave : ConcaveOn ℝ (Icc 0 cap) raw := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := slope) (f'' := second)
    (convex_Icc _ _) cont.continuousOn
  · intro t ht
    obtain ⟨hp,hu⟩ := q_range ht
    exact (((hasDerivAt_binEntropy hp.ne' hu.ne).comp t (q_deriv t)).div_const _).hasDerivWithinAt
  · intro t ht
    obtain ⟨hp,hu⟩ := q_range ht
    have h := q_deriv t
    have g := ((h.const_sub 1).log (by linarith)).sub (h.log hp.ne')
    exact ((g.mul ((exp_deriv t).const_mul (log φ))).div_const _).hasDerivWithinAt
  · exact fun _ ht => second_nonpos ht

private lemma raw_mono : MonotoneOn raw (Icc 0 cap) := by
  have range : MapsTo q (Icc 0 cap) (Icc 0 (2:ℝ)⁻¹) := by
    intro t ht
    exact ⟨q_zero ▸ q_mono.monotone ht.1, (q_mono.monotone ht.2).trans_eq q_cap⟩
  intro s hs t ht h
  exact div_le_div_of_nonneg_right
    (binEntropy_strictMonoOn.monotoneOn (range hs) (range ht) (q_mono.monotone h))
    (log_pos (by norm_num : (1:ℝ) < 2)).le

theorem profile_concave : ConcaveOn ℝ (Icc 0 1) profile := by
  have he : (fun t => min t cap) '' Icc (0:ℝ) 1 = Icc 0 cap := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨le_min hx.1 cap_range.1.le, min_le_right _ _⟩
    · intro ht
      exact ⟨t,⟨ht.1,ht.2.trans cap_range.2.le⟩, min_eq_left ht.2⟩
  have hc : ConcaveOn ℝ (Icc 0 1) (fun t => min t cap) :=
    (concaveOn_id (convex_Icc _ _)).inf (concaveOn_const cap (convex_Icc _ _))
  have hg : ConcaveOn ℝ (Icc 0 1) (raw ∘ (fun t => min t cap)) :=
    ConcaveOn.comp (by rw [he]; exact raw_concave) hc (by rw [he]; exact raw_mono)
  exact hg.sub (convexOn_id (convex_Icc _ _))

theorem profile_pos {t : ℝ} (ht : 0 < t) (hu : t < 1) : 0 < profile t := by
  rcases le_total cap t with h|h
  · rw [profile,min_eq_right h,raw_cap]
    linarith
  have hp : 0 < profile cap := by
    rw [profile,min_self,raw_cap]
    linarith [cap_range.2]
  have h₁ := div_pos ht cap_range.1
  have h₂ := (div_le_one cap_range.1).mpr h
  have hz := profile_concave.2 (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp)
    ⟨cap_range.1.le,cap_range.2.le⟩ (sub_nonneg.mpr h₂) h₁.le (sub_add_cancel _ _)
  simp only [smul_eq_mul,profile_zero,mul_zero,zero_add,div_mul_cancel₀ _ cap_range.1.ne'] at hz
  exact (mul_pos h₁ hp).trans_le hz


/-- Use the phase with a minus sign in front of the logarithm. -/
def wave (t : ℝ) : ℝ := profile (Int.fract t)

theorem wave_continuous : Continuous wave :=
  profile_continuous.continuousOn.comp_fract'' (by simp)

@[simp] theorem wave_zero : wave 0 = 0 := by simp [wave]

lemma wave_on {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : wave x = profile x := by
  rcases hx.2.eq_or_lt with rfl|h
  · simp [wave]
  rw [wave,Int.fract_eq_self.mpr ⟨hx.1,h⟩]

private lemma chord {u v x y : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (hx : u ≤ x) (hx' : x ≤ v) (hs : x+y = u+v) :
    profile u + profile v ≤ profile x + profile y := by
  rcases (hx.trans hx').eq_or_lt with h|h
  · rw [show x = u by linarith, show y = v by linarith]
  let a := (v-x)/(v-u)
  let b := (x-u)/(v-u)
  have h₁ : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have h₂ : 0 ≤ b := div_nonneg (by linarith) (by linarith)
  have hd : 0 < v-u := by linarith
  have h₃ : a+b = 1 := by unfold a b; field_simp; ring
  have he : a*u+b*v = x := by unfold a b; field_simp; ring
  have he' : b*u+a*v = y := by
    rw [show y = u+v-x by linarith]
    unfold a b
    field_simp
    ring
  have l := profile_concave.2 ⟨hu,h.le.trans hv⟩ ⟨hu.trans h.le,hv⟩ h₁ h₂ h₃
  have r := profile_concave.2 ⟨hu,h.le.trans hv⟩ ⟨hu.trans h.le,hv⟩ h₂ h₁
    (by linarith)
  simp only [smul_eq_mul,he,he'] at l r
  linarith [congrArg (fun z => z * (profile u + profile v)) h₃]

theorem wave_add (x y : ℝ) : wave (x+y) ≤ wave x + wave y := by
  have he : wave (x+y) = wave (Int.fract x + Int.fract y) := by
    simp [wave,Int.fract_add_fract,Int.fract_fract_add]
  rw [he]
  have hx := Int.fract_nonneg x
  have hy := Int.fract_nonneg y
  have hx' := Int.fract_lt_one x
  have hy' := Int.fract_lt_one y
  rcases le_total (Int.fract x + Int.fract y) 1 with h|h
  · rw [wave_on ⟨add_nonneg hx hy,h⟩]
    simpa only [profile_zero,zero_add,wave] using
      chord (le_refl (0:ℝ)) h hx (by linarith) (y := Int.fract y) (by ring)
  · have hw : wave (Int.fract x + Int.fract y) = wave (Int.fract x + Int.fract y - 1) := by
      simp [wave]
    rw [hw,wave_on ⟨by linarith,by linarith⟩]
    simpa only [profile_one,add_zero,wave] using
      chord (sub_nonneg.mpr h) (le_refl (1:ℝ)) (by linarith : Int.fract x + Int.fract y - 1 ≤ Int.fract x)
        hx'.le (y := Int.fract y) (by ring)

/-- Formula for the binary logarithm of a ratio, divided by the order. -/
def change (d t : ℝ) := -d + wave (t-d) - wave t

lemma change_continuous (d : ℝ) : Continuous (change d) :=
  (continuous_const.add (wave_continuous.comp (continuous_id.sub continuous_const))).sub
    wave_continuous

lemma bounds (d t : ℝ) : change d t ∈ Icc (-d-wave d) (-d+wave (-d)) := by
  have hu : wave (t-d) ≤ wave t + wave (-d) := by
    rw [sub_eq_add_neg]
    exact wave_add _ _
  have hl := wave_add (t-d) d
  rw [sub_add_cancel] at hl
  unfold change
  constructor <;> linarith

lemma change_range (d : ℝ) : range (change d) = Icc (-d-wave d) (-d+wave (-d)) := by
  refine Set.Subset.antisymm (by rintro _ ⟨t,rfl⟩; exact bounds d t) ?_
  have h : change d (Int.fract d) = -d-wave d := by
    simp only [change,wave,Int.fract_fract_sub,sub_self,Int.fract_zero,profile_zero,
      add_zero,Int.fract_fract]
  have h' : change d 0 = -d+wave (-d) := by simp [change]
  rw [← h, ← h']
  exact (intermediate_value_Icc' (Int.fract_nonneg d)
    (change_continuous d).continuousOn).trans (image_subset_range _ _)

/-- Every phase can be sampled along orders tending to infinity. -/
theorem sample (a d t : ℝ) : ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
    Tendsto (fun i => change d (a - L (s i))) atTop (𝓝 (change d t)) := by
  let x (i : ℕ) : ℝ := φ ^ ((i:ℝ)+a-t)
  have hx : Tendsto x atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one φ one_lt_goldenRatio).comp
      (show Tendsto (fun i : ℕ => (i:ℝ)+a-t) atTop atTop by
        simp only [sub_eq_add_neg]
        exact tendsto_atTop_add_const_right _ _
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  let s (i : ℕ) := ⌊x i⌋₊
  have hs : Tendsto s atTop atTop := tendsto_nat_floor_atTop.comp hx
  refine ⟨s,hs,?_⟩
  have hlog : Tendsto (fun i => logb φ ((s i:ℝ) / x i)) atTop (𝓝 0) := by
    simpa only [logb_one,Function.comp_apply,s] using
      (tendsto_nat_floor_div_atTop.comp hx).logb (b := φ) (by norm_num)
  have hphase := hlog.const_sub t
  rw [sub_zero] at hphase
  apply ((change_continuous d).continuousAt.tendsto.comp hphase).congr'
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with i hi
  have hpos : (0:ℝ) < s i := Nat.cast_pos.mpr hi
  have hxp : 0 < x i := rpow_pos_of_pos goldenRatio_pos _
  simp only [Function.comp_apply,logb_div hpos.ne' hxp.ne',x,
    logb_rpow goldenRatio_pos one_lt_goldenRatio.ne']
  rw [show t - (logb φ (s i) - (i + a - t)) = a - L (s i) + (i:ℝ) by unfold L; ring]
  unfold change wave
  rw [add_sub_right_comm (a - L (s i)) (i:ℝ) d,Int.fract_add_natCast,Int.fract_add_natCast]

/-- This hypothesis is the counting step, proved separately in AllExponent.md. -/
def Approx (u : ℕ → ℝ) (a d : ℝ) : Prop :=
  Tendsto (fun n => u n - change d (a - L n)) atTop (𝓝 0)

theorem limits {u : ℕ → ℝ} {a d : ℝ} (h : Approx u a d) (z : ℝ) :
    (∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧ Tendsto (u ∘ s) atTop (𝓝 z)) ↔
      z ∈ Icc (-d-wave d) (-d+wave (-d)) := by
  unfold Approx at h
  constructor
  · rintro ⟨s,hs,hz⟩
    have hp : Tendsto (fun i => change d (a - L (s i))) atTop (𝓝 z) := by
      simpa only [Function.comp_def,sub_zero,sub_sub_cancel] using hz.sub (h.comp hs)
    exact isClosed_Icc.mem_of_tendsto hp (Eventually.of_forall fun i => bounds d _)
  · rw [← change_range]
    rintro ⟨t,rfl⟩
    obtain ⟨s,hs,ht⟩ := sample a d t
    refine ⟨s,hs,?_⟩
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using (h.comp hs).add ht

theorem converges_iff {u : ℕ → ℝ} {a d : ℝ} (h : Approx u a d) (z : ℝ) :
    Tendsto u atTop (𝓝 z) ↔ z = -d ∧ ∃ j : ℤ, d = j := by
  have hi : (∃ j : ℤ, d = j) → Tendsto u atTop (𝓝 (-d)) := by
    rintro ⟨j,hj⟩
    subst d
    unfold Approx change wave at h
    simpa only [Int.fract_sub_intCast,add_sub_cancel_right,sub_add_cancel,zero_add]
      using h.add_const (-(j:ℝ))
  constructor
  · intro hu
    have he : ∀ t : ℝ, z = change d t := by
      intro t
      obtain ⟨s,hs,ht⟩ := (limits h (change d t)).mpr (bounds d t)
      exact tendsto_nhds_unique (hu.comp hs) ht
    have hz : Int.fract d = 0 := by
      by_contra hf
      have hp : 0 < wave d :=
        profile_pos (lt_of_le_of_ne (Int.fract_nonneg d) (Ne.symm hf)) (Int.fract_lt_one d)
      have hn : 0 < wave (-d) :=
        profile_pos (lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm
          (mt Int.fract_neg_eq_zero.mp hf))) (Int.fract_lt_one _)
      have h₁ := he d
      have h₂ := he 0
      simp only [change, sub_self, wave_zero, zero_sub] at h₁ h₂
      linarith
    obtain ⟨j,hj⟩ := Int.fract_eq_zero_iff.mp hz
    exact ⟨tendsto_nhds_unique hu (hi ⟨j,hj.symm⟩),j,hj.symm⟩
  · rintro ⟨rfl,hj⟩
    exact hi hj

/-- Integer coefficient test for the ratio of two normalized prices. -/
def NormOne (x : ℝ) : Prop :=
  ∃ u v : ℤ, x = (u:ℝ) + v*φ ∧ |u^2+u*v-v^2| = 1

private lemma norm_cast (u v : ℤ) :
    |u^2+u*v-v^2| = 1 ↔ |((u:ℝ)+v*φ)*(u+v*ψ)| = 1 := by
  rw [show ((u:ℝ)+v*φ)*(u+v*ψ) = (u:ℝ)^2+u*v-(v:ℝ)^2 by
    calc
      _ = (u:ℝ)^2+u*v*(φ+ψ)+v^2*(φ*ψ) := by ring
      _ = _ := by rw [goldenRatio_add_goldenConj,goldenRatio_mul_goldenConj]; ring]
  exact_mod_cast Iff.rfl

private lemma NormOne.mul {x y : ℝ} (hx : NormOne x) (hy : NormOne y) : NormOne (x*y) := by
  obtain ⟨a,b,rfl,h⟩ := hx
  obtain ⟨c,d,rfl,g⟩ := hy
  let u := a*c+b*d
  let v := a*d+b*c+b*d
  have pair (z : ℝ) (hz : z^2 = z+1) :
      ((a:ℝ)+b*z)*(c+d*z) = (u:ℝ)+v*z := by
    unfold u v
    push_cast
    linear_combination (b:ℝ)*d*hz
  refine ⟨u,v,pair φ goldenRatio_sq,(norm_cast u v).mpr ?_⟩
  rw [← pair φ goldenRatio_sq, ← pair ψ goldenConj_sq, mul_mul_mul_comm, abs_mul,
    (norm_cast a b).mp h, (norm_cast c d).mp g,one_mul]

private lemma NormOne.zpow (j : ℤ) : NormOne (φ^j) := by
  have h : NormOne φ := ⟨0,1,by simp,by norm_num⟩
  have g : NormOne φ⁻¹ := ⟨-1,1,by push_cast; rw [inv_goldenRatio]; linarith
    [goldenRatio_add_goldenConj],by norm_num⟩
  induction j using Int.induction_on with
  | zero => exact ⟨1,0,by simp,by norm_num⟩
  | succ i ih => rw [zpow_add₀ goldenRatio_ne_zero,zpow_one]; exact ih.mul h
  | pred i ih => rw [zpow_sub₀ goldenRatio_ne_zero,zpow_one,div_eq_mul_inv]; exact ih.mul g

private lemma norm_interval {y : ℝ} (hy : NormOne y) (hl : 1 ≤ y) (hu : y < φ) :
    y = 1 := by
  obtain ⟨u,v,he,h⟩ := hy
  have hp : 0 < y := by linarith
  let z := (u:ℝ)+v*ψ
  have hz : y*|z| = 1 := by
    have hh := (norm_cast u v).mp h
    rwa [← he,abs_mul,abs_of_pos hp] at hh
  have h₁ : y+|z| < φ-ψ := by
    apply lt_of_mul_lt_mul_left _ hp.le
    nlinarith [mul_pos (sub_pos.mpr hu)
      (show 0 < y+ψ by linarith [neg_one_lt_goldenConj]), goldenRatio_mul_goldenConj]
  have h₂ : |(v:ℝ)| * (φ-ψ) < φ-ψ := by
    rw [← abs_of_pos (show 0 < φ-ψ by linarith [goldenConj_neg]), ← abs_mul,
      show (v:ℝ)*(φ-ψ) = y-z by unfold z; rw [he]; ring]
    apply lt_of_le_of_lt (abs_sub _ _)
    rw [abs_of_pos hp, abs_of_pos (show 0 < φ-ψ by linarith [goldenConj_neg])]
    exact h₁
  have hv : |(v:ℝ)| < 1 :=
    lt_of_mul_lt_mul_right (by simpa using h₂ : |(v:ℝ)| * (φ-ψ) < 1*(φ-ψ))
      (by linarith [goldenConj_neg] : 0 ≤ φ-ψ)
  have hv' : |v| < 1 := by exact_mod_cast hv
  have hv0 : v = 0 := by rw [abs_lt] at hv'; omega
  simp only [hv0,Int.cast_zero,zero_mul,add_zero] at he
  have hu' : (u:ℝ) < 2 := by linarith [goldenRatio_lt_two]
  have hl' : (1:ℝ) ≤ u := by linarith
  have hu0 : u = 1 := by
    have h₁ : u < 2 := by exact_mod_cast hu'
    have h₂ : 1 ≤ u := by exact_mod_cast hl'
    omega
  simp [he,hu0]

theorem integer_log_iff {x : ℝ} (hx : 0 < x) :
    (∃ j : ℤ, logb φ x = j) ↔ NormOne x := by
  constructor
  · rintro ⟨j,h⟩
    have hp := NormOne.zpow j
    rwa [← rpow_intCast, ← h, rpow_logb goldenRatio_pos one_lt_goldenRatio.ne' hx] at hp
  · intro hu
    let j := ⌊logb φ x⌋
    let y := x * φ ^ (-j)
    have hy : NormOne y := hu.mul (NormOne.zpow (-j))
    have hp : 0 < y := mul_pos hx (zpow_pos goldenRatio_pos _)
    have he : logb φ y = logb φ x - j := by
      rw [show y = x * φ ^ ((-j:ℤ):ℝ) by rw [rpow_intCast], logb_mul hx.ne'
        (rpow_pos_of_pos goldenRatio_pos _).ne',logb_rpow goldenRatio_pos one_lt_goldenRatio.ne',
        Int.cast_neg,sub_eq_add_neg]
    have hl : 1 ≤ y := by
      rw [← logb_le_logb one_lt_goldenRatio one_pos hp,logb_one,he]
      exact sub_nonneg.mpr (Int.floor_le _)
    have hh : y < φ := by
      by_contra! hn
      have h := logb_le_logb_of_le one_lt_goldenRatio goldenRatio_pos hn
      rw [logb_self_eq_one one_lt_goldenRatio,he] at h
      have hj : logb φ x < (j:ℝ) + 1 := Int.lt_floor_add_one _
      linarith
    rw [norm_interval hy hl hh,logb_one] at he
    exact ⟨j,sub_eq_zero.mp he.symm⟩

theorem cancellation {u : ℕ → ℝ} {a x : ℝ} (hx : 0 < x) (h : Approx u a (logb φ x)) :
    (∃ z, Tendsto u atTop (𝓝 z)) ↔ NormOne x := by
  rw [← integer_log_iff hx]
  exact ⟨fun ⟨z,hz⟩ => ((converges_iff h z).mp hz).2,
    fun hj => ⟨_,(converges_iff h _).mpr ⟨rfl,hj⟩⟩⟩

end EdgeLoss.Profile
