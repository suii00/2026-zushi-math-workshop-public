module

public import EdgeLoss.Dense
public import EdgeLoss.Window
public import EdgeLoss.Paired

@[expose] public section

/-!
# A geometric upper bound sensitive to the size of the loss

The comparison index k determines the window. The actual loss j may
be smaller than k because we now make two plays on the same board.
-/

namespace EdgeLoss
open SimpleGraph Finset Real Filter
open scoped Classical goldenRatio
noncomputable section

/-- Width of the empty buffer, measured in distance layers. -/
def buffer (k : ℕ) := ⌈L k⌉₊

def depthOffset (k : ℕ) : ℝ :=
  logb φ 51000 + logb φ (((k-1-buffer k:ℕ):ℝ) + φ^2) + 2 + buffer k - k

/-- The shallow part contains at least one vertex, costing another
3/4 bit per core vertex in the exterior code. -/
def ceilingOffset (k n : ℕ) : ℝ :=
  L n - ⌈L n - depthOffset k⌉₊ - 3/4

theorem buffer_bound {k : ℕ} (hk : 0 < k) :
    ((k-1:ℕ):ℝ) < φ ^ buffer k ∧ (buffer k:ℝ) < L k + 1 := by
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 ≤ L k := logb_nonneg one_lt_goldenRatio hp
  refine ⟨?_,Nat.ceil_lt_add_one hl⟩
  have h : (k:ℝ) ≤ φ ^ buffer k := by
    rw [← rpow_natCast]
    exact (logb_le_iff_le_rpow one_lt_goldenRatio (by positivity)).mp (Nat.le_ceil _)
  exact lt_of_lt_of_le (by exact_mod_cast (by omega : k-1 < k)) h

theorem ceiling_bounds {k n : ℕ} (hk : 0 < k) (hl : (k:ℝ) ≤ L n / 2) :
    -L n / 2 ≤ ceilingOffset k n ∧ ceilingOffset k n ≤ depthOffset k - 3/4 := by
  have ha : 0 ≤ logb φ (((k-1-buffer k:ℕ):ℝ) + φ^2) :=
    logb_nonneg one_lt_goldenRatio (by rw [goldenRatio_sq]; linarith [goldenRatio_pos,Nat.cast_nonneg (α := ℝ) (k-1-buffer k)])
  have hb : 0 ≤ logb φ 51000 := logb_nonneg one_lt_goldenRatio (by norm_num)
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold ceilingOffset
  refine ⟨?_,by linarith [Nat.le_ceil (L n - depthOffset k)]⟩
  by_cases h : 0 ≤ L n - depthOffset k
  · have h' := Nat.ceil_lt_add_one h
    unfold depthOffset at *
    linarith [Nat.cast_nonneg (α := ℝ) (buffer k)]
  rw [Nat.ceil_eq_zero.mpr (by linarith : L n - depthOffset k ≤ 0)]
  push_cast
  linarith

/-- The exponential price of setting the protected part forces extra
depth when k is large. -/
private lemma offset_le {k s n : ℕ} (hn : 0 < n) (hs : k ≤ s+1)
    (hc : (n:ℝ) ≤ 51000 * ((((k-1-buffer k:ℕ):ℝ)+φ^2)*φ^((s+2-k)+buffer k))) :
    L n - depthOffset k ≤ s := by
  have hp := goldenRatio_pos
  have hh := logb_le_logb_of_le one_lt_goldenRatio (Nat.cast_pos.mpr hn) hc
  rw [logb_mul (by norm_num) (by positivity),logb_mul (by positivity) (by positivity),
      logb_pow,logb_self_eq_one one_lt_goldenRatio,Nat.cast_add,Nat.cast_sub (show k ≤ s + 2 by omega)] at hh
  unfold L depthOffset
  push_cast at hh
  linarith

private theorem one_shallow {n s u : ℕ} {T : Finset (Fin n)} {H : SimpleGraph (Fin n)}
    (ht : T.card < n) (hc : H.Connected) (hs : 0 < s)
    (hs' : (T.filter (fun x => 2 ≤ depth H T x)).card = s)
    (hu : s+u = T.card) : 1 ≤ u := by
  obtain ⟨x,hx,hmin⟩ := T.exists_min_image (depth H T) (card_pos.mp (by omega))
  obtain ⟨y,_,hy⟩ := depth_step hc ht hx
  have hn : y ∉ T := fun h => by have := hmin y h; omega
  have he : ¬ 2 ≤ depth H T x := by
    have := mt (depth_pos_iff (x := y) hc ht).mp hn
    omega
  have hp := card_pos.mpr (show (T.filter (fun x => ¬ 2 ≤ depth H T x)).Nonempty from
    ⟨x,mem_filter.mpr ⟨hx,he⟩⟩)
  have := card_filter_add_card_filter_not (s := T) (fun x => 2 ≤ depth H T x)
  omega

theorem loss_window_at :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ) ≤ L n / 2 →
      ∀ j : ℕ, 0 < j → (2*(k-1) < 3*j + 2*(buffer k/2) ∨ 3*(k-1) < 5*j + 3*((buffer k-1)/2)) →
      ∀ G : SimpleGraph (Fin n), Loss j G → EmptyCut G ∨ Thin (ceilingOffset k n) G := by
  have hl : Tendsto L atTop atTop :=
    (tendsto_logb_atTop one_lt_goldenRatio).comp tendsto_natCast_atTop_atTop
  filter_upwards [Cost.deep_bound, Cost.deep_weight_tight, exterior_small, defect_cost,
    eventually_ge_atTop 60000, hl.eventually (eventually_ge_atTop (2 * offset))]
    with n hdeep hw hs hcost hn hL
  intro k hk hkl j hj hscale G h
  by_cases hbad : EmptyCut G
  · exact Or.inl hbad
  right
  by_cases hlow : ((low G).card : ℝ) ≤ 2 * L n
  case neg =>
    let u := ⌊2 * L n⌋₊
    have hu : u ≤ (low G).card := Nat.floor_le_of_le (not_le.mp hlow).le
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    refine ⟨0,u,by simpa using Nat.floor_le (show 0 ≤ 2 * L n by linarith),?_,exterior_of_low hu⟩
    have hu' : 2 * L n < (u : ℝ) + 1 := Nat.lt_floor_add_one _
    by_cases hc : 0 ≤ L n - depthOffset k
    · have ha := Nat.ceil_lt_add_one hc
      have hb := logb_nonneg one_lt_goldenRatio (show (1:ℝ) ≤ 51000 by norm_num)
      have hd : 0 ≤ logb φ (((k-1-buffer k:ℕ):ℝ) + φ^2) :=
        logb_nonneg one_lt_goldenRatio (by rw [goldenRatio_sq]; linarith [goldenRatio_pos,Nat.cast_nonneg (α := ℝ) (k-1-buffer k)])
      unfold ceilingOffset
      unfold depthOffset at ha ⊢
      have hb1 : 1 ≤ logb φ 51000 := by
        rw [← logb_self_eq_one one_lt_goldenRatio]
        exact logb_le_logb_of_le one_lt_goldenRatio goldenRatio_pos (by linarith [goldenRatio_lt_two])
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (buffer k)]
    unfold ceilingOffset
    rw [Nat.ceil_eq_zero.mpr (by linarith : L n - depthOffset k ≤ 0)]
    push_cast
    linarith
  obtain ⟨hg,e,_,hc,hd⟩ := h
  have hb : (low G).card ≤ n / 100 / 100 := by exact_mod_cast hlow.trans hs
  have ht : (low G).card < n := by omega
  obtain ⟨s,u,f,hsize,hu,hex,hf,_,_,hsum⟩ := depth_partition_size G e hc ht
  have hsu : (s:ℝ) + u ≤ 2 * L n := by rwa [← Nat.cast_add,hu]
  have hi := hd.trans (F_le_subgraph_indepNum hg (deleteEdges_le {e}))
  have hfail := hcost G e hbad hc (by omega) hlow
  rw [hsum] at hfail
  have h₁ : L n - offset ≤ s := hdeep _ _ _ hf hsu hfail
  have hsk : k ≤ s := by exact_mod_cast (show (k:ℝ) ≤ s by linarith)
  have hup : 1 ≤ u := one_shallow ht hc (by omega) hsize.symm hu
  have hkb : k-1 ≤ n / 100 / 100 := by omega
  let d := s+2-k
  obtain ⟨hh,hpay⟩ := window (k := k-1) (d := d) (g := buffer k) hc ht
    (by unfold d; omega) hsize.symm hu (by unfold d; omega)
  have hn' : (n:ℝ) ≤ 51000 * ((((k-1-buffer k:ℕ):ℝ)+φ^2)*φ^(d+buffer k)) := by
    apply hw s u _ hsu
    by_contra! hsmall
    have := paired_freeze (by omega) ht hc (dense_degree hn e hb) (dense_cut hn hbad e)
      (by unfold d; omega) hkb hh (buffer_bound hk).1 (by linarith) hj hi
    omega
  have ht' := Nat.ceil_le.mpr (offset_le (by omega) (by omega) hn')
  exact ⟨s,u,hsu,by unfold ceilingOffset; linarith [Nat.cast_le (α := ℝ) |>.mpr ht',(show (1:ℝ) ≤ u by exact_mod_cast hup)],hex⟩

theorem loss_window :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ) ≤ L n / 2 →
      ∀ G : SimpleGraph (Fin n), Loss k G → EmptyCut G ∨ Thin (ceilingOffset k n) G := by
  filter_upwards [loss_window_at] with n h
  intro k hk hl
  exact h k hk hl k hk (by omega)

#print axioms loss_window_at
#print axioms loss_window
end
end EdgeLoss
