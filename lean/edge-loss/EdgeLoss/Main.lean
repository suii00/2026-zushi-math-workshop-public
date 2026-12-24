module

public import EdgeLoss.Maximum

@[expose] public section

/-!
# When one edge matters in fool's solitaire, Theorem 1

The count is by isomorphism class. Bounds on the binary logarithms
give eventual positivity separately, since in Lean log 0 = 0.
-/

noncomputable section
namespace EdgeLoss
open Real Filter Asymptotics Counting
open scoped goldenRatio Classical

def connectedClasses (n : ℕ) : Set (Class n) :=
  {c | ∃ G, toClass G = c ∧ G.Connected}

def connectedCount (n : ℕ) := Nat.card (connectedClasses n)

theorem connected_bits : ∀ᶠ n : ℕ in atTop, 0 < connectedCount n ∧
    bits n - 1 ≤ logb 2 (connectedCount n) ∧ logb 2 (connectedCount n) ≤ bits n + 10*n := by
  filter_upwards [typical_core, many_cores, class_bits, eventually_gt_atTop 0] with n hc hm hi hn
  have h : Nat.card (Core n) ≤ connectedCount n * n.factorial :=
    classes_lower (S := connectedClasses n) Subtype.val Subtype.val_injective
      (fun G => ⟨G.val, rfl, (hc G).1⟩)
  obtain ⟨hp,hb⟩ := log_lower 1 (connectedCount n) n n hn
    (by rw [pow_one,mul_assoc]; exact hm.trans (Nat.mul_le_mul_left _ h))
  have hle : connectedCount n ≤ i n :=
    Nat.card_le_card_of_injective (Subtype.val : connectedClasses n → Class n) Subtype.val_injective
  refine ⟨hp,?_,(logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hp)
    (Nat.cast_le.mpr hle)).trans hi.2.2⟩
  unfold bits
  push_cast at hb
  linarith

/-- The lower bound counts the full family of constructions, without
assuming they are pairwise nonisomorphic. -/
theorem ed_lower (k : ℕ) : ∀ᶠ n : ℕ in atTop, 0 < ED k n ∧
    bits n - n * L n - (18*k+61)*n ≤ logb 2 (ED k n) := by
  obtain ⟨N₀,hN⟩ := eventually_atTop.mp (many_cores.and typical_core)
  filter_upwards [construction_parameters N₀, eventually_ge_atTop (100*k+1)] with n hp hn
  obtain ⟨m,l,N,hm,hl,hln,he,h₂,h₀,hd⟩ := hp k (by omega)
  obtain ⟨hcount,hcore⟩ := hN N h₀
  have hj := lower_construct k n m l N hm hl hln he h₂ hcore
  have h : 2 ^ N.choose 2 ≤ 2 * ED k n * n.factorial := by
    rw [mul_assoc]
    exact hcount.trans (Nat.mul_le_mul_left _ hj)
  obtain ⟨hpos,lb⟩ := loss_lower _ (by omega) (by omega) hd h
  exact ⟨hpos, by linarith⟩

theorem ed_bits (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, 0 < ED k n ∧
      bits n - n * L n - (18*k+61)*n ≤ logb 2 (ED k n) ∧
      logb 2 (ED k n) ≤ bits n - n * L n + (offset+17)*n := by
  filter_upwards [ed_lower k, thin_upper offset, loss_thin hk] with n hl hu hgeom
  refine ⟨hl.1,hl.2,(logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr hl.1)).mpr
    (hu (exceptions k n) ?_)⟩
  rintro c ⟨G,he,hG⟩
  exact ⟨G,he,hgeom G hG⟩

private theorem estimate (k : ℕ) (hk : 0 < k) (den : ℕ → ℕ)
    (hden : ∀ᶠ n : ℕ in atTop, 0 < den n ∧
      bits n - 1 ≤ logb 2 (den n) ∧ logb 2 (den n) ≤ bits n + 10*n) :
    (fun n : ℕ => logb 2 ((ED k n : ℝ) / den n) + n * logb φ n)
      =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  apply IsBigO.of_bound (18*(k:ℝ)+71+offset)
  filter_upwards [ed_bits k hk, hden, eventually_ge_atTop 1] with n he hd hn
  obtain ⟨hp,hl,hu⟩ := he
  obtain ⟨hdp,hdl,hdu⟩ := hd
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  rw [logb_div (by positivity) (by positivity),abs_le]
  change _ ≤ _ + (n:ℝ)*L n ∧ _ + (n:ℝ)*L n ≤ _
  have ho := mul_nonneg offset_pos.le (Nat.cast_nonneg (α := ℝ) n)
  have hk' := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) n)
  constructor <;> linarith

/-- Theorem 1, denominator all unlabelled graphs. -/
theorem main (k : ℕ) (hk : 0 < k) :
    (fun n : ℕ => logb 2 ((ED k n : ℝ) / i n) + n * logb φ n)
      =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  apply estimate k hk
  filter_upwards [class_bits] with n h
  exact ⟨h.1, (sub_le_self _ (by norm_num)).trans h.2.1, h.2.2⟩

/-- Theorem 1, denominator connected unlabelled graphs. -/
theorem connected_main (k : ℕ) (hk : 0 < k) :
    (fun n : ℕ => logb 2 ((ED k n : ℝ) / connectedCount n) + n * logb φ n)
      =O[atTop] (fun n : ℕ => (n : ℝ)) :=
  estimate k hk _ connected_bits

#print axioms ed_bits
#print axioms main
#print axioms connected_main
end EdgeLoss
