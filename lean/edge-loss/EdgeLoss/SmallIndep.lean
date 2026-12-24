module

public import EdgeLoss.Exceptional
public import EdgeLoss.Scale

@[expose] public section

/-!
# Keeping the independence number small in the core count

Split a large independent set into two disjoint blocks. Specifying
them costs at most 2b times the binary logarithm of the order,
whereas the missing edges save b² bits.
-/
namespace EdgeLoss
open Real SimpleGraph Finset Filter
open scoped Classical

/-- A core in which any independent set has at most 5 log₂ n vertices. -/
abbrev Good (n : ℕ) := {q : Core n // (q.val.indepNum : ℝ) ≤ 5 * D n}

private theorem large_independent_bound (n b : ℕ) (hb : (2 : ℝ)*b ≤ 5 * D n) :
    Nat.card {q : Core n // ¬(q.val.indepNum : ℝ) ≤ 5 * D n} ≤
      n^b * n^b * 2^(n.choose 2 - b*b) := by
  let B := {s : Finset (Fin n) // s.card = b}
  let P (p : B × B) (G : SimpleGraph (Fin n)) :=
    Disjoint p.1.val p.2.val ∧ ∀ x ∈ p.1.val, ∀ y ∈ p.2.val, ¬ G.Adj x y
  let fiber (p : B × B) := univ.filter (P p)
  have hsize (p : B × B) : (fiber p).card ≤ 2^(n.choose 2 - b*b) := by
    by_cases h : Disjoint p.1.val p.2.val
    · have hfix := fixed_cross_bound _ _ h (P p) (by
        intro G H hG hH x hx y hy
        simp only [hG.2 x hx y hy, hH.2 x hx y hy])
      rwa [p.1.property, p.2.property, Nat.card_eq_fintype_card, Fintype.card_subtype] at hfix
    · have hem : fiber p = ∅ := by ext G; simp [fiber, P, h]
      simp [hem]
  let all := univ.biUnion fiber
  have hmem (q : Core n) (hq : ¬(q.val.indepNum : ℝ) ≤ 5 * D n) : q.val ∈ all := by
    obtain ⟨I,hi,hI⟩ := exists_isNIndepSet_indepNum (G := q.val)
    have hbig : 2*b ≤ I.card := by
      rw [hI]
      exact_mod_cast hb.trans (not_le.mp hq).le
    obtain ⟨A,hA,hA'⟩ := exists_subset_card_eq (by omega : b ≤ I.card)
    obtain ⟨C,hC,hC'⟩ := exists_subset_card_eq
      (show b ≤ (I \ A).card by rw [card_sdiff_of_subset hA]; omega)
    have hd : Disjoint A C := disjoint_left.mpr fun y hy hy' => (mem_sdiff.mp (hC hy')).2 hy
    let p : B × B := (⟨A,hA'⟩,⟨C,hC'⟩)
    refine mem_biUnion.mpr ⟨p, mem_univ _, mem_filter.mpr ⟨mem_univ _,hd,?_⟩⟩
    intro x hx y hy
    exact hi (hA hx) (mem_sdiff.mp (hC hy)).1 (fun e => disjoint_left.mp hd hx (e.symm ▸ hy))
  let put : {q : Core n // ¬(q.val.indepNum : ℝ) ≤ 5 * D n} → ↥all :=
    fun q => ⟨q.val.val, hmem _ q.property⟩
  have inj : Function.Injective put := by
    intro q r h
    exact Subtype.ext (Subtype.ext (congrArg (fun x : ↥all => x.val) h))
  have hh := Nat.card_le_card_of_injective put inj
  rw [Nat.card_eq_fintype_card (α := ↥all), Fintype.card_coe] at hh
  apply (hh.trans card_biUnion_le).trans
  apply (sum_le_sum (fun p _ => hsize p)).trans
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_prod]
  unfold B
  rw [Fintype.card_finset_len, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.choose_le_pow n b) (Nat.choose_le_pow n b))

/-- At least one quarter of all labelled graphs remain available. -/
theorem many_good : ∀ᶠ n : ℕ in atTop, 2^n.choose 2 ≤ 4 * Nat.card (Good n) := by
  have hlog : Tendsto D atTop atTop :=
    (tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [many_cores, scales, hlog.eventually (eventually_ge_atTop 6)] with n hc hs hd
  obtain ⟨hn,_,_,_,hsq,_⟩ := hs
  let d := Nat.log 2 n + 1
  let b := 2*d+1
  have hb : (2:ℝ)*b ≤ 5*D n := by
    unfold b d
    push_cast
    linarith [(digit_bounds n (by omega)).1]
  have hbn : 2*b ≤ n := by
    exact_mod_cast (show (2:ℝ)*b ≤ n by nlinarith)
  have hchoose : b*b ≤ n.choose 2 := by
    rw [Nat.choose_two_right]
    have h := Nat.mul_le_mul hbn (show b ≤ n-1 by unfold b at *; omega)
    rw [mul_assoc] at h
    omega
  have hbad : 4 * Nat.card {q : Core n // ¬(q.val.indepNum : ℝ) ≤ 5 * D n} ≤ 2^n.choose 2 := by
    have hn' : n^b ≤ 2^(d*b) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le b
    apply (Nat.mul_le_mul_left 4 (large_independent_bound n b hb)).trans
    apply (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.mul_le_mul hn' hn'))).trans
    rw [show 4 = (2 : ℕ)^2 by decide, ← pow_add, ← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have he : b*b = 2*(d*b)+b := by unfold b; ring
    have h2 : 2 ≤ b := by unfold b d; omega
    omega
  have hh := Fintype.card_subtype_compl (fun q : Core n => (q.val.indepNum : ℝ) ≤ 5 * D n)
  unfold Good
  simp only [Nat.card_eq_fintype_card] at hc hbad ⊢
  omega

#print axioms many_good
end EdgeLoss
