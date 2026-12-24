module

public import EdgeLoss.Entropy
public import EdgeLoss.Exceptional
public import EdgeLoss.Exterior

@[expose] public section

/-! An upper bound for any collection of classes covered by the two
    finite descriptions from §3. Existence of a short description for
    a losing board is a separate, game-theoretic statement. -/

noncomputable section
namespace EdgeLoss
open Counting Filter Real Finset
open scoped Classical goldenRatio

def offset : ℝ := logb φ 100000 + 3

lemma offset_pos : 0 < offset :=
  add_pos (logb_pos one_lt_goldenRatio (by norm_num)) (by norm_num)

/-- The empty-cut code is exponentially smaller than we need. -/
lemma empty_bits : ∀ᶠ n : ℕ in atTop,
    ((2*n + n.choose 2 - (n/50000)^2 : ℕ):ℝ) ≤ bits n - n * L n - n * L n := by
  filter_upwards [scales, eventually_ge_atTop 10000000000000000000000] with n h hn
  obtain ⟨_,_,_,hL,hD,_⟩ := h
  have hbig : (10000000000000000000000:ℝ) ≤ n := by exact_mod_cast hn
  have small (x : ℝ) (hx : x^2 ≤ n) : x ≤ (n:ℝ)/40000000000 := by
    nlinarith only [hx, sq_nonneg (x-40000000000), hbig]
  have hcut : (n:ℝ) ≤ 100000*((n/50000:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 100000*(n/50000) by omega)
  have h2 := pow_le_pow_left₀ (by positivity) hcut 2
  have hn' : 2 * (n/50000) ≤ n := by omega
  have hm : (n/50000)^2 ≤ 2*n + n.choose 2 := by
    rw [Nat.choose_two_right, sq]
    have h' := Nat.mul_le_mul hn' (show n/50000 ≤ n-1 by omega)
    rw [mul_assoc] at h'
    omega
  rw [Nat.cast_sub hm, Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  unfold bits
  nlinarith only [mul_le_mul_of_nonneg_left (show D n + 2*L n + 2 ≤ (n:ℝ)/10000000000 by
    linarith only [small _ hL, small _ hD,hbig]) (Nat.cast_nonneg (α:=ℝ) n), h2]

/-- Exterior sizes are small; their weighted cost is at least L−A. -/
def Thin {n : ℕ} (A : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ s u : ℕ, (s:ℝ)+u ≤ 2*L n ∧ L n - A ≤ (s:ℝ)+3/4*u ∧ Exterior s u G

private lemma count_real {α β : Type} [Finite α] [Fintype β]
    (P : Set α) (Q : β → Set α) (B : ℝ)
    (cover : ∀ a ∈ P, ∃ b, a ∈ Q b)
    (size : ∀ b, (Nat.card (Q b) : ℝ) ≤ B) :
    (Nat.card P : ℝ) ≤ Fintype.card β * B := by
  let := Fintype.ofFinite α
  let F (b : β) := (Q b).toFinset
  have h : P.toFinset ⊆ univ.biUnion F := by
    intro a ha
    obtain ⟨b,hb⟩ := cover a (Set.mem_toFinset.mp ha)
    exact mem_biUnion.mpr ⟨b,mem_univ _,Set.mem_toFinset.mpr hb⟩
  have h' := (card_le_card h).trans card_biUnion_le
  rw [Set.toFinset_card, ← Nat.card_eq_fintype_card] at h'
  calc
    _ ≤ ((∑ b, (F b).card : ℕ) : ℝ) := by exact_mod_cast h'
    _ ≤ ∑ _b : β, B := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun b _ => by
        simpa only [F,Set.toFinset_card,← Nat.card_eq_fintype_card] using size b
    _ = _ := by simp

private lemma empty_classes (n : ℕ) :
    Nat.card {c : Class n // ∃ G, toClass G = c ∧ EmptyCut G} ≤
      2 ^ (2*n+n.choose 2-(n/50000)^2) := by
  let pick (c : {c : Class n // ∃ G, toClass G = c ∧ EmptyCut G}) :
      {G : SimpleGraph (Fin n) // EmptyCut G} :=
    ⟨c.property.choose,c.property.choose_spec.2⟩
  refine le_trans (Nat.card_le_card_of_injective pick ?_) (bad_bound n)
  intro x y h
  exact Subtype.ext (x.property.choose_spec.1.symm.trans
    ((congrArg (toClass ∘ Subtype.val) h).trans y.property.choose_spec.1))

theorem thin_upper (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (Class n),
    (∀ c ∈ S, ∃ G, toClass G = c ∧ (EmptyCut G ∨ Thin A G)) →
    (Nat.card S : ℝ) ≤ (2:ℝ)^(bits n - n * L n + (A+17)*n) := by
  have ha := ((tendsto_logb_atTop one_lt_goldenRatio).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (-A))
  filter_upwards [scales,cover_log,empty_bits,Sparse.bound,ha] with n h hc he hs hA
  obtain ⟨hn,_,hD,_,_,hsum⟩ := h
  intro S cov
  let X := bits n - n * L n + (A+14)*n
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
      change -A ≤ L n at hA
      nlinarith only [he,mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α:=ℝ) n),Nat.cast_nonneg (α:=ℝ) n]
    | some (s,u) =>
      by_cases hp : (pieces (some (s,u))).Nonempty
      · obtain ⟨c,⟨ht,hq⟩,_⟩ := hp
        have ht' : s.val + u.val ≤ n := by
          exact_mod_cast (show (s.val:ℝ)+u.val ≤ n by linarith)
        have hb : Nat.card (pieces (some (s,u))) ≤ coverSize n s u := by
          refine le_trans ?_ (exterior_bound ht' hs)
          exact Nat.card_le_card_of_injective (fun x => ⟨x.val,x.property.2⟩)
            (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
        obtain ⟨hpos,hu⟩ := hc s u ht
        apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr hb)
        apply (logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (Nat.cast_pos.mpr hpos)).mp
        unfold X
        linarith only [hu, mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) n)]
      · rw [Set.not_nonempty_iff_eq_empty.mp hp]
        simp [Nat.card_eq_fintype_card, Real.rpow_nonneg]
  have aux : Fintype.card (Option (Fin (n+1) × Fin (n+1))) ≤ 2^(3*n) := by
    simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
    rw [show 3*n = n+n+n by omega,pow_add,pow_add]
    have k : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have j : (n+1)*(n+1) < 2^n * 2^n * 2^n :=
      lt_of_le_of_lt (Nat.mul_le_mul k k) (lt_mul_of_one_lt_right (by positivity) (by omega))
    omega
  refine (count_real S pieces _ cv sz).trans ?_
  rw [show bits n - n * L n + (A+17)*n = ((3*n:ℕ):ℝ) + X by
        unfold X; push_cast; ring, rpow_add (by norm_num : (0:ℝ)<2) ((3*n:ℕ):ℝ) X, rpow_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast aux) (by positivity)

end EdgeLoss
