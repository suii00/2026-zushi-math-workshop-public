module

public import EdgeLoss.Main
public import EdgeLoss.ShapeDepth
public import EdgeLoss.ShapePath

@[expose] public section

/-!
# Theorem 2. Almost every exceptional class has a long thin path

The edge need not be the one witnessing loss at least k. The exponential
rate can be chosen in advance if the allowed path error depends on it.
-/

noncomputable section
namespace EdgeLoss
open SimpleGraph Counting Filter Real
open scoped goldenRatio Classical

/-- Quantify over every representative so that the property of a
class does not rely on the choice of a labelled representative. -/
def Typical {n : ℕ} (B : ℝ) (c : Class n) : Prop :=
  ∀ G, toClass G = c → ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).Connected →
    F (G.deleteEdges {e}) < F G → PathShape G e B

def atypical (k n : ℕ) (B : ℝ) : Set (Class n) :=
  {c ∈ exceptions k n | ¬ Typical B c}

theorem shape_cover (k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ c ∈ atypical k n (Cost.shape_error A),
      ∃ G, toClass G = c ∧ (EmptyCut G ∨ Thin (-A) G) := by
  filter_upwards [shape_depth A hA, defect_cost] with n hd hc
  rintro c ⟨_,hbad⟩
  unfold Typical at hbad
  push Not at hbad
  obtain ⟨G,hG,e,he,hcon,hl,hnot⟩ := hbad
  refine ⟨G,hG,?_⟩
  by_contra! h
  have hg : G.Connected := hcon.mono (deleteEdges_le _)
  have defect := hl.trans_le (F_le_subgraph_indepNum hg (deleteEdges_le {e}))
  obtain ⟨ht,x,hx,hmax,hL,hT⟩ := hd G e hcon (hc G e h.1 hcon defect) h.2
  exact hnot (path_shape ht hcon hx hmax hL hT)

/-- Theorem 2 with a prescribed decay rate. In particular c = 1 gives
a constant depending only on k and an exceptional fraction ≤ 2^(-n). -/
theorem shape_rate (k : ℕ) (hk : 0 < k) (c : ℝ) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, 0 < ED k n ∧
      (Nat.card (atypical k n B) : ℝ) / ED k n ≤ (2 : ℝ) ^ (-c * n) := by
  let A : ℝ := 18*k + 78 + c
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨Cost.shape_error A, ?_, ?_⟩
  · have h₁ := logb_nonneg one_lt_goldenRatio (show (1 : ℝ) ≤ 100000 by norm_num)
    have h₂ := logb_nonneg one_lt_goldenRatio (show (1 : ℝ) ≤ 6 by norm_num)
    unfold Cost.shape_error
    linarith
  filter_upwards [ed_bits k hk, thin_upper (-A), shape_cover k A hA] with n hb hu hs
  have hp : (0 : ℝ) < ED k n := by exact_mod_cast hb.1
  refine ⟨hb.1,(div_le_iff₀ hp).mpr ((hu _ hs).trans ?_)⟩
  have hl := (le_logb_iff_rpow_le (by norm_num) hp).mp hb.2.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (2:ℝ)^(-c * n)))
  rw [← rpow_add (by norm_num : (0:ℝ) < 2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  unfold A
  exact le_of_eq (by ring)

theorem shape (k : ℕ) (hk : 0 < k) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, 0 < ED k n ∧
      (Nat.card (atypical k n B) : ℝ) / ED k n ≤ (2 : ℝ) ^ (-(n : ℝ)) := by
  simpa using shape_rate k hk 1 one_pos

#print axioms shape_rate
#print axioms shape
end EdgeLoss
