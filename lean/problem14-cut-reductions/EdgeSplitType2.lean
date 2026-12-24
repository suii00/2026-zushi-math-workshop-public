/-
  EdgeSplitType2.lean — Formalization of Candidate A:
  5-Band Edge-Split Type-2 Absorption (`F₁⁻ < H⁻ < E(G₁) < H⁺ < F₁⁺`),
  unifying Type-2 Absorption (`Type2Absorption.lean`) and Edge-Split Lemma 3B (`Lemma3BC.lean`),
  in Lean 4.36.0 (no Mathlib, standard axioms only).
-/

import GoodLabeling
import Type2Absorption

namespace Problem14

/-! ## Candidate A Definitions: Padded Local Minima, Decent Split, Block Conditions -/

/-- A simple path `s` has at least two local minima when padded by `+∞` at both ends. -/
def HasTwoPaddedLocalMin {n : Nat} {G : SimpleGraph n} (φ : EdgeLabeling G)
    (s : List (Fin n)) : Prop :=
  ∃ i₁, ∃ i₂, ∃ hi₁ : i₁ + 1 < s.length, ∃ hi₂ : i₂ + 1 < s.length,
    i₁ ≠ i₂ ∧ PathIsLocalMin φ s i₁ hi₁ ∧ PathIsLocalMin φ s i₂ hi₂

/-- **Candidate A Decent Edge-Labeling** of `(H, inH, vtype)` with boundary split
    `W = W⁻ ⊔ W⁺` (`inWPlus`) and cutoff `k` (`H⁻ = {e | φH e < k}`, `H⁺ = {e | k ≤ φH e}`). -/
structure IsEdgeSplitDecent {n : Nat} (H : SimpleGraph n) (inH inWPlus : Fin n → Bool)
    (vtype : Fin n → Fin 3) (φH : EdgeLabeling H) (k : Int) : Prop where
  no_t2_t2 : ∀ u v, inH u = true → inH v = true → vtype u = 2 → vtype v = 2 → ¬ H.adj u v
  no_t2_t2_dist2 : ∀ u x v, inH u = true → inH x = true → inH v = true →
    vtype u = 2 → vtype v = 2 → H.adj u x → H.adj x v → u = v
  no_t1_t2 : ∀ u v, inH u = true → inH v = true → vtype u = 1 → vtype v = 2 → ¬ H.adj u v
  decent_22 : ∀ s (_hs : IsSimpleVPath H s) (hne : s ≠ []),
    4 ≤ s.length →
    inH (s.head hne) = true → inH (s.getLast hne) = true →
    vtype (s.head hne) = 2 → vtype (s.getLast hne) = 2 →
    (∀ i (hi : 0 < i ∧ i + 1 < s.length), inH (s[i]'(by omega)) = true ∧ vtype (s[i]'(by omega)) ≠ 2) →
    (∃ i, ∃ j, ∃ hi : i + 1 < s.length, ∃ hj : j + 1 < s.length,
      i ≠ j ∧ PathIsImin φH k s i hi ∧ PathIsImin φH k s j hj) ∨
    (∃ j₁, ∃ i, ∃ j₂, ∃ hj₁ : j₁ + 1 < s.length, ∃ hi : i + 1 < s.length, ∃ hj₂ : j₂ + 1 < s.length,
      j₁ < i ∧ i < j₂ ∧ k ≤ pathEdgeLabel φH s j₁ hj₁ ∧ k ≤ pathEdgeLabel φH s j₂ hj₂ ∧
      PathIsImin φH k s i hi)
  decent_12_minus : ∀ s (_hs : IsSimpleVPath H s) (hne : s ≠ []),
    3 ≤ s.length →
    inH (s.head hne) = true → inH (s.getLast hne) = true →
    vtype (s.head hne) = 1 → inWPlus (s.head hne) = false → vtype (s.getLast hne) = 2 →
    (∀ i (hi : 0 < i ∧ i + 1 < s.length), inH (s[i]'(by omega)) = true ∧ vtype (s[i]'(by omega)) = 0) →
    ∃ i, ∃ hi : i + 1 < s.length, 0 < i ∧ PathIsImin φH k s i hi
  decent_12_plus : ∀ s (_hs : IsSimpleVPath H s) (hne : s ≠ []) (hlen : 3 ≤ s.length),
    inH (s.head hne) = true → inH (s.getLast hne) = true →
    vtype (s.head hne) = 1 → inWPlus (s.head hne) = true → vtype (s.getLast hne) = 2 →
    (∀ i (hi : 0 < i ∧ i + 1 < s.length), inH (s[i]'(by omega)) = true ∧ vtype (s[i]'(by omega)) = 0) →
    (k ≤ pathEdgeLabel φH s (s.length - 2) (by omega) →
      ∃ i, ∃ hi : i + 1 < s.length, i + 2 < s.length ∧ PathIsLocalMin φH s i hi) ∧
    (pathEdgeLabel φH s (s.length - 2) (by omega) < k →
      HasTwoPaddedLocalMin φH s)
  split_no_inc : ∀ w₁ w₂ : Fin n,
    inH w₁ = true → vtype w₁ = 1 → inWPlus w₁ = false →
    inH w₂ = true → vtype w₂ = 1 → inWPlus w₂ = true →
    ¬ Reachable H φH w₁ w₂

/-- **Candidate A Block Conditions**: for every external vertex `a ∉ V(H)` and distinct
    type-1 neighbors `w₁ ≠ w₂ ∈ B_a` joined by a simple `H`-path `s`:
    - `w₁, w₂ ∈ W⁻` → `s` has a strictly interior local minimum under `φH`;
    - `w₁, w₂ ∈ W⁺` → `(+∞, s, +∞)` has at least two local minima under `φH`. -/
def HasEdgeSplitBlockCond {n : Nat} (G H : SimpleGraph n) (inH inWPlus : Fin n → Bool)
    (vtype : Fin n → Fin 3) (φH : EdgeLabeling H) : Prop :=
  ∀ a w₁ w₂ s (_hs : IsSimpleVPath H s) (hne : s ≠ []),
    inH a = false → inH w₁ = true → inH w₂ = true →
    vtype w₁ = 1 → vtype w₂ = 1 → w₁ ≠ w₂ →
    G.adj a w₁ → G.adj a w₂ →
    s.head hne = w₁ → s.getLast hne = w₂ →
    ((inWPlus w₁ = false → inWPlus w₂ = false → HasInteriorLocalMin φH s) ∧
     (inWPlus w₁ = true → inWPlus w₂ = true → HasTwoPaddedLocalMin φH s))

/-! ## The 5-Band Labeling `F₁⁻ < H⁻ < E(G₁) < H⁺ < F₁⁺` -/

/-- Whether an edge `{u, v}` belongs to `F₁⁺ = E(V \ V(H), W⁺)`. -/
def isF1PlusEdge {n : Nat} (inH inWPlus : Fin n → Bool) (vtype : Fin n → Fin 3)
    (u v : Fin n) : Bool :=
  (!inH u && inH v && decide (vtype v = 1) && inWPlus v) ||
  (!inH v && inH u && decide (vtype u = 1) && inWPlus u)

private theorem isF1PlusEdge_symm {n : Nat} (inH inWPlus : Fin n → Bool) (vtype : Fin n → Fin 3)
    (u v : Fin n) : isF1PlusEdge inH inWPlus vtype u v = isF1PlusEdge inH inWPlus vtype v u := by
  dsimp [isF1PlusEdge]; exact Bool.or_comm _ _

private theorem isF1Edge_symm' {n : Nat} (inH : Fin n → Bool) (vtype : Fin n → Fin 3)
    (u v : Fin n) : isF1Edge inH vtype u v = isF1Edge inH vtype v u := by
  dsimp [isF1Edge]; exact Bool.or_comm _ _

/-- The 5-band labeling `F₁⁻ < H⁻ < E(G₁) < H⁺ < F₁⁺` of `G`:
    - `F₁⁻ ⊂ [-(n²+1), -1]`
    - `H⁻  ⊂ [1, M_H]`
    - `E(G₁) ⊂ [M_H + 1, M_H + M₁]`
    - `H⁺  ⊂ [M_H + M₁ + 1, 2 * M_H + M₁]`
    - `F₁⁺ ⊂ [2 * M_H + M₁ + 1, 2 * M_H + M₁ + n² + 1]`. -/
def edgeSplitType2Labeling {n : Nat} (G H : SimpleGraph n) (inH inWPlus : Fin n → Bool)
    (vtype : Fin n → Fin 3)
    (hswell : IsSwellWithoutC G H inH vtype)
    (h_no_t2_t2 : ∀ u v, inH u = true → inH v = true → vtype u = 2 → vtype v = 2 → ¬ H.adj u v)
    (φ₁ : EdgeLabeling (G.induced (fun v => inG1 inH vtype v = true)))
    (φH : EdgeLabeling H) (k : Int) : EdgeLabeling G :=
  let M_H := 2 * boundAbs φH + 1
  let M₁ := 2 * boundAbs φ₁ + 1
  { val := fun u v =>
      if isF1Edge inH vtype u v = true then
        if isF1PlusEdge inH inWPlus vtype u v = true then
          2 * M_H + M₁ + 1 + edgeCode n u v
        else
          edgeCode n u v - ↑(n * n + 1)
      else if inG1 inH vtype u = true ∧ inG1 inH vtype v = true then φ₁.normalize.val u v + M_H
      else if φH.val u v < k then φH.normalize.val u v
      else φH.normalize.val u v + (M_H + M₁)
    symm := fun u v => by
      dsimp
      rw [isF1Edge_symm' inH vtype u v, isF1PlusEdge_symm inH inWPlus vtype u v]
      by_cases hf : isF1Edge inH vtype v u = true
      · simp only [hf, ↓reduceIte, edgeCode_symm]
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        by_cases hg : inG1 inH vtype u = true ∧ inG1 inH vtype v = true
        · have hg' : inG1 inH vtype v = true ∧ inG1 inH vtype u = true := ⟨hg.2, hg.1⟩
          simp only [hg.1, hg.2, and_self, ↓reduceIte, φ₁.normalize.symm]
        · have hg' : ¬ (inG1 inH vtype v = true ∧ inG1 inH vtype u = true) := fun h => hg ⟨h.2, h.1⟩
          simp only [hg, hg', ↓reduceIte, φH.symm, φH.normalize.symm]
    adj_inj := fun {u v x y} huv hxy heq => by
      have hM_H : 0 ≤ boundAbs φH := boundAbs_nonneg φH
      have hM₁ : 0 ≤ boundAbs φ₁ := boundAbs_nonneg φ₁
      have bH_uv := φH.normalize_bounds u v
      have bH_xy := φH.normalize_bounds x y
      have b1_uv := φ₁.normalize_bounds u v
      have b1_xy := φ₁.normalize_bounds x y
      have ec_uv_0 := edgeCode_nonneg n u v
      have ec_xy_0 := edgeCode_nonneg n x y
      have ec_uv_b := edgeCode_lt_bound n u v
      have ec_xy_b := edgeCode_lt_bound n x y
      have classify : ∀ {a b : Fin n}, G.adj a b →
          isF1Edge inH vtype a b = true ∨
          (inG1 inH vtype a = true ∧ inG1 inH vtype b = true) ∨
          H.adj a b := by
        intro a b hab
        cases ha : inH a <;> cases hb : inH b
        · exact Or.inr (Or.inl ⟨by simp [inG1, ha], by simp [inG1, hb]⟩)
        · have hne0 : vtype b ≠ 0 := fun h0 => hswell.t0_no_ext b a hb h0 ha hab
          have hfin : (vtype b).val < 3 := (vtype b).isLt
          by_cases h1 : vtype b = 1
          · exact Or.inl (by simp [isF1Edge, ha, hb, h1])
          · have h2 : vtype b = 2 := by
              apply Fin.ext; dsimp
              have hval0 : (vtype b).val ≠ 0 := fun h => hne0 (Fin.ext h)
              have hval1 : (vtype b).val ≠ 1 := fun h => h1 (Fin.ext h)
              omega
            exact Or.inr (Or.inl ⟨by simp [inG1, ha], by simp [inG1, hb, h2]⟩)
        · have hne0 : vtype a ≠ 0 := fun h0 => hswell.t0_no_ext a b ha h0 hb (G.symm hab)
          have hfin : (vtype a).val < 3 := (vtype a).isLt
          by_cases h1 : vtype a = 1
          · exact Or.inl (by simp [isF1Edge, ha, hb, h1])
          · have h2 : vtype a = 2 := by
              apply Fin.ext; dsimp
              have hval0 : (vtype a).val ≠ 0 := fun h => hne0 (Fin.ext h)
              have hval1 : (vtype a).val ≠ 1 := fun h => h1 (Fin.ext h)
              omega
            exact Or.inr (Or.inl ⟨by simp [inG1, ha, h2], by simp [inG1, hb]⟩)
        · by_cases h2 : vtype a = 2 ∧ vtype b = 2
          · exact Or.inr (Or.inl ⟨by simp [inG1, ha, h2.1], by simp [inG1, hb, h2.2]⟩)
          · have hne2 : vtype a ≠ 2 ∨ vtype b ≠ 2 := by
              by_cases ha2 : vtype a = 2
              · exact Or.inr (fun hb2 => h2 ⟨ha2, hb2⟩)
              · exact Or.inl ha2
            exact Or.inr (Or.inr (hswell.h_induced_V01 a b ha hb hne2 hab))
      have excl_F_G1 : ∀ {a b}, isF1Edge inH vtype a b = true →
          ¬ (inG1 inH vtype a = true ∧ inG1 inH vtype b = true) := by
        intro a b hf hg
        simp only [isF1Edge, inG1, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hf hg
        rcases hf with ⟨⟨_, hba⟩, hb1⟩ | ⟨⟨_, haa⟩, ha1⟩
        · rcases hg.2 with h1 | h2
          · rw [hba] at h1; contradiction
          · rw [hb1] at h2; revert h2; decide
        · rcases hg.1 with h1 | h2
          · rw [haa] at h1; contradiction
          · rw [ha1] at h2; revert h2; decide
      have excl_F_H : ∀ {a b}, isF1Edge inH vtype a b = true → ¬ H.adj a b := by
        intro a b hf hadj
        have ⟨ha, hb, _⟩ := hswell.h_sub a b hadj
        simp only [isF1Edge, ha, hb, Bool.not_true, Bool.false_and, Bool.or_self] at hf
        contradiction
      have excl_G1_H : ∀ {a b}, inG1 inH vtype a = true → inG1 inH vtype b = true →
          ¬ H.adj a b := by
        intro a b ha hb hadj
        have ⟨haH, hbH, _⟩ := hswell.h_sub a b hadj
        simp only [inG1, haH, hbH, Bool.not_true, Bool.false_or, decide_eq_true_eq] at ha hb
        exact h_no_t2_t2 a b haH hbH ha hb hadj
      rcases classify huv with hf_uv | ⟨hg_u, hg_v⟩ | hh_uv <;>
        rcases classify hxy with hf_xy | ⟨hg_x, hg_y⟩ | hh_xy
      · simp only [hf_uv, hf_xy, ↓reduceIte] at heq
        by_cases hp_uv : isF1PlusEdge inH inWPlus vtype u v = true <;>
          by_cases hp_xy : isF1PlusEdge inH inWPlus vtype x y = true
        · simp only [hp_uv, hp_xy, ↓reduceIte] at heq
          exact edgeCode_inj n (by omega)
        · simp only [hp_uv, hp_xy, Bool.false_eq_true, ↓reduceIte] at heq; omega
        · simp only [hp_uv, hp_xy, Bool.false_eq_true, ↓reduceIte] at heq; omega
        · simp only [hp_uv, hp_xy, Bool.false_eq_true, ↓reduceIte] at heq
          exact edgeCode_inj n (by omega)
      · have hf_xy' : ¬ (isF1Edge inH vtype x y = true) := fun h => excl_F_G1 h ⟨hg_x, hg_y⟩
        simp only [hf_uv, hf_xy', hg_x, hg_y, and_self, Bool.false_eq_true, ↓reduceIte] at heq
        by_cases hp_uv : isF1PlusEdge inH inWPlus vtype u v = true
        · simp only [hp_uv, ↓reduceIte] at heq; omega
        · simp only [hp_uv, Bool.false_eq_true, ↓reduceIte] at heq; omega
      · have hf_xy' : ¬ (isF1Edge inH vtype x y = true) := fun h => excl_F_H h hh_xy
        have hg_xy' : ¬ (inG1 inH vtype x = true ∧ inG1 inH vtype y = true) :=
          fun h => excl_G1_H h.1 h.2 hh_xy
        simp only [hf_uv, hf_xy', hg_xy', Bool.false_eq_true, ↓reduceIte] at heq
        by_cases hp_uv : isF1PlusEdge inH inWPlus vtype u v = true <;>
          by_cases hk_xy : φH.val x y < k
        · simp only [hp_uv, hk_xy, ↓reduceIte] at heq; omega
        · simp only [hp_uv, hk_xy, ↓reduceIte] at heq; omega
        · simp only [hp_uv, hk_xy, Bool.false_eq_true, ↓reduceIte] at heq; omega
        · simp only [hp_uv, hk_xy, Bool.false_eq_true, ↓reduceIte] at heq; omega
      · have hf_uv' : ¬ (isF1Edge inH vtype u v = true) := fun h => excl_F_G1 h ⟨hg_u, hg_v⟩
        simp only [hf_uv', hf_xy, hg_u, hg_v, and_self, Bool.false_eq_true, ↓reduceIte] at heq
        by_cases hp_xy : isF1PlusEdge inH inWPlus vtype x y = true
        · simp only [hp_xy, ↓reduceIte] at heq; omega
        · simp only [hp_xy, Bool.false_eq_true, ↓reduceIte] at heq; omega
      · have hf_uv' : ¬ (isF1Edge inH vtype u v = true) := fun h => excl_F_G1 h ⟨hg_u, hg_v⟩
        have hf_xy' : ¬ (isF1Edge inH vtype x y = true) := fun h => excl_F_G1 h ⟨hg_x, hg_y⟩
        simp only [hf_uv', hf_xy', hg_u, hg_v, hg_x, hg_y, and_self, Bool.false_eq_true, ↓reduceIte] at heq
        exact φ₁.normalize.adj_inj ⟨hg_u, hg_v, huv⟩ ⟨hg_x, hg_y, hxy⟩ (by omega)
      · have hf_uv' : ¬ (isF1Edge inH vtype u v = true) := fun h => excl_F_G1 h ⟨hg_u, hg_v⟩
        have hf_xy' : ¬ (isF1Edge inH vtype x y = true) := fun h => excl_F_H h hh_xy
        have hg_xy' : ¬ (inG1 inH vtype x = true ∧ inG1 inH vtype y = true) :=
          fun h => excl_G1_H h.1 h.2 hh_xy
        simp only [hf_uv', hf_xy', hg_u, hg_v, hg_xy', and_self, Bool.false_eq_true, ↓reduceIte] at heq
        split at heq <;> omega
      · have hf_uv' : ¬ (isF1Edge inH vtype u v = true) := fun h => excl_F_H h hh_uv
        have hg_uv' : ¬ (inG1 inH vtype u = true ∧ inG1 inH vtype v = true) :=
          fun h => excl_G1_H h.1 h.2 hh_uv
        simp only [hf_uv', hf_xy, hg_uv', Bool.false_eq_true, ↓reduceIte] at heq
        by_cases hp_xy : isF1PlusEdge inH inWPlus vtype x y = true <;>
          by_cases hk_uv : φH.val u v < k
        · simp only [hp_xy, hk_uv, ↓reduceIte] at heq; omega
        · simp only [hp_xy, hk_uv, ↓reduceIte] at heq; omega
        · simp only [hp_xy, hk_uv, Bool.false_eq_true, ↓reduceIte] at heq; omega
        · simp only [hp_xy, hk_uv, Bool.false_eq_true, ↓reduceIte] at heq; omega
      · have hf_uv' : ¬ (isF1Edge inH vtype u v = true) := fun h => excl_F_H h hh_uv
        have hg_uv' : ¬ (inG1 inH vtype u = true ∧ inG1 inH vtype v = true) :=
          fun h => excl_G1_H h.1 h.2 hh_uv
        have hf_xy' : ¬ (isF1Edge inH vtype x y = true) := fun h => excl_F_G1 h ⟨hg_x, hg_y⟩
        simp only [hf_uv', hf_xy', hg_uv', hg_x, hg_y, and_self, Bool.false_eq_true, ↓reduceIte] at heq
        split at heq <;> omega
      · have hf_uv' : ¬ (isF1Edge inH vtype u v = true) := fun h => excl_F_H h hh_uv
        have hg_uv' : ¬ (inG1 inH vtype u = true ∧ inG1 inH vtype v = true) :=
          fun h => excl_G1_H h.1 h.2 hh_uv
        have hf_xy' : ¬ (isF1Edge inH vtype x y = true) := fun h => excl_F_H h hh_xy
        have hg_xy' : ¬ (inG1 inH vtype x = true ∧ inG1 inH vtype y = true) :=
          fun h => excl_G1_H h.1 h.2 hh_xy
        simp only [hf_uv', hf_xy', hg_uv', hg_xy', Bool.false_eq_true, ↓reduceIte] at heq
        by_cases hk_uv : φH.val u v < k <;> by_cases hk_xy : φH.val x y < k
        · simp only [hk_uv, hk_xy, ↓reduceIte] at heq
          exact φH.normalize.adj_inj hh_uv hh_xy heq
        · simp only [hk_uv, hk_xy, ↓reduceIte] at heq; dsimp only [M_H, M₁] at heq; omega
        · simp only [hk_uv, hk_xy, ↓reduceIte] at heq; dsimp only [M_H, M₁] at heq; omega
        · simp only [hk_uv, hk_xy, ↓reduceIte] at heq
          exact φH.normalize.adj_inj hh_uv hh_xy (by omega) }

/-! ## Basic Index, Path, and Cycle Helpers -/

private theorem first_idx (p : Nat → Bool) (a b : Nat) (hab : a ≤ b) (hb : p b = true) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ p t = true ∧ ∀ j, a ≤ j → j < t → p j = false := by
  suffices h : ∀ d a b, b - a = d → a ≤ b → p b = true →
      ∃ t, a ≤ t ∧ t ≤ b ∧ p t = true ∧ ∀ j, a ≤ j → j < t → p j = false from
    h (b - a) a b rfl hab hb
  intro d
  induction d with
  | zero =>
    intro a b hdiff hab hb
    have heq : a = b := by omega
    subst heq; exact ⟨a, Nat.le_refl _, Nat.le_refl _, hb, fun j hj1 hj2 => by omega⟩
  | succ d' ih =>
    intro a b hdiff hab hb
    by_cases hpa : p a = true
    · exact ⟨a, Nat.le_refl _, hab, hpa, fun j hj1 hj2 => by omega⟩
    · have hpa_f : p a = false := Bool.eq_false_iff.mpr hpa
      obtain ⟨t, ht1, ht2, hpt, hmin⟩ := ih (a + 1) b (by omega) (by omega) hb
      refine ⟨t, by omega, ht2, hpt, fun j hj1 hj2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hj1 with rfl | hgt
      · exact hpa_f
      · exact hmin j hgt hj2

private theorem last_idx (p : Nat → Bool) (a b : Nat) (hab : a ≤ b) (ha : p a = true) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ p t = true ∧ ∀ j, t < j → j ≤ b → p j = false := by
  have ha_rev : p (b - (b - a)) = true := by
    have hsub : b - (b - a) = a := by omega
    rw [hsub]; exact ha
  have ⟨t, ht1, ht2, hpt, hmin⟩ := first_idx (fun x => p (b - x)) 0 (b - a) (by omega) ha_rev
  refine ⟨b - t, by omega, by omega, hpt, fun j hj1 hj2 => ?_⟩
  have hmin_j := hmin (b - j) (by omega) (by omega)
  have hsub_j : b - (b - j) = j := by omega
  rw [hsub_j] at hmin_j; exact hmin_j

private noncomputable def adjBool {n : Nat} (H : SimpleGraph n) (u v : Fin n) : Bool :=
  @decide (H.adj u v) (Classical.propDecidable _)

private theorem adjBool_true {n : Nat} {H : SimpleGraph n} {u v : Fin n} :
    adjBool H u v = true ↔ H.adj u v :=
  Iff.of_eq (@decide_eq_true_eq (H.adj u v) (Classical.propDecidable _))

private theorem adjBool_false {n : Nat} {H : SimpleGraph n} {u v : Fin n} :
    adjBool H u v = false ↔ ¬ H.adj u v :=
  @decide_eq_false_iff_not (H.adj u v) (Classical.propDecidable _)

private def revEdgeIdx (L i : Nat) : Nat :=
  if i + 1 < L then L - 2 - i else L - 1

private theorem revEdgeIdx_lt {L i : Nat} (hL : 3 ≤ L) (hi : i < L) :
    revEdgeIdx L i < L := by
  dsimp [revEdgeIdx]; split <;> omega

private theorem list_nodup_reverse {α : Type} {L : List α} (hn : L.Nodup) : L.reverse.Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  rw [List.length_reverse] at hi hj
  rw [List.getElem_reverse (by omega), List.getElem_reverse (by omega)] at heq
  have h_inj := nodup_getElem_inj hn (by omega : L.length - 1 - i < L.length)
    (by omega : L.length - 1 - j < L.length) heq
  omega

private theorem list_nodup_take_drop {α : Type} {L : List α} (hn : L.Nodup) (a b : Nat) :
    ((L.drop a).take b).Nodup :=
  List.Nodup.sublist (List.take_sublist _ _) (List.Nodup.sublist (List.drop_sublist _ _) hn)

private theorem list_take_drop_length {α : Type} {L : List α} {a b : Nat}
    (hab : a ≤ b) (hb : b < L.length) : ((L.drop a).take (b - a + 1)).length = b - a + 1 := by
  rw [List.length_take, List.length_drop]; omega

private theorem list_take_drop_getElem {α : Type} {L : List α} {a b j : Nat}
    (hab : a ≤ b) (hb : b < L.length) (hj : j < ((L.drop a).take (b - a + 1)).length) :
    ((L.drop a).take (b - a + 1))[j]'hj = L[a + j]'(by rw [list_take_drop_length hab hb] at hj; omega) := by
  rw [List.getElem_take, List.getElem_drop]

private theorem list_take_drop_head {α : Type} {L : List α} {a b : Nat}
    (hab : a ≤ b) (hb : b < L.length) (hne : (L.drop a).take (b - a + 1) ≠ []) :
    ((L.drop a).take (b - a + 1)).head hne = L[a]'(by omega) := by
  have h0 : 0 < ((L.drop a).take (b - a + 1)).length := by
    rw [list_take_drop_length hab hb]; omega
  rw [← @List.getElem_zero _ _ h0]
  exact (list_take_drop_getElem hab hb h0).trans (getElem_congr_idx _ _ (by omega))

private theorem list_take_drop_getLast {α : Type} {L : List α} {a b : Nat}
    (hab : a ≤ b) (hb : b < L.length) (hne : (L.drop a).take (b - a + 1) ≠ []) :
    ((L.drop a).take (b - a + 1)).getLast hne = L[b]'hb := by
  have hlen : ((L.drop a).take (b - a + 1)).length = b - a + 1 := list_take_drop_length hab hb
  rw [List.getLast_eq_getElem]
  exact (list_take_drop_getElem hab hb (by omega)).trans (getElem_congr_idx _ _ (by omega))

private theorem sliceCycleVPath {n : Nat} {G H : SimpleGraph n} (C : SimpleCycle G)
    (a b : Nat) (hab : a < b) (hb : b < C.verts.length)
    (hH : ∀ i (_hi1 : a ≤ i) (_hi2 : i < b), H.adj (C.verts[i]'(by omega)) (C.verts[i + 1]'(by omega))) :
    IsSimpleVPath H ((C.verts.drop a).take (b - a + 1)) := by
  have hlen : ((C.verts.drop a).take (b - a + 1)).length = b - a + 1 :=
    list_take_drop_length (Nat.le_of_lt hab) hb
  have hne : (C.verts.drop a).take (b - a + 1) ≠ [] := by
    intro h0; rw [h0] at hlen; simp at hlen
  refine ⟨by omega, list_nodup_take_drop C.nodup a (b - a + 1), ?_⟩
  apply isAdjChain_of_get hne
  intro j hj
  rw [hlen] at hj
  rw [list_take_drop_getElem (Nat.le_of_lt hab) hb (by omega),
      list_take_drop_getElem (Nat.le_of_lt hab) hb (by omega)]
  have h1 : C.verts[a + (j + 1)]'(by omega) =
      C.verts[(a + j) + 1]'(by omega) := getElem_congr_idx _ _ (by omega)
  rw [h1]
  exact hH (a + j) (by omega) (by omega)

private theorem slice_pel_eq {n : Nat} {G H : SimpleGraph n} (C : SimpleCycle G) (φH : EdgeLabeling H)
    {a b q : Nat} (hab : a ≤ b) (hb : b < C.verts.length)
    (hq : q + 1 < ((C.verts.drop a).take (b - a + 1)).length) :
    pathEdgeLabel φH ((C.verts.drop a).take (b - a + 1)) q hq =
      φH.val (C.verts[a + q]'(by rw [list_take_drop_length hab hb] at hq; omega))
        (C.verts[a + q + 1]'(by rw [list_take_drop_length hab hb] at hq; omega)) := by
  dsimp [pathEdgeLabel]
  rw [list_take_drop_getElem hab hb (by omega), list_take_drop_getElem hab hb hq]
  congr 1

private theorem revSimpleVPath {n : Nat} {H : SimpleGraph n} {s : List (Fin n)}
    (hs : IsSimpleVPath H s) : IsSimpleVPath H s.reverse := by
  have hlen2 : 2 ≤ s.length := hs.1
  have hlen : s.reverse.length = s.length := List.length_reverse
  have hne : s.reverse ≠ [] := by
    intro h0; rw [h0] at hlen; simp at hlen; omega
  refine ⟨by omega, list_nodup_reverse hs.2.1, ?_⟩
  apply isAdjChain_of_get hne
  intro j hj
  rw [List.getElem_reverse (by omega), List.getElem_reverse (by omega)]
  have hadj := isAdjChain_get hs.2.2 (s.length - 2 - j) (by omega)
  have h1 : s[s.length - 1 - j]'(by omega) = s[s.length - 2 - j + 1]'(by omega) :=
    getElem_congr_idx _ _ (by omega)
  have h2 : s[s.length - 1 - (j + 1)]'(by omega) = s[s.length - 2 - j]'(by omega) :=
    getElem_congr_idx _ _ (by omega)
  rw [h1, h2]
  exact H.symm hadj

private theorem pathEdgeLabel_inj {n : Nat} {H : SimpleGraph n} (φ : EdgeLabeling H)
    {s : List (Fin n)} (hs : IsSimpleVPath H s) {i j : Nat}
    (hi : i + 1 < s.length) (hj : j + 1 < s.length)
    (heq : pathEdgeLabel φ s i hi = pathEdgeLabel φ s j hj) : i = j := by
  have hadj_i := isAdjChain_get hs.2.2 i hi
  have hadj_j := isAdjChain_get hs.2.2 j hj
  rcases φ.adj_inj hadj_i hadj_j heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact nodup_getElem_inj hs.2.1 (by omega) (by omega) h1
  · exfalso
    have h1' := nodup_getElem_inj hs.2.1 (by omega) hj h1
    have h2' := nodup_getElem_inj hs.2.1 hi (by omega) h2
    omega

private theorem pathEdgeLabel_reverse {n : Nat} {H : SimpleGraph n} (φ : EdgeLabeling H)
    {s : List (Fin n)} (_hs : IsSimpleVPath H s) (j : Nat) (hj : j + 1 < s.reverse.length) :
    pathEdgeLabel φ s.reverse j hj =
      pathEdgeLabel φ s (s.length - 2 - j) (by rw [List.length_reverse] at hj; omega) := by
  have hlen : s.reverse.length = s.length := List.length_reverse
  dsimp [pathEdgeLabel]
  rw [List.getElem_reverse (by omega), List.getElem_reverse (by omega), φ.symm]
  congr 1
  · exact getElem_congr_idx _ _ (by omega)
  · exact getElem_congr_idx _ _ (by omega)

private theorem cycle_edgeLabel_eq_of_next {n : Nat} {G : SimpleGraph n}
    (C : SimpleCycle G) (φ : EdgeLabeling G) {i j : Nat}
    (hi : i < C.verts.length) (hj : j < C.verts.length)
    (hnx : nextIdx C.verts.length i = j) :
    C.edgeLabel φ i hi = φ.val (C.verts[i]'hi) (C.verts[j]'hj) := by
  dsimp [SimpleCycle.edgeLabel]
  exact congrArg (φ.val (C.verts[i]'hi))
    (getElem_congr_idx (nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge)) hj hnx)

private theorem cycle_min_on_range {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G)
    (φ : EdgeLabeling G) (a c : Nat) (hac : a ≤ c) (hc : c < C.verts.length) :
    ∃ m, ∃ hm : m < C.verts.length, a ≤ m ∧ m ≤ c ∧
      (∀ t (ht : t < C.verts.length), a ≤ t → t ≤ c → C.edgeLabel φ m hm ≤ C.edgeLabel φ t ht) ∧
      (∀ hma : a < m, C.edgeLabel φ m hm < C.edgeLabel φ (m - 1) (by omega)) ∧
      (∀ hmc : m < c, C.edgeLabel φ m hm < C.edgeLabel φ (m + 1) (by omega)) := by
  let f : Nat → Int := fun idx => if h : idx < C.verts.length then C.edgeLabel φ idx h else 0
  obtain ⟨m, hma, hmc, hm_min⟩ := exists_min_on_range f a c hac
  have hm : m < C.verts.length := by omega
  have hf_m : f m = C.edgeLabel φ m hm := by simp [f, hm]
  refine ⟨m, hm, hma, hmc, ?_, ?_, ?_⟩
  · intro t ht hta htc
    have hf_t : f t = C.edgeLabel φ t ht := by simp [f, ht]
    rw [← hf_m, ← hf_t]
    exact hm_min t hta htc
  · intro hgt
    have hm1 : m - 1 < C.verts.length := by omega
    have hf_p : f (m - 1) = C.edgeLabel φ (m - 1) hm1 := by simp [f, hm1]
    have hle := hm_min (m - 1) (by omega) (by omega)
    rw [hf_m, hf_p] at hle
    have hne_i : m ≠ m - 1 := by omega
    have hne_v : C.edgeLabel φ m hm ≠ C.edgeLabel φ (m - 1) hm1 :=
      fun h => hne_i (C.edgeLabel_inj φ m (m - 1) hm hm1 h)
    omega
  · intro hlt
    have hm1 : m + 1 < C.verts.length := by omega
    have hf_n : f (m + 1) = C.edgeLabel φ (m + 1) hm1 := by simp [f, hm1]
    have hle := hm_min (m + 1) (by omega) (by omega)
    rw [hf_m, hf_n] at hle
    have hne_i : m ≠ m + 1 := by omega
    have hne_v : C.edgeLabel φ m hm ≠ C.edgeLabel φ (m + 1) hm1 :=
      fun h => hne_i (C.edgeLabel_inj φ m (m + 1) hm hm1 h)
    omega

private theorem isLocalMin_of_range_min {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G)
    (φ : EdgeLabeling G) {a c m : Nat} (_hac : a ≤ c) (_hc : c < C.verts.length)
    (hma : a ≤ m) (hmc : m ≤ c) (hm : m < C.verts.length)
    (hm_left : ∀ hma' : a < m, C.edgeLabel φ m hm < C.edgeLabel φ (m - 1) (by omega))
    (hm_right : ∀ hmc' : m < c, C.edgeLabel φ m hm < C.edgeLabel φ (m + 1) (by omega))
    (ha_out : C.edgeLabel φ m hm < C.edgeLabel φ (prevIdx C.verts.length a)
      (prevIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge) (by omega)))
    (hc_out : C.edgeLabel φ m hm < C.edgeLabel φ (nextIdx C.verts.length c)
      (nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) :
    C.IsLocalMin φ m hm := by
  have hpos : 0 < C.verts.length := Nat.lt_of_lt_of_le (by omega) C.len_ge
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_or_lt_of_le hma with rfl | hgt
    · exact ha_out
    · have hpr : prevIdx C.verts.length m = m - 1 := by
        dsimp [prevIdx]; simp only [show m ≠ 0 by omega, ↓reduceIte]
      rw [C.edgeLabel_congr φ (prevIdx_lt hpos hm) (by omega) hpr]
      exact hm_left hgt
  · rcases Nat.eq_or_lt_of_le hmc with rfl | hlt
    · exact hc_out
    · have hnx : nextIdx C.verts.length m = m + 1 := by
        dsimp [nextIdx]; simp only [show m + 1 < C.verts.length by omega, ↓reduceIte]
      rw [C.edgeLabel_congr φ (nextIdx_lt hpos) (by omega) hnx]
      exact hm_right hlt

private theorem not_inc_of_split_no_inc {n : Nat} {H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int}
    (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    {s : List (Fin n)} (hs : IsSimpleVPath H s) (hne : s ≠ [])
    (hhu : inH (s.head hne) = true) (hhv : inH (s.getLast hne) = true)
    (htu : vtype (s.head hne) = 1) (htv : vtype (s.getLast hne) = 1)
    (hwu : inWPlus (s.head hne) = false) (hwv : inWPlus (s.getLast hne) = true) :
    ∃ j, ∃ hj : j + 2 < s.length,
      pathEdgeLabel φH s (j + 1) hj < pathEdgeLabel φH s j (by omega) := by
  refine Classical.byContradiction fun hno => ?_
  have hinc : ∀ j (hj : j + 2 < s.length),
      φH.val (s[j]'(by omega)) (s[j + 1]'(by omega)) < φH.val (s[j + 1]'(by omega)) (s[j + 2]'hj) := by
    intro j hj
    refine Classical.byContradiction fun hle => ?_
    have hne_v : pathEdgeLabel φH s j (by omega) ≠ pathEdgeLabel φH s (j + 1) hj :=
      fun heq => by have := pathEdgeLabel_inj φH hs (by omega) hj heq; omega
    have hlt_rev : pathEdgeLabel φH s (j + 1) hj < pathEdgeLabel φH s j (by omega) := by
      change ¬ (pathEdgeLabel φH s j (by omega) < pathEdgeLabel φH s (j + 1) hj) at hle
      omega
    exact hno ⟨j, hj, hlt_rev⟩
  let P : IncPath H φH (s.head hne) (s.getLast hne) :=
    { verts := s
      head_eq := List.head?_eq_some_head hne
      last_eq := List.getLast?_eq_some_getLast hne
      nodup := hs.2.1
      adjChain := hs.2.2
      incChain := isIncChain_of_get hne hinc }
  exact hdec.split_no_inc (s.head hne) (s.getLast hne) hhu htu hwu hhv htv hwv ⟨P⟩

private theorem not_dec_of_split_no_inc {n : Nat} {H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int}
    (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    {s : List (Fin n)} (hs : IsSimpleVPath H s) (hne : s ≠ [])
    (hhu : inH (s.head hne) = true) (hhv : inH (s.getLast hne) = true)
    (htu : vtype (s.head hne) = 1) (htv : vtype (s.getLast hne) = 1)
    (hwu : inWPlus (s.head hne) = true) (hwv : inWPlus (s.getLast hne) = false) :
    ∃ j, ∃ hj : j + 2 < s.length,
      pathEdgeLabel φH s j (by omega) < pathEdgeLabel φH s (j + 1) hj := by
  have hs_rev := revSimpleVPath hs
  have hlen_rev : s.reverse.length = s.length := List.length_reverse
  have hlen2 : 2 ≤ s.length := hs.1
  have hne_rev : s.reverse ≠ [] := by intro h0; rw [h0] at hlen_rev; simp at hlen_rev; omega
  have hhead_rev : s.reverse.head hne_rev = s.getLast hne := List.head_reverse hne_rev
  have hlast_rev : s.reverse.getLast hne_rev = s.head hne := List.getLast_reverse hne_rev
  obtain ⟨j, hj, hlt⟩ := not_inc_of_split_no_inc hdec hs_rev hne_rev
    (by rw [hhead_rev]; exact hhv) (by rw [hlast_rev]; exact hhu)
    (by rw [hhead_rev]; exact htv) (by rw [hlast_rev]; exact htu)
    (by rw [hhead_rev]; exact hwv) (by rw [hlast_rev]; exact hwu)
  rw [pathEdgeLabel_reverse φH hs (j + 1) hj, pathEdgeLabel_reverse φH hs j (by omega)] at hlt
  have hidx : s.length - 2 - (j + 1) + 2 < s.length := by rw [hlen_rev] at hj; omega
  refine ⟨s.length - 2 - (j + 1), hidx, ?_⟩
  have heq : pathEdgeLabel φH s (s.length - 2 - (j + 1) + 1) hidx =
      pathEdgeLabel φH s (s.length - 2 - j) (by rw [hlen_rev] at hj; omega) := by
    dsimp [pathEdgeLabel]
    congr 1
    · exact getElem_congr_idx _ _ (by rw [hlen_rev] at hj; omega)
    · exact getElem_congr_idx _ _ (by rw [hlen_rev] at hj; omega)
  rw [heq]; exact hlt

private theorem decent22_ends_or_two {n : Nat} {H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int}
    (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    {s : List (Fin n)} (hs : IsSimpleVPath H s) (hne : s ≠ []) (hlen : 4 ≤ s.length)
    (hhu : inH (s.head hne) = true) (hhv : inH (s.getLast hne) = true)
    (htu : vtype (s.head hne) = 2) (htv : vtype (s.getLast hne) = 2)
    (hint : ∀ i (hi : 0 < i ∧ i + 1 < s.length), inH (s[i]'(by omega)) = true ∧ vtype (s[i]'(by omega)) ≠ 2) :
    (∃ i, ∃ j, ∃ hi : i + 1 < s.length, ∃ hj : j + 1 < s.length,
      i ≠ j ∧ PathIsImin φH k s i hi ∧ PathIsImin φH k s j hj) ∨
    (∃ i, ∃ hi : 0 < i ∧ i + 2 < s.length,
      PathIsImin φH k s i (by omega) ∧
      k ≤ pathEdgeLabel φH s 0 (by omega) ∧
      k ≤ pathEdgeLabel φH s (s.length - 2) (by omega)) := by
  rcases hdec.decent_22 s hs hne hlen hhu hhv htu htv hint with htwo | ⟨j₁, i, j₂, hj₁, hi, hj₂, hlt1, hlt2, hk1, hk2, himin⟩
  · exact Or.inl htwo
  · have hi_int : 0 < i ∧ i + 2 < s.length := ⟨by omega, by omega⟩
    by_cases he0 : pathEdgeLabel φH s 0 (by omega) < k
    · have hj1_pos : 0 < j₁ := by
        rcases Nat.eq_zero_or_pos j₁ with hj0 | hpos
        · exfalso
          have heq : pathEdgeLabel φH s j₁ hj₁ = pathEdgeLabel φH s 0 (by omega) := by
            dsimp [pathEdgeLabel]
            rw [getElem_congr_idx _ _ hj0, getElem_congr_idx _ _ (by omega : j₁ + 1 = 0 + 1)]
          rw [heq] at hk1; omega
        · exact hpos
      let f : Nat → Int := fun idx =>
        if h : idx + 1 < s.length then pathEdgeLabel φH s idx h else 0
      obtain ⟨m, hm0, hmj, hm_min⟩ := exists_min_on_range f 0 (j₁ - 1) (by omega)
      have hm_lt : m + 1 < s.length := by omega
      have hf_m : f m = pathEdgeLabel φH s m hm_lt := by simp [f, hm_lt]
      have hf_0 : f 0 = pathEdgeLabel φH s 0 (by omega) := by
        have h0 : 0 + 1 < s.length := by omega
        simp [f, h0]
      have hm_le_0 : pathEdgeLabel φH s m hm_lt ≤ pathEdgeLabel φH s 0 (by omega) := by
        rw [← hf_m, ← hf_0]; exact hm_min 0 (Nat.le_refl _) (by omega)
      have hm_k : pathEdgeLabel φH s m hm_lt < k := Int.lt_of_le_of_lt hm_le_0 he0
      have hm_loc : PathIsLocalMin φH s m hm_lt := by
        constructor
        · intro hm_pos
          have hm1_lt : (m - 1) + 1 < s.length := by omega
          have hf_prev : f (m - 1) = pathEdgeLabel φH s (m - 1) hm1_lt := by simp [f, hm1_lt]
          have hle := hm_min (m - 1) (by omega) (by omega)
          rw [hf_m, hf_prev] at hle
          have hne_idx : m ≠ m - 1 := by omega
          have hne_val : pathEdgeLabel φH s m hm_lt ≠ pathEdgeLabel φH s (m - 1) hm1_lt := fun h =>
            hne_idx (pathEdgeLabel_inj φH hs hm_lt hm1_lt h)
          omega
        · intro hmlast
          by_cases hm_eq : m + 1 = j₁
          · have hlt_j1 : pathEdgeLabel φH s m hm_lt < pathEdgeLabel φH s j₁ hj₁ :=
              Int.lt_of_lt_of_le hm_k hk1
            have heq : pathEdgeLabel φH s (m + 1) hmlast = pathEdgeLabel φH s j₁ hj₁ := by
              dsimp [pathEdgeLabel]
              rw [getElem_congr_idx _ _ hm_eq, getElem_congr_idx _ _ (by omega : m + 1 + 1 = j₁ + 1)]
            rw [heq]; exact hlt_j1
          · have hle := hm_min (m + 1) (by omega) (by omega)
            have hf_next : f (m + 1) = pathEdgeLabel φH s (m + 1) hmlast := by simp [f, hmlast]
            rw [hf_m, hf_next] at hle
            have hne_idx : m ≠ m + 1 := by omega
            have hne_val : pathEdgeLabel φH s m hm_lt ≠ pathEdgeLabel φH s (m + 1) hmlast := fun h =>
              hne_idx (pathEdgeLabel_inj φH hs hm_lt hmlast h)
            omega
      exact Or.inl ⟨m, i, hm_lt, hi, by omega, ⟨hm_loc, Or.inr hm_k⟩, himin⟩
    · by_cases heL : pathEdgeLabel φH s (s.length - 2) (by omega) < k
      · have hj2_lt : j₂ + 1 ≤ s.length - 2 := by
          rcases Nat.lt_or_ge j₂ (s.length - 2) with hlt | hge
          · exact hlt
          · exfalso
            have hj2_eq : j₂ = s.length - 2 := by omega
            have heq : pathEdgeLabel φH s j₂ hj₂ = pathEdgeLabel φH s (s.length - 2) (by omega) := by
              dsimp [pathEdgeLabel]
              rw [getElem_congr_idx _ _ hj2_eq, getElem_congr_idx _ _ (by omega : j₂ + 1 = s.length - 2 + 1)]
            rw [heq] at hk2; omega
        let f : Nat → Int := fun idx =>
          if h : idx + 1 < s.length then pathEdgeLabel φH s idx h else 0
        obtain ⟨m, hmj, hmL, hm_min⟩ := exists_min_on_range f (j₂ + 1) (s.length - 2) hj2_lt
        have hm_lt : m + 1 < s.length := by omega
        have hf_m : f m = pathEdgeLabel φH s m hm_lt := by simp [f, hm_lt]
        have hf_L : f (s.length - 2) = pathEdgeLabel φH s (s.length - 2) (by omega) := by
          have hL' : (s.length - 2) + 1 < s.length := by omega
          simp [f, hL']
        have hm_le_L : pathEdgeLabel φH s m hm_lt ≤ pathEdgeLabel φH s (s.length - 2) (by omega) := by
          rw [← hf_m, ← hf_L]; exact hm_min (s.length - 2) (by omega) (Nat.le_refl _)
        have hm_k : pathEdgeLabel φH s m hm_lt < k := Int.lt_of_le_of_lt hm_le_L heL
        have hm_loc : PathIsLocalMin φH s m hm_lt := by
          constructor
          · intro hm_pos
            by_cases hm_eq : m - 1 = j₂
            · have hlt_j2 : pathEdgeLabel φH s m hm_lt < pathEdgeLabel φH s j₂ hj₂ := by omega
              have h1 : pathEdgeLabel φH s (m - 1) (by omega) = pathEdgeLabel φH s j₂ hj₂ := by
                dsimp [pathEdgeLabel]; congr 1
                · exact getElem_congr_idx _ _ (by omega)
                · exact getElem_congr_idx _ _ (by omega)
              rw [h1]; exact hlt_j2
            · have hm1_lt : (m - 1) + 1 < s.length := by omega
              have hf_prev : f (m - 1) = pathEdgeLabel φH s (m - 1) hm1_lt := by simp [f, hm1_lt]
              have hle := hm_min (m - 1) (by omega) (by omega)
              rw [hf_m, hf_prev] at hle
              have hne_idx : m ≠ m - 1 := by omega
              have hne_val : pathEdgeLabel φH s m hm_lt ≠ pathEdgeLabel φH s (m - 1) hm1_lt := fun h =>
                hne_idx (pathEdgeLabel_inj φH hs hm_lt hm1_lt h)
              omega
          · intro hmlast
            have hf_next : f (m + 1) = pathEdgeLabel φH s (m + 1) hmlast := by simp [f, hmlast]
            have hle := hm_min (m + 1) (by omega) (by omega)
            rw [hf_m, hf_next] at hle
            have hne_idx : m ≠ m + 1 := by omega
            have hne_val : pathEdgeLabel φH s m hm_lt ≠ pathEdgeLabel φH s (m + 1) hmlast := fun h =>
              hne_idx (pathEdgeLabel_inj φH hs hm_lt hmlast h)
            omega
        exact Or.inl ⟨i, m, hi, hm_lt, by omega, himin, ⟨hm_loc, Or.inr hm_k⟩⟩
      · exact Or.inr ⟨i, hi_int, himin, by omega, by omega⟩

/-! ## Edge Band Classification & Bounds Bundle -/

private structure BandContext {n : Nat} (G H : SimpleGraph n) (inH inWPlus : Fin n → Bool)
    (vtype : Fin n → Fin 3) (φH : EdgeLabeling H) (k : Int) (φ : EdgeLabeling G) (M_H M₁ : Int) where
  hM_H_pos : 1 ≤ M_H
  hM₁_pos : 1 ≤ M₁
  classify : ∀ {a b : Fin n}, G.adj a b →
    isF1Edge inH vtype a b = true ∨
    (inG1 inH vtype a = true ∧ inG1 inH vtype b = true) ∨ H.adj a b
  excl_F_G1 : ∀ {a b}, isF1Edge inH vtype a b = true →
    ¬ (inG1 inH vtype a = true ∧ inG1 inH vtype b = true)
  excl_F_H : ∀ {a b}, isF1Edge inH vtype a b = true → ¬ H.adj a b
  excl_G1_H : ∀ {a b}, inG1 inH vtype a = true → inG1 inH vtype b = true → ¬ H.adj a b
  hFm_bounds : ∀ u v, isF1Edge inH vtype u v = true → isF1PlusEdge inH inWPlus vtype u v = false →
    φ.val u v ≤ -1
  hFp_bounds : ∀ u v, isF1Edge inH vtype u v = true → isF1PlusEdge inH inWPlus vtype u v = true →
    2 * M_H + M₁ + 1 ≤ φ.val u v
  hG1_bounds : ∀ u v, inG1 inH vtype u = true → inG1 inH vtype v = true →
    M_H + 1 ≤ φ.val u v ∧ φ.val u v ≤ M_H + M₁
  hHm_bounds : ∀ u v, H.adj u v → φH.val u v < k → 1 ≤ φ.val u v ∧ φ.val u v ≤ M_H
  hHp_bounds : ∀ u v, H.adj u v → ¬ (φH.val u v < k) → M_H + M₁ + 1 ≤ φ.val u v ∧ φ.val u v ≤ 2 * M_H + M₁
  hH_order : ∀ u v x y, H.adj u v → H.adj x y → (φH.val u v < φH.val x y ↔ φ.val u v < φ.val x y)

private theorem band_H_ge1 {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int} {φ : EdgeLabeling G} {M_H M₁ : Int}
    (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁) {u v : Fin n} (hH : H.adj u v) :
    1 ≤ φ.val u v := by
  have h1 := ctx.hM_H_pos; have h2 := ctx.hM₁_pos
  by_cases hk : φH.val u v < k
  · exact (ctx.hHm_bounds u v hH hk).1
  · have := (ctx.hHp_bounds u v hH hk).1; omega

private theorem band_H_le_Fp {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int} {φ : EdgeLabeling G} {M_H M₁ : Int}
    (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁) {u v : Fin n} (hH : H.adj u v) :
    φ.val u v ≤ 2 * M_H + M₁ := by
  have h1 := ctx.hM_H_pos; have h2 := ctx.hM₁_pos
  by_cases hk : φH.val u v < k
  · have := (ctx.hHm_bounds u v hH hk).2; omega
  · exact (ctx.hHp_bounds u v hH hk).2

private theorem band_G1_ge1 {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int} {φ : EdgeLabeling G} {M_H M₁ : Int}
    (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁) {u v : Fin n}
    (hu : inG1 inH vtype u = true) (hv : inG1 inH vtype v = true) :
    1 ≤ φ.val u v := by
  have h1 := ctx.hM_H_pos; have := (ctx.hG1_bounds u v hu hv).1; omega

private theorem band_G1_lt_Fp {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int} {φ : EdgeLabeling G} {M_H M₁ : Int}
    (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁) {u v x y : Fin n}
    (hf : isF1Edge inH vtype x y = true) (hp : isF1PlusEdge inH inWPlus vtype x y = true)
    (hu : inG1 inH vtype u = true) (hv : inG1 inH vtype v = true) :
    φ.val u v < φ.val x y := by
  have h1 := ctx.hM_H_pos
  have := (ctx.hG1_bounds u v hu hv).2
  have := ctx.hFp_bounds x y hf hp
  omega

private theorem edge_band_of_not_H {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int} {φ : EdgeLabeling G} {M_H M₁ : Int}
    (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    {u v : Fin n} (hadj : G.adj u v) (hnH : ¬ H.adj u v) :
    (isF1Edge inH vtype u v = true ∧ isF1PlusEdge inH inWPlus vtype u v = false) ∨
    (isF1Edge inH vtype u v = true ∧ isF1PlusEdge inH inWPlus vtype u v = true) ∨
    (inG1 inH vtype u = true ∧ inG1 inH vtype v = true) := by
  rcases ctx.classify hadj with hf | hg | hh
  · cases hp : isF1PlusEdge inH inWPlus vtype u v
    · exact Or.inl ⟨hf, rfl⟩
    · exact Or.inr (Or.inl ⟨hf, rfl⟩)
  · exact Or.inr (Or.inr hg)
  · exact absurd hh hnH

private theorem F1_endpoint_info {n : Nat} (inH inWPlus : Fin n → Bool) (vtype : Fin n → Fin 3)
    {a w : Fin n} (hf : isF1Edge inH vtype a w = true) (hw_in : inH w = true) :
    vtype w = 1 ∧ inH a = false ∧ (inWPlus w = isF1PlusEdge inH inWPlus vtype a w) := by
  simp only [isF1Edge, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hf
  rcases hf with ⟨⟨haf, _⟩, hw1⟩ | ⟨⟨hwf, _⟩, _⟩
  · refine ⟨hw1, haf, ?_⟩
    simp [isF1PlusEdge, haf, hw_in, hw1]
  · rw [hw_in] at hwf; contradiction

/-! ## Modular First-Piece Lemmas (`W`–`V₂` and `V₂`–`V₂` starting at `0`) -/

private theorem lift_H_lt_prev {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int} {φ : EdgeLabeling G} {M_H M₁ : Int}
    (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) {t₁ idx : Nat} (ht1_lt : t₁ < C.verts.length)
    (hH : ∀ t (ht : t < t₁), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega)))
    (hidx : idx + 1 ≤ t₁) (hpos : 0 < idx)
    (hcmp : φH.val (C.verts[idx]'(by omega)) (C.verts[idx + 1]'(by omega)) <
      φH.val (C.verts[idx - 1]'(by omega)) (C.verts[idx]'(by omega))) :
    C.edgeLabel φ idx (by omega) < C.edgeLabel φ (idx - 1) (by omega) := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hnx_i : nextIdx C.verts.length idx = idx + 1 := by
    dsimp [nextIdx]; simp only [show idx + 1 < C.verts.length by omega, ↓reduceIte]
  have hnx_p : nextIdx C.verts.length (idx - 1) = idx := by
    dsimp [nextIdx]; simp only [show idx - 1 + 1 < C.verts.length by omega, ↓reduceIte]; omega
  rw [cycle_edgeLabel_eq_of_next C φ (by omega) (by omega) hnx_i,
      cycle_edgeLabel_eq_of_next C φ (by omega) (by omega) hnx_p]
  have hadj_i := hH idx (by omega)
  have hadj_p : H.adj (C.verts[idx - 1]'(by omega)) (C.verts[idx]'(by omega)) :=
    getElem_congr_idx _ _ (by omega : idx - 1 + 1 = idx) ▸ hH (idx - 1) (by omega)
  exact (ctx.hH_order _ _ _ _ hadj_i hadj_p).mp hcmp

private theorem lift_H_lt_next {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int} {φ : EdgeLabeling G} {M_H M₁ : Int}
    (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) {t₁ idx : Nat} (ht1_lt : t₁ < C.verts.length)
    (hH : ∀ t (ht : t < t₁), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega)))
    (hidx : idx + 2 ≤ t₁)
    (hcmp : φH.val (C.verts[idx]'(by omega)) (C.verts[idx + 1]'(by omega)) <
      φH.val (C.verts[idx + 1]'(by omega)) (C.verts[idx + 2]'(by omega))) :
    C.edgeLabel φ idx (by omega) < C.edgeLabel φ (idx + 1) (by omega) := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hnx_i : nextIdx C.verts.length idx = idx + 1 := by
    dsimp [nextIdx]; simp only [show idx + 1 < C.verts.length by omega, ↓reduceIte]
  have hnx_n : nextIdx C.verts.length (idx + 1) = idx + 2 := by
    dsimp [nextIdx]; simp only [show idx + 1 + 1 < C.verts.length by omega, ↓reduceIte]
  rw [cycle_edgeLabel_eq_of_next C φ (by omega) (by omega) hnx_i,
      cycle_edgeLabel_eq_of_next C φ (by omega) (by omega) hnx_n]
  exact (ctx.hH_order _ _ _ _ (hH idx (by omega)) (hH (idx + 1) (by omega))).mp hcmp

private theorem lift_H_interior_local_min {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int} {φ : EdgeLabeling G} {M_H M₁ : Int}
    (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) {t₁ idx : Nat} (ht1_lt : t₁ < C.verts.length)
    (hH : ∀ t (ht : t < t₁), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega)))
    (hpos : 0 < idx) (hn : idx + 2 ≤ t₁)
    (h1 : φH.val (C.verts[idx]'(by omega)) (C.verts[idx + 1]'(by omega)) <
      φH.val (C.verts[idx - 1]'(by omega)) (C.verts[idx]'(by omega)))
    (h2 : φH.val (C.verts[idx]'(by omega)) (C.verts[idx + 1]'(by omega)) <
      φH.val (C.verts[idx + 1]'(by omega)) (C.verts[idx + 2]'(by omega))) :
    C.IsLocalMin φ idx (by omega) := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  refine ⟨?_, ?_⟩
  · have hpr : prevIdx C.verts.length idx = idx - 1 := by
      dsimp [prevIdx]; simp only [show idx ≠ 0 by omega, ↓reduceIte]
    rw [C.edgeLabel_congr φ (prevIdx_lt hL_pos (by omega)) (by omega) hpr]
    exact lift_H_lt_prev ctx C ht1_lt hH (by omega) hpos h1
  · have hnx : nextIdx C.verts.length idx = idx + 1 := by
      dsimp [nextIdx]; simp only [show idx + 1 < C.verts.length by omega, ↓reduceIte]
    rw [C.edgeLabel_congr φ (nextIdx_lt hL_pos) (by omega) hnx]
    exact lift_H_lt_next ctx C ht1_lt hH hn h2

private theorem lift_H_end_G1_local_min {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int} {φ : EdgeLabeling G} {M_H M₁ : Int}
    (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) {t₁ : Nat} (ht1_ge2 : 2 ≤ t₁) (ht1_lt : t₁ < C.verts.length)
    (hH : ∀ t (ht : t < t₁), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega)))
    (hk_neg : φH.val (C.verts[t₁ - 1]'(by omega)) (C.verts[t₁]'ht1_lt) < k)
    (hprev : φH.val (C.verts[t₁ - 1]'(by omega)) (C.verts[t₁]'ht1_lt) <
      φH.val (C.verts[t₁ - 2]'(by omega)) (C.verts[t₁ - 1]'(by omega)))
    (hG1_a : inG1 inH vtype (C.verts[t₁]'ht1_lt) = true)
    (hG1_b : inG1 inH vtype (C.verts[nextIdx C.verts.length t₁]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true) :
    C.IsLocalMin φ (t₁ - 1) (by omega) := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  have hr : t₁ - 1 < C.verts.length := by omega
  refine ⟨?_, ?_⟩
  · have hpr : prevIdx C.verts.length (t₁ - 1) = t₁ - 2 := by
      dsimp [prevIdx]; simp only [show t₁ - 1 ≠ 0 by omega, ↓reduceIte]; omega
    rw [C.edgeLabel_congr φ (prevIdx_lt hL_pos hr) (by omega) hpr]
    have hprev' : φH.val (C.verts[t₁ - 1]'(by omega)) (C.verts[t₁ - 1 + 1]'(by omega)) <
        φH.val (C.verts[t₁ - 1 - 1]'(by omega)) (C.verts[t₁ - 1]'(by omega)) := by
      rw [getElem_congr_idx (by omega) ht1_lt (by omega : t₁ - 1 + 1 = t₁),
          getElem_congr_idx (by omega) (by omega) (by omega : t₁ - 1 - 1 = t₁ - 2)]
      exact hprev
    exact lift_H_lt_prev ctx C ht1_lt hH (by omega) (by omega) hprev'
  · have hnx : nextIdx C.verts.length (t₁ - 1) = t₁ := by
      dsimp [nextIdx]; simp only [show t₁ - 1 + 1 < C.verts.length by omega, ↓reduceIte]; omega
    rw [C.edgeLabel_congr φ (nextIdx_lt hL_pos) ht1_lt hnx,
        cycle_edgeLabel_eq_of_next C φ hr ht1_lt hnx]
    dsimp [SimpleCycle.edgeLabel]
    have hadj : H.adj (C.verts[t₁ - 1]'(by omega)) (C.verts[t₁]'ht1_lt) :=
      getElem_congr_idx (by omega) ht1_lt (by omega : t₁ - 1 + 1 = t₁) ▸ hH (t₁ - 1) (by omega)
    have hbH := ctx.hHm_bounds _ _ hadj hk_neg
    have hbG := ctx.hG1_bounds _ _ hG1_a hG1_b
    omega

/-- Data for splitting `[0 .. t₁]` (`W` to `V₂`) at the last `W`-vertex `t₀ < t₁ - 1`. -/
private theorem split_W_to_V2_t0 {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {hswell : IsSwellWithoutC G H inH vtype}
    {φH : EdgeLabeling H} {k : Int} (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    (C : SimpleCycle G) {t₁ : Nat} (ht1_ge1 : 1 ≤ t₁) (ht1_lt : t₁ < C.verts.length)
    (h0_in : inH (C.verts[0]'(by omega)) = true) (h0_t1 : vtype (C.verts[0]'(by omega)) = 1)
    (ht1_in : inH (C.verts[t₁]'ht1_lt) = true) (ht1_t2 : vtype (C.verts[t₁]'ht1_lt) = 2)
    (hint : ∀ j (_ : 0 < j) (hj2 : j < t₁), vtype (C.verts[j]'(by omega)) ≠ 2)
    (hH : ∀ t (ht : t < t₁), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega))) :
    ∃ t₀, ∃ ht0_lt : t₀ < C.verts.length, t₀ + 1 < t₁ ∧
      inH (C.verts[t₀]'ht0_lt) = true ∧ vtype (C.verts[t₀]'ht0_lt) = 1 ∧
      ∀ i (hi : 0 < i ∧ i + 1 < ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length),
        inH (((C.verts.drop t₀).take (t₁ - t₀ + 1))[i]'(by omega)) = true ∧
        vtype (((C.verts.drop t₀).take (t₁ - t₀ + 1))[i]'(by omega)) = 0 := by
  have ht1_ge2 : 2 ≤ t₁ := by
    rcases Nat.lt_or_ge t₁ 2 with hlt | hge
    · exfalso
      have h01 := hH 0 ht1_ge1
      rw [getElem_congr_idx (by omega) ht1_lt (by omega : 0 + 1 = t₁)] at h01
      exact hdec.no_t1_t2 _ _ h0_in ht1_in h0_t1 ht1_t2 h01
    · exact hge
  obtain ⟨t₀, ht0_ge, ht0_lt, ht0_p, ht0_max⟩ :=
    last_idx (fun t => if ht : t < C.verts.length then decide (vtype (C.verts[t]'ht) = 1) else false)
      0 (t₁ - 1) (by omega) (by simp [show (0 : Nat) < C.verts.length by omega, h0_t1])
  have ht0_ltL : t₀ < C.verts.length := by omega
  have ht0_t1 : vtype (C.verts[t₀]'ht0_ltL) = 1 := by
    simp only [ht0_ltL, ↓reduceDIte, decide_eq_true_eq] at ht0_p; exact ht0_p
  have ht0_in : inH (C.verts[t₀]'ht0_ltL) = true := by
    rcases Nat.eq_zero_or_pos t₀ with rfl | hpos
    · exact h0_in
    · have := (hswell.h_sub (C.verts[t₀ - 1]'(by omega)) (C.verts[t₀ - 1 + 1]'(by omega)) (hH (t₀ - 1) (by omega))).2.1
      exact (getElem_congr_idx (by omega) ht0_ltL (by omega : t₀ - 1 + 1 = t₀)) ▸ this
  have ht01_gap : t₀ + 1 < t₁ := by
    rcases Nat.lt_or_ge (t₀ + 1) t₁ with hlt | hge
    · exact hlt
    · exfalso
      have hadj := hH t₀ (by omega)
      rw [getElem_congr_idx (by omega) ht1_lt (by omega : t₀ + 1 = t₁)] at hadj
      exact hdec.no_t1_t2 _ _ ht0_in ht1_in ht0_t1 ht1_t2 hadj
  refine ⟨t₀, ht0_ltL, ht01_gap, ht0_in, ht0_t1, fun i hi => ?_⟩
  have hs_len : ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length = t₁ - t₀ + 1 :=
    list_take_drop_length (by omega) ht1_lt
  rw [list_take_drop_getElem (by omega) ht1_lt (by omega)]
  have idx_lt : t₀ + i < C.verts.length := by rw [hs_len] at hi; omega
  have idx_lt_t1 : t₀ + i < t₁ := by rw [hs_len] at hi; omega
  have hin : inH (C.verts[t₀ + i]'idx_lt) = true := by
    have := (hswell.h_sub (C.verts[t₀ + i - 1]'(by omega)) (C.verts[t₀ + i - 1 + 1]'(by omega))
      (hH (t₀ + i - 1) (by omega))).2.1
    exact (getElem_congr_idx (by omega) idx_lt (by omega : t₀ + i - 1 + 1 = t₀ + i)) ▸ this
  have hne2 : vtype (C.verts[t₀ + i]'idx_lt) ≠ 2 := hint (t₀ + i) (by omega) idx_lt_t1
  have hne1 : vtype (C.verts[t₀ + i]'idx_lt) ≠ 1 := by
    have hf := ht0_max (t₀ + i) (by omega) (by omega)
    simp only [idx_lt, ↓reduceDIte, decide_eq_false_iff_not] at hf; exact hf
  refine ⟨hin, Fin.ext ?_⟩
  have hfin := (vtype (C.verts[t₀ + i]'idx_lt)).isLt
  have hv1 : (vtype (C.verts[t₀ + i]'idx_lt)).val ≠ 1 := fun h => hne1 (Fin.ext h)
  have hv2 : (vtype (C.verts[t₀ + i]'idx_lt)).val ≠ 2 := fun h => hne2 (Fin.ext h)
  dsimp; omega

private theorem P1_drop_of_t0 {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int}
    (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    (φ : EdgeLabeling G) (M_H M₁ : Int) (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) {t₀ t₁ : Nat} (ht0_pos : 0 < t₀) (ht01 : t₀ < t₁) (ht1_lt : t₁ < C.verts.length)
    (h0_in : inH (C.verts[0]'(by omega)) = true) (h0_t1 : vtype (C.verts[0]'(by omega)) = 1)
    (ht0_in : inH (C.verts[t₀]'(by omega)) = true) (ht0_t1 : vtype (C.verts[t₀]'(by omega)) = 1)
    (h0f : inWPlus (C.verts[0]'(by omega)) = false) (ht0t : inWPlus (C.verts[t₀]'(by omega)) = true)
    (hH : ∀ t (ht : t < t₁), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega))) :
    ∃ s₀, ∃ _ : 1 ≤ s₀, ∃ _ : s₀ ≤ t₀ - 1,
      C.edgeLabel φ s₀ (by omega) < C.edgeLabel φ (s₀ - 1) (by omega) := by
  have ht0_ltL : t₀ < C.verts.length := by omega
  have hs₁ := sliceCycleVPath C 0 t₀ ht0_pos ht0_ltL (fun i _ hi => hH i (by omega))
  have hs₁_len : ((C.verts.drop 0).take (t₀ - 0 + 1)).length = t₀ + 1 :=
    list_take_drop_length (by omega : 0 ≤ t₀) ht0_ltL
  have hs₁_ne : (C.verts.drop 0).take (t₀ - 0 + 1) ≠ [] := by
    intro h0; rw [h0] at hs₁_len; simp at hs₁_len
  have hs₁_hd := list_take_drop_head (L := C.verts) (by omega : 0 ≤ t₀) ht0_ltL hs₁_ne
  have hs₁_lt := list_take_drop_getLast (L := C.verts) (by omega : 0 ≤ t₀) ht0_ltL hs₁_ne
  obtain ⟨j, hj, hcmp⟩ := not_inc_of_split_no_inc hdec hs₁ hs₁_ne
    (by rw [hs₁_hd]; exact h0_in) (by rw [hs₁_lt]; exact ht0_in)
    (by rw [hs₁_hd]; exact h0_t1) (by rw [hs₁_lt]; exact ht0_t1)
    (by rw [hs₁_hd]; exact h0f) (by rw [hs₁_lt]; exact ht0t)
  have hj_t0 : j + 2 ≤ t₀ := by rw [hs₁_len] at hj; omega
  rw [slice_pel_eq C φH (by omega : 0 ≤ t₀) ht0_ltL hj,
      slice_pel_eq C φH (by omega : 0 ≤ t₀) ht0_ltL (by omega)] at hcmp
  simp only [Nat.zero_add] at hcmp
  have hcmp' : φH.val (C.verts[j + 1]'(by omega)) (C.verts[j + 1 + 1]'(by omega)) <
      φH.val (C.verts[j + 1 - 1]'(by omega)) (C.verts[j + 1]'(by omega)) := by
    simpa only [Nat.add_sub_cancel, getElem_congr_idx (by omega) (by omega) (by omega : j + 1 + 1 = j + 2)] using hcmp
  exact ⟨j + 1, by omega, by omega, lift_H_lt_prev ctx C ht1_lt hH (by omega) (by omega) hcmp'⟩

private theorem P1_asc_of_t0 {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int}
    (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    (φ : EdgeLabeling G) (M_H M₁ : Int) (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) {t₀ t₁ : Nat} (ht0_pos : 0 < t₀) (ht01 : t₀ < t₁) (ht1_lt : t₁ < C.verts.length)
    (h0_in : inH (C.verts[0]'(by omega)) = true) (h0_t1 : vtype (C.verts[0]'(by omega)) = 1)
    (ht0_in : inH (C.verts[t₀]'(by omega)) = true) (ht0_t1 : vtype (C.verts[t₀]'(by omega)) = 1)
    (h0t : inWPlus (C.verts[0]'(by omega)) = true) (ht0f : inWPlus (C.verts[t₀]'(by omega)) = false)
    (hH : ∀ t (ht : t < t₁), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega))) :
    ∃ j, ∃ _ : j + 1 < t₀,
      C.edgeLabel φ j (by omega) < C.edgeLabel φ (j + 1) (by omega) := by
  have ht0_ltL : t₀ < C.verts.length := by omega
  have hs₁ := sliceCycleVPath C 0 t₀ ht0_pos ht0_ltL (fun i _ hi => hH i (by omega))
  have hs₁_len : ((C.verts.drop 0).take (t₀ - 0 + 1)).length = t₀ + 1 :=
    list_take_drop_length (by omega : 0 ≤ t₀) ht0_ltL
  have hs₁_ne : (C.verts.drop 0).take (t₀ - 0 + 1) ≠ [] := by
    intro h0; rw [h0] at hs₁_len; simp at hs₁_len
  have hs₁_hd := list_take_drop_head (L := C.verts) (by omega : 0 ≤ t₀) ht0_ltL hs₁_ne
  have hs₁_lt := list_take_drop_getLast (L := C.verts) (by omega : 0 ≤ t₀) ht0_ltL hs₁_ne
  obtain ⟨j, hj, hcmp⟩ := not_dec_of_split_no_inc hdec hs₁ hs₁_ne
    (by rw [hs₁_hd]; exact h0_in) (by rw [hs₁_lt]; exact ht0_in)
    (by rw [hs₁_hd]; exact h0_t1) (by rw [hs₁_lt]; exact ht0_t1)
    (by rw [hs₁_hd]; exact h0t) (by rw [hs₁_lt]; exact ht0f)
  have hj_t0 : j + 1 < t₀ := by rw [hs₁_len] at hj; omega
  rw [slice_pel_eq C φH (by omega : 0 ≤ t₀) ht0_ltL (by omega),
      slice_pel_eq C φH (by omega : 0 ≤ t₀) ht0_ltL hj] at hcmp
  simp only [Nat.zero_add] at hcmp
  rw [getElem_congr_idx (by omega) (by omega) (by omega : j + 1 + 1 = j + 2)] at hcmp
  exact ⟨j, hj_t0, lift_H_lt_next ctx C ht1_lt hH (by omega) hcmp⟩

private theorem min_from_Fp {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int} {φ : EdgeLabeling G} {M_H M₁ : Int}
    (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) {t₁ c : Nat} (ht1_lt : t₁ < C.verts.length) (hc : c + 1 < t₁)
    (hH : ∀ t (ht : t < t₁), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega)))
    (hf_L : isF1Edge inH vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) = true)
    (hp_L : isF1PlusEdge inH inWPlus vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) = true)
    (hc_lt : C.edgeLabel φ c (by omega) < C.edgeLabel φ (c + 1) (by omega)) :
    ∃ r, ∃ hr : r < C.verts.length, r ≤ c ∧ C.IsLocalMin φ r hr := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  obtain ⟨m, hm, hm0, hmc, hm_min, hm_left, hm_right⟩ :=
    cycle_min_on_range C φ 0 c (Nat.zero_le c) (by omega)
  refine ⟨m, hm, hmc, isLocalMin_of_range_min C φ (Nat.zero_le c) (by omega) hm0 hmc hm hm_left hm_right ?_ ?_⟩
  · have hpr : prevIdx C.verts.length 0 = C.verts.length - 1 := rfl
    rw [C.edgeLabel_congr φ (prevIdx_lt hL_pos (by omega)) (by omega) hpr]
    have hle := hm_min c (by omega) (Nat.zero_le c) (Nat.le_refl c)
    have hnx_L : nextIdx C.verts.length (C.verts.length - 1) = 0 := by
      dsimp [nextIdx]; simp only [show ¬ (C.verts.length - 1 + 1 < C.verts.length) by omega, ↓reduceIte]
    have hnx_c : nextIdx C.verts.length c = c + 1 := by
      dsimp [nextIdx]; simp only [show c + 1 < C.verts.length by omega, ↓reduceIte]
    rw [cycle_edgeLabel_eq_of_next C φ (by omega) (by omega) hnx_c] at hle
    rw [cycle_edgeLabel_eq_of_next C φ (by omega) hL_pos hnx_L]
    have hFp := ctx.hFp_bounds _ _ hf_L hp_L
    have hHle := band_H_le_Fp ctx (hH c (by omega))
    omega
  · have hnx_c : nextIdx C.verts.length c = c + 1 := by
      dsimp [nextIdx]; simp only [show c + 1 < C.verts.length by omega, ↓reduceIte]
    rw [C.edgeLabel_congr φ (nextIdx_lt hL_pos) (by omega) hnx_c]
    have hle := hm_min c (by omega) (Nat.zero_le c) (Nat.le_refl c)
    omega

/-- Part (1): `w₁ ∈ W⁻` on `[0 .. t₁]` always gives an interior descent `s₀ ∈ [1 .. t₁ - 1]`. -/
private theorem first_seg_Wm_drop {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} (hswell : IsSwellWithoutC G H inH vtype)
    {φH : EdgeLabeling H} {k : Int} (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    (φ : EdgeLabeling G) (M_H M₁ : Int) (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) {t₁ : Nat} (ht1_ge1 : 1 ≤ t₁) (ht1_lt : t₁ < C.verts.length)
    (h0_in : inH (C.verts[0]'(by omega)) = true) (h0_t1 : vtype (C.verts[0]'(by omega)) = 1)
    (h0f : inWPlus (C.verts[0]'(by omega)) = false)
    (ht1_in : inH (C.verts[t₁]'ht1_lt) = true) (ht1_t2 : vtype (C.verts[t₁]'ht1_lt) = 2)
    (hint : ∀ j (_ : 0 < j) (hj2 : j < t₁), vtype (C.verts[j]'(by omega)) ≠ 2)
    (hH : ∀ t (ht : t < t₁), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega))) :
    ∃ s₀, ∃ _ : 1 ≤ s₀, ∃ _ : s₀ < t₁,
      C.edgeLabel φ s₀ (by omega) < C.edgeLabel φ (s₀ - 1) (by omega) := by
  obtain ⟨t₀, ht0_lt, ht01, ht0_in, ht0_t1, hs₂_int⟩ :=
    split_W_to_V2_t0 (hswell := hswell) hdec C ht1_ge1 ht1_lt h0_in h0_t1 ht1_in ht1_t2 hint hH
  cases hw0 : inWPlus (C.verts[t₀]'ht0_lt)
  · have hs₂ := sliceCycleVPath C t₀ t₁ (by omega) ht1_lt (fun i _ hi => hH i (by omega))
    have hs₂_len : ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length = t₁ - t₀ + 1 :=
      list_take_drop_length (by omega) ht1_lt
    have hs₂_ne : (C.verts.drop t₀).take (t₁ - t₀ + 1) ≠ [] := by
      intro h0; rw [h0] at hs₂_len; simp at hs₂_len
    have hs₂_hd := list_take_drop_head (L := C.verts) (by omega : t₀ ≤ t₁) ht1_lt hs₂_ne
    have hs₂_lt := list_take_drop_getLast (L := C.verts) (by omega : t₀ ≤ t₁) ht1_lt hs₂_ne
    obtain ⟨q, hq, hq_pos, hloc, _⟩ :=
      hdec.decent_12_minus _ hs₂ hs₂_ne (by rw [hs₂_len]; omega)
        (by rw [hs₂_hd]; exact ht0_in) (by rw [hs₂_lt]; exact ht1_in)
        (by rw [hs₂_hd]; exact ht0_t1) (by rw [hs₂_hd]; exact hw0)
        (by rw [hs₂_lt]; exact ht1_t2) hs₂_int
    have hcmp := hloc.1 hq_pos
    rw [slice_pel_eq C φH (by omega) ht1_lt hq,
        slice_pel_eq C φH (by omega) ht1_lt (by omega)] at hcmp
    rw [getElem_congr_idx (by omega) (by omega) (by omega : t₀ + (q - 1) = t₀ + q - 1),
        getElem_congr_idx (by omega) (by omega) (by omega : t₀ + (q - 1) + 1 = t₀ + q)] at hcmp
    have hqt1 : t₀ + q < t₁ := by rw [hs₂_len] at hq; omega
    exact ⟨t₀ + q, by omega, hqt1, lift_H_lt_prev ctx C ht1_lt hH (by omega) (by omega) hcmp⟩
  · have ht0_pos : 0 < t₀ := by
      rcases Nat.eq_zero_or_pos t₀ with h0 | hpos
      · exfalso; rw [getElem_congr_idx ht0_lt (by omega) h0] at hw0; rw [h0f] at hw0; contradiction
      · exact hpos
    obtain ⟨s₀, hs0_1, hs0_le, hlt⟩ :=
      P1_drop_of_t0 hdec φ M_H M₁ ctx C ht0_pos (by omega) ht1_lt h0_in h0_t1 ht0_in ht0_t1 h0f hw0 hH
    exact ⟨s₀, hs0_1, by omega, hlt⟩

/-- Part (2): `w₁ ∈ W⁻` and `edge t₁ ∈ E(G₁)` gives a local min in `[0 .. t₁ - 1]`. -/
private theorem first_seg_Wm_to_G1 {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} (hswell : IsSwellWithoutC G H inH vtype)
    {φH : EdgeLabeling H} {k : Int} (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    (φ : EdgeLabeling G) (M_H M₁ : Int) (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) {t₁ : Nat} (ht1_ge1 : 1 ≤ t₁) (ht1_lt : t₁ < C.verts.length)
    (h0_in : inH (C.verts[0]'(by omega)) = true) (h0_t1 : vtype (C.verts[0]'(by omega)) = 1)
    (h0f : inWPlus (C.verts[0]'(by omega)) = false)
    (ht1_in : inH (C.verts[t₁]'ht1_lt) = true) (ht1_t2 : vtype (C.verts[t₁]'ht1_lt) = 2)
    (hint : ∀ j (_ : 0 < j) (hj2 : j < t₁), vtype (C.verts[j]'(by omega)) ≠ 2)
    (hH : ∀ t (ht : t < t₁), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega)))
    (hG1_a : inG1 inH vtype (C.verts[t₁]'ht1_lt) = true)
    (hG1_b : inG1 inH vtype (C.verts[nextIdx C.verts.length t₁]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true) :
    ∃ r, ∃ hr : r < C.verts.length, r < t₁ ∧ C.IsLocalMin φ r hr := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  obtain ⟨t₀, ht0_lt, ht01, ht0_in, ht0_t1, hs₂_int⟩ :=
    split_W_to_V2_t0 (hswell := hswell) hdec C ht1_ge1 ht1_lt h0_in h0_t1 ht1_in ht1_t2 hint hH
  have hs₂ := sliceCycleVPath C t₀ t₁ (by omega) ht1_lt (fun i _ hi => hH i (by omega))
  have hs₂_len : ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length = t₁ - t₀ + 1 :=
    list_take_drop_length (by omega) ht1_lt
  have hs₂_ne : (C.verts.drop t₀).take (t₁ - t₀ + 1) ≠ [] := by
    intro h0; rw [h0] at hs₂_len; simp at hs₂_len
  have hs₂_hd := list_take_drop_head (L := C.verts) (by omega : t₀ ≤ t₁) ht1_lt hs₂_ne
  have hs₂_lt := list_take_drop_getLast (L := C.verts) (by omega : t₀ ≤ t₁) ht1_lt hs₂_ne
  have lift_p2_loc : ∀ q (hq : q + 1 < ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length),
      0 < q → q + 2 < ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length →
      PathIsLocalMin φH ((C.verts.drop t₀).take (t₁ - t₀ + 1)) q hq →
      C.IsLocalMin φ (t₀ + q) (by rw [hs₂_len] at hq; omega) := by
    intro q hq hqp hqn hloc
    have h1 := hloc.1 hqp
    have h2 := hloc.2 hqn
    rw [slice_pel_eq C φH (by omega) ht1_lt hq, slice_pel_eq C φH (by omega) ht1_lt (by omega)] at h1
    rw [slice_pel_eq C φH (by omega) ht1_lt hq, slice_pel_eq C φH (by omega) ht1_lt hqn] at h2
    rw [getElem_congr_idx (by omega) (by omega) (by omega : t₀ + (q - 1) = t₀ + q - 1),
        getElem_congr_idx (by omega) (by omega) (by omega : t₀ + (q - 1) + 1 = t₀ + q)] at h1
    rw [getElem_congr_idx (by omega) (by omega) (by omega : t₀ + (q + 1) = t₀ + q + 1),
        getElem_congr_idx (by omega) (by omega) (by omega : t₀ + (q + 1) + 1 = t₀ + q + 2)] at h2
    exact lift_H_interior_local_min ctx C ht1_lt hH (by omega) (by rw [hs₂_len] at hqn; omega) h1 h2
  have lift_p2_end : ∀ q (hq : q + 1 < ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length),
      0 < q → t₀ + q = t₁ - 1 →
      pathEdgeLabel φH ((C.verts.drop t₀).take (t₁ - t₀ + 1)) q hq < k →
      PathIsLocalMin φH ((C.verts.drop t₀).take (t₁ - t₀ + 1)) q hq →
      C.IsLocalMin φ (t₁ - 1) (by omega) := by
    intro q hq hqp hq_end hqk hloc
    have h1 := hloc.1 hqp
    rw [slice_pel_eq C φH (by omega) ht1_lt hq, slice_pel_eq C φH (by omega) ht1_lt (by omega)] at h1
    rw [slice_pel_eq C φH (by omega) ht1_lt hq] at hqk
    rw [getElem_congr_idx (by omega) (by omega) hq_end,
        getElem_congr_idx (by omega) ht1_lt (by omega : t₀ + q + 1 = t₁),
        getElem_congr_idx (by omega) (by omega) (by omega : t₀ + (q - 1) = t₁ - 2),
        getElem_congr_idx (by omega) (by omega) (by omega : t₀ + (q - 1) + 1 = t₁ - 1)] at h1
    rw [getElem_congr_idx (by omega) (by omega) hq_end,
        getElem_congr_idx (by omega) ht1_lt (by omega : t₀ + q + 1 = t₁)] at hqk
    exact lift_H_end_G1_local_min ctx C (by omega) ht1_lt hH hqk h1 hG1_a hG1_b
  cases hw0 : inWPlus (C.verts[t₀]'ht0_lt)
  · obtain ⟨q, hq, hq_pos, hloc, himin⟩ :=
      hdec.decent_12_minus _ hs₂ hs₂_ne (by rw [hs₂_len]; omega)
        (by rw [hs₂_hd]; exact ht0_in) (by rw [hs₂_lt]; exact ht1_in)
        (by rw [hs₂_hd]; exact ht0_t1) (by rw [hs₂_hd]; exact hw0)
        (by rw [hs₂_lt]; exact ht1_t2) hs₂_int
    by_cases hqn : q + 2 < ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length
    · exact ⟨t₀ + q, by rw [hs₂_len] at hq; omega, by rw [hs₂_len] at hqn; omega,
        lift_p2_loc q hq hq_pos hqn hloc⟩
    · have hq_end : t₀ + q = t₁ - 1 := by rw [hs₂_len] at hq; omega
      have hqk : pathEdgeLabel φH _ q hq < k := by
        rcases himin with ⟨_, hbad⟩ | hk
        · omega
        · exact hk
      exact ⟨t₁ - 1, by omega, by omega, lift_p2_end q hq hq_pos hq_end hqk hloc⟩
  · have ht0_pos : 0 < t₀ := by
      rcases Nat.eq_zero_or_pos t₀ with h0 | hpos
      · exfalso; rw [getElem_congr_idx ht0_lt (by omega) h0] at hw0; rw [h0f] at hw0; contradiction
      · exact hpos
    obtain ⟨s₀, hs0_1, hs0_le, hs0_lt⟩ :=
      P1_drop_of_t0 hdec φ M_H M₁ ctx C ht0_pos (by omega) ht1_lt h0_in h0_t1 ht0_in ht0_t1 h0f hw0 hH
    have hs₂_ge3 : 3 ≤ ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length := by rw [hs₂_len]; omega
    have hlast_lt : (((C.verts.drop t₀).take (t₁ - t₀ + 1)).length - 2) + 1 <
        ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length := by omega
    have hd12 := hdec.decent_12_plus _ hs₂ hs₂_ne hs₂_ge3
      (by rw [hs₂_hd]; exact ht0_in) (by rw [hs₂_lt]; exact ht1_in)
      (by rw [hs₂_hd]; exact ht0_t1) (by rw [hs₂_hd]; exact hw0)
      (by rw [hs₂_lt]; exact ht1_t2) hs₂_int
    by_cases hlast_k : pathEdgeLabel φH ((C.verts.drop t₀).take (t₁ - t₀ + 1))
        (((C.verts.drop t₀).take (t₁ - t₀ + 1)).length - 2) hlast_lt < k
    · obtain ⟨i₁, i₂, hi₁, hi₂, hne_i, hloc₁, hloc₂⟩ := hd12.2 hlast_k
      have h_pos_choice : ∀ (ib : Nat) (hib : ib + 1 < ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length),
          0 < ib → PathIsLocalMin φH ((C.verts.drop t₀).take (t₁ - t₀ + 1)) ib hib →
          ∃ r, ∃ hr : r < C.verts.length, r < t₁ ∧ C.IsLocalMin φ r hr := by
        intro ib hib hpos hlocb
        by_cases hibn : ib + 2 < ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length
        · have hib_lt : t₀ + ib < C.verts.length := by clear hd12; rw [hs₂_len] at hib; omega
          have hib_t1 : t₀ + ib < t₁ := by clear hd12; rw [hs₂_len] at hibn; omega
          exact ⟨t₀ + ib, hib_lt, hib_t1, lift_p2_loc ib hib hpos hibn hlocb⟩
        · have hib_end : t₀ + ib = t₁ - 1 := by clear hd12; rw [hs₂_len] at hib; omega
          have hib_eq : ib = ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length - 2 := by clear hd12; omega
          have hib_k : pathEdgeLabel φH ((C.verts.drop t₀).take (t₁ - t₀ + 1)) ib hib < k := by
            have heq : pathEdgeLabel φH ((C.verts.drop t₀).take (t₁ - t₀ + 1)) ib hib =
                pathEdgeLabel φH ((C.verts.drop t₀).take (t₁ - t₀ + 1))
                  (((C.verts.drop t₀).take (t₁ - t₀ + 1)).length - 2) hlast_lt := by
              dsimp [pathEdgeLabel]
              congr 1
              · exact getElem_congr_idx (by clear hd12; omega) (by clear hd12; omega) hib_eq
              · exact getElem_congr_idx hib hlast_lt (by clear hd12; omega)
            rw [heq]; exact hlast_k
          exact ⟨t₁ - 1, by clear hd12; omega, by clear hd12; omega, lift_p2_end ib hib hpos hib_end hib_k hlocb⟩
      rcases (by clear hd12; omega : 0 < i₁ ∨ 0 < i₂) with hpos | hpos
      · exact h_pos_choice i₁ hi₁ hpos hloc₁
      · exact h_pos_choice i₂ hi₂ hpos hloc₂
    · obtain ⟨i, hi, hin, hloc⟩ := hd12.1 (by omega)
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · have h0_lt_1 : C.edgeLabel φ t₀ (by clear hd12; omega) < C.edgeLabel φ (t₀ + 1) (by clear hd12; omega) := by
          have hcmp := hloc.2 hin
          rw [slice_pel_eq C φH (by clear hd12; omega) ht1_lt hi, slice_pel_eq C φH (by clear hd12; omega) ht1_lt hin] at hcmp
          rw [getElem_congr_idx (by clear hd12; omega) (by clear hd12; omega) (by omega : t₀ + 0 = t₀),
              getElem_congr_idx (by clear hd12; omega) (by clear hd12; omega) (by omega : t₀ + 0 + 1 = t₀ + 1)] at hcmp
          exact lift_H_lt_next ctx C ht1_lt hH (by clear hd12; rw [hs₂_len] at hin; omega) hcmp
        obtain ⟨m, hm, hms0, hmt0, hm_min, hm_left, hm_right⟩ :=
          cycle_min_on_range C φ s₀ t₀ (by clear hd12; omega) (by clear hd12; omega)
        refine ⟨m, hm, by clear hd12; omega, isLocalMin_of_range_min C φ (by clear hd12; omega) (by clear hd12; omega) hms0 hmt0 hm hm_left hm_right ?_ ?_⟩
        · have hpr : prevIdx C.verts.length s₀ = s₀ - 1 := by
            dsimp [prevIdx]; simp only [show s₀ ≠ 0 by clear hd12; omega, ↓reduceIte]
          rw [C.edgeLabel_congr φ (prevIdx_lt hL_pos (by clear hd12; omega)) (by clear hd12; omega) hpr]
          have hle := hm_min s₀ (by clear hd12; omega) (Nat.le_refl _) (by clear hd12; omega)
          omega
        · have hnx : nextIdx C.verts.length t₀ = t₀ + 1 := by
            dsimp [nextIdx]; simp only [show t₀ + 1 < C.verts.length by clear hd12; omega, ↓reduceIte]
          rw [C.edgeLabel_congr φ (nextIdx_lt hL_pos) (by clear hd12; omega) hnx]
          have hle := hm_min t₀ (by clear hd12; omega) (by clear hd12; omega) (Nat.le_refl _)
          omega
      · have hi_C : t₀ + i < C.verts.length := by clear hd12; rw [hs₂_len] at hi; omega
        have hi_t1 : t₀ + i < t₁ := by clear hd12; rw [hs₂_len] at hin; omega
        exact ⟨t₀ + i, hi_C, hi_t1, lift_p2_loc i hi hi_pos hin hloc⟩

/-- Part (3): `w₁ ∈ W⁺` and `edge (L - 1) ∈ F₁⁺` ALWAYS gives a local min strictly before
    `t₁ - 1` (`r + 1 < t₁`); and if `edge t₁ ∈ E(G₁)`, either 2 local mins in `[0 .. t₁ - 1]` or
    `edge (t₁ - 1) ∈ H⁺`. -/
private theorem first_seg_Wp_to_V2 {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} (hswell : IsSwellWithoutC G H inH vtype)
    {φH : EdgeLabeling H} {k : Int} (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    (φ : EdgeLabeling G) (M_H M₁ : Int) (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) {t₁ : Nat} (ht1_ge1 : 1 ≤ t₁) (ht1_lt : t₁ < C.verts.length)
    (h0_in : inH (C.verts[0]'(by omega)) = true) (h0_t1 : vtype (C.verts[0]'(by omega)) = 1)
    (h0t : inWPlus (C.verts[0]'(by omega)) = true)
    (hf_L : isF1Edge inH vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) = true)
    (hp_L : isF1PlusEdge inH inWPlus vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) = true)
    (ht1_in : inH (C.verts[t₁]'ht1_lt) = true) (ht1_t2 : vtype (C.verts[t₁]'ht1_lt) = 2)
    (hint : ∀ j (_ : 0 < j) (hj2 : j < t₁), vtype (C.verts[j]'(by omega)) ≠ 2)
    (hH : ∀ t (ht : t < t₁), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega))) :
    (∃ r, ∃ hr : r < C.verts.length, r + 1 < t₁ ∧ C.IsLocalMin φ r hr) ∧
    (inG1 inH vtype (C.verts[t₁]'ht1_lt) = true →
     inG1 inH vtype (C.verts[nextIdx C.verts.length t₁]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true →
     (∃ r₁ r₂, ∃ hr₁ : r₁ < C.verts.length, ∃ hr₂ : r₂ < C.verts.length,
        r₁ < t₁ ∧ r₂ < t₁ ∧ r₁ ≠ r₂ ∧ C.IsLocalMin φ r₁ hr₁ ∧ C.IsLocalMin φ r₂ hr₂) ∨
     ¬ (φH.val (C.verts[t₁ - 1]'(by omega)) (C.verts[t₁]'ht1_lt) < k)) := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  obtain ⟨t₀, ht0_lt, ht01, ht0_in, ht0_t1, hs₂_int⟩ :=
    split_W_to_V2_t0 (hswell := hswell) hdec C ht1_ge1 ht1_lt h0_in h0_t1 ht1_in ht1_t2 hint hH
  have hs₂ := sliceCycleVPath C t₀ t₁ (by omega) ht1_lt (fun i _ hi => hH i (by omega))
  have hs₂_len : ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length = t₁ - t₀ + 1 :=
    list_take_drop_length (by omega) ht1_lt
  have hs₂_ne : (C.verts.drop t₀).take (t₁ - t₀ + 1) ≠ [] := by
    intro h0; rw [h0] at hs₂_len; simp at hs₂_len
  have hs₂_hd := list_take_drop_head (L := C.verts) (by omega : t₀ ≤ t₁) ht1_lt hs₂_ne
  have hs₂_lt := list_take_drop_getLast (L := C.verts) (by omega : t₀ ≤ t₁) ht1_lt hs₂_ne
  have lift_p2_loc : ∀ q (hq : q + 1 < ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length),
      0 < q → q + 2 < ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length →
      PathIsLocalMin φH ((C.verts.drop t₀).take (t₁ - t₀ + 1)) q hq →
      C.IsLocalMin φ (t₀ + q) (by rw [hs₂_len] at hq; omega) := by
    intro q hq hqp hqn hloc
    have h1 := hloc.1 hqp
    have h2 := hloc.2 hqn
    rw [slice_pel_eq C φH (by omega) ht1_lt hq, slice_pel_eq C φH (by omega) ht1_lt (by omega)] at h1
    rw [slice_pel_eq C φH (by omega) ht1_lt hq, slice_pel_eq C φH (by omega) ht1_lt hqn] at h2
    rw [getElem_congr_idx (by omega) (by omega) (by omega : t₀ + (q - 1) = t₀ + q - 1),
        getElem_congr_idx (by omega) (by omega) (by omega : t₀ + (q - 1) + 1 = t₀ + q)] at h1
    rw [getElem_congr_idx (by omega) (by omega) (by omega : t₀ + (q + 1) = t₀ + q + 1),
        getElem_congr_idx (by omega) (by omega) (by omega : t₀ + (q + 1) + 1 = t₀ + q + 2)] at h2
    exact lift_H_interior_local_min ctx C ht1_lt hH (by omega) (by rw [hs₂_len] at hqn; omega) h1 h2
  have lift_p2_start_or_int : ∀ q (hq : q + 1 < ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length),
      q + 2 < ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length →
      PathIsLocalMin φH ((C.verts.drop t₀).take (t₁ - t₀ + 1)) q hq →
      ∃ r, ∃ hr : r < C.verts.length, r ≤ t₀ + q ∧ r + 1 < t₁ ∧ C.IsLocalMin φ r hr := by
    intro q hq hqn hloc
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · have h0_lt_1 : C.edgeLabel φ t₀ (by omega) < C.edgeLabel φ (t₀ + 1) (by omega) := by
        have hcmp := hloc.2 hqn
        rw [slice_pel_eq C φH (by omega) ht1_lt hq, slice_pel_eq C φH (by omega) ht1_lt hqn] at hcmp
        rw [getElem_congr_idx (by omega) (by omega) (by omega : t₀ + 0 = t₀),
            getElem_congr_idx (by omega) (by omega) (by omega : t₀ + 0 + 1 = t₀ + 1)] at hcmp
        exact lift_H_lt_next ctx C ht1_lt hH (by rw [hs₂_len] at hqn; omega) hcmp
      obtain ⟨r, hr, hrt0, hrloc⟩ := min_from_Fp ctx C ht1_lt (by rw [hs₂_len] at hqn; omega) hH hf_L hp_L h0_lt_1
      exact ⟨r, hr, by omega, by rw [hs₂_len] at hqn; omega, hrloc⟩
    · exact ⟨t₀ + q, by rw [hs₂_len] at hq; omega, Nat.le_refl _, by rw [hs₂_len] at hqn; omega,
        lift_p2_loc q hq hpos hqn hloc⟩
  have lift_p2_end : ∀ q (hq : q + 1 < ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length),
      0 < q → t₀ + q = t₁ - 1 →
      pathEdgeLabel φH ((C.verts.drop t₀).take (t₁ - t₀ + 1)) q hq < k →
      PathIsLocalMin φH ((C.verts.drop t₀).take (t₁ - t₀ + 1)) q hq →
      inG1 inH vtype (C.verts[t₁]'ht1_lt) = true →
      inG1 inH vtype (C.verts[nextIdx C.verts.length t₁]'(nextIdx_lt hL_pos)) = true →
      C.IsLocalMin φ (t₁ - 1) (by omega) := by
    intro q hq hqp hq_end hqk hloc hG1_a hG1_b
    have h1 := hloc.1 hqp
    rw [slice_pel_eq C φH (by omega) ht1_lt hq, slice_pel_eq C φH (by omega) ht1_lt (by omega)] at h1
    rw [slice_pel_eq C φH (by omega) ht1_lt hq] at hqk
    rw [getElem_congr_idx (by omega) (by omega) hq_end,
        getElem_congr_idx (by omega) ht1_lt (by omega : t₀ + q + 1 = t₁),
        getElem_congr_idx (by omega) (by omega) (by omega : t₀ + (q - 1) = t₁ - 2),
        getElem_congr_idx (by omega) (by omega) (by omega : t₀ + (q - 1) + 1 = t₁ - 1)] at h1
    rw [getElem_congr_idx (by omega) (by omega) hq_end,
        getElem_congr_idx (by omega) ht1_lt (by omega : t₀ + q + 1 = t₁)] at hqk
    exact lift_H_end_G1_local_min ctx C (by omega) ht1_lt hH hqk h1 hG1_a hG1_b
  cases hw0 : inWPlus (C.verts[t₀]'ht0_lt)
  · have ht0_pos : 0 < t₀ := by
      rcases Nat.eq_zero_or_pos t₀ with h0 | hpos
      · exfalso; rw [getElem_congr_idx ht0_lt (by omega) h0] at hw0; rw [h0t] at hw0; contradiction
      · exact hpos
    obtain ⟨j, hj_t0, hj_lt⟩ :=
      P1_asc_of_t0 hdec φ M_H M₁ ctx C ht0_pos (by omega) ht1_lt h0_in h0_t1 ht0_in ht0_t1 h0t hw0 hH
    obtain ⟨r₁, hr₁, hr1_le, hr1_loc⟩ := min_from_Fp ctx C ht1_lt (by omega) hH hf_L hp_L hj_lt
    refine ⟨⟨r₁, hr₁, by omega, hr1_loc⟩, fun hG1_a hG1_b => Or.inl ?_⟩
    obtain ⟨q, hq, hq_pos, hloc, himin⟩ :=
      hdec.decent_12_minus _ hs₂ hs₂_ne (by rw [hs₂_len]; omega)
        (by rw [hs₂_hd]; exact ht0_in) (by rw [hs₂_lt]; exact ht1_in)
        (by rw [hs₂_hd]; exact ht0_t1) (by rw [hs₂_hd]; exact hw0)
        (by rw [hs₂_lt]; exact ht1_t2) hs₂_int
    by_cases hqn : q + 2 < ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length
    · exact ⟨r₁, t₀ + q, hr₁, by rw [hs₂_len] at hq; omega, by omega, by rw [hs₂_len] at hqn; omega,
        by omega, hr1_loc, lift_p2_loc q hq hq_pos hqn hloc⟩
    · have hq_end : t₀ + q = t₁ - 1 := by rw [hs₂_len] at hq; omega
      have hqk : pathEdgeLabel φH _ q hq < k := by
        rcases himin with ⟨_, hbad⟩ | hk
        · omega
        · exact hk
      exact ⟨r₁, t₁ - 1, hr₁, by omega, by omega, by omega, by omega, hr1_loc,
        lift_p2_end q hq hq_pos hq_end hqk hloc hG1_a hG1_b⟩
  · have hs₂_ge3 : 3 ≤ ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length := by rw [hs₂_len]; omega
    have hlast_lt : (((C.verts.drop t₀).take (t₁ - t₀ + 1)).length - 2) + 1 <
        ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length := by omega
    have h_last_eq : pathEdgeLabel φH ((C.verts.drop t₀).take (t₁ - t₀ + 1))
        (((C.verts.drop t₀).take (t₁ - t₀ + 1)).length - 2) hlast_lt =
        φH.val (C.verts[t₁ - 1]'(by omega)) (C.verts[t₁]'ht1_lt) := by
      rw [slice_pel_eq C φH (by omega) ht1_lt hlast_lt]
      have hlen_sub1 : t₀ + (((C.verts.drop t₀).take (t₁ - t₀ + 1)).length - 2) = t₁ - 1 := by
        rw [hs₂_len]; omega
      have hlen_sub2 : t₀ + (((C.verts.drop t₀).take (t₁ - t₀ + 1)).length - 2) + 1 = t₁ := by
        rw [hs₂_len]; omega
      rw [getElem_congr_idx (by omega) (by omega) hlen_sub1,
          getElem_congr_idx (by omega) ht1_lt hlen_sub2]
    have hd12 := hdec.decent_12_plus _ hs₂ hs₂_ne hs₂_ge3
      (by rw [hs₂_hd]; exact ht0_in) (by rw [hs₂_lt]; exact ht1_in)
      (by rw [hs₂_hd]; exact ht0_t1) (by rw [hs₂_hd]; exact hw0)
      (by rw [hs₂_lt]; exact ht1_t2) hs₂_int
    by_cases hlast_k : pathEdgeLabel φH ((C.verts.drop t₀).take (t₁ - t₀ + 1))
        (((C.verts.drop t₀).take (t₁ - t₀ + 1)).length - 2) hlast_lt < k
    · obtain ⟨i₁, i₂, hi₁, hi₂, hne_i, hloc₁, hloc₂⟩ := hd12.2 hlast_k
      suffices hpair : ∀ (ia ib : Nat)
          (hia : ia + 1 < ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length)
          (hib : ib + 1 < ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length),
          ia < ib →
          PathIsLocalMin φH ((C.verts.drop t₀).take (t₁ - t₀ + 1)) ia hia →
          PathIsLocalMin φH ((C.verts.drop t₀).take (t₁ - t₀ + 1)) ib hib →
          (∃ r, ∃ hr : r < C.verts.length, r + 1 < t₁ ∧ C.IsLocalMin φ r hr) ∧
          (inG1 inH vtype (C.verts[t₁]'ht1_lt) = true →
           inG1 inH vtype (C.verts[nextIdx C.verts.length t₁]'(nextIdx_lt hL_pos)) = true →
           (∃ r₁ r₂, ∃ hr₁ : r₁ < C.verts.length, ∃ hr₂ : r₂ < C.verts.length,
              r₁ < t₁ ∧ r₂ < t₁ ∧ r₁ ≠ r₂ ∧ C.IsLocalMin φ r₁ hr₁ ∧ C.IsLocalMin φ r₂ hr₂) ∨
           ¬ (φH.val (C.verts[t₁ - 1]'(by omega)) (C.verts[t₁]'ht1_lt) < k)) by
        rcases (by clear hd12; omega : i₁ < i₂ ∨ i₂ < i₁) with hlt | hlt
        · exact hpair i₁ i₂ hi₁ hi₂ hlt hloc₁ hloc₂
        · exact hpair i₂ i₁ hi₂ hi₁ hlt hloc₂ hloc₁
      intro ia ib hia hib hlt hloca hlocb
      have hia_n : ia + 2 < ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length := by
        clear hd12; rw [hs₂_len] at hib ⊢; omega
      obtain ⟨r₁, hr₁, hr1_le, hr1_t1, hr1_loc⟩ := lift_p2_start_or_int ia hia hia_n hloca
      refine ⟨⟨r₁, hr₁, hr1_t1, hr1_loc⟩, fun hG1_a hG1_b => Or.inl ?_⟩
      have hib_pos : 0 < ib := by clear hd12; omega
      by_cases hibn : ib + 2 < ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length
      · have hib_C : t₀ + ib < C.verts.length := by clear hd12; rw [hs₂_len] at hib; omega
        have hib_t1 : t₀ + ib < t₁ := by clear hd12; rw [hs₂_len] at hibn; omega
        exact ⟨r₁, t₀ + ib, hr₁, hib_C, by clear hd12; omega, hib_t1,
          by clear hd12; omega, hr1_loc, lift_p2_loc ib hib hib_pos hibn hlocb⟩
      · have hib_end : t₀ + ib = t₁ - 1 := by clear hd12; rw [hs₂_len] at hib; omega
        have hib_eq : ib = ((C.verts.drop t₀).take (t₁ - t₀ + 1)).length - 2 := by clear hd12; omega
        have hib_k : pathEdgeLabel φH ((C.verts.drop t₀).take (t₁ - t₀ + 1)) ib hib < k := by
          have heq : pathEdgeLabel φH ((C.verts.drop t₀).take (t₁ - t₀ + 1)) ib hib =
              pathEdgeLabel φH ((C.verts.drop t₀).take (t₁ - t₀ + 1))
                (((C.verts.drop t₀).take (t₁ - t₀ + 1)).length - 2) hlast_lt := by
            dsimp [pathEdgeLabel]
            congr 1
            · exact getElem_congr_idx (by clear hd12; omega) (by clear hd12; omega) hib_eq
            · exact getElem_congr_idx hib hlast_lt (by clear hd12; omega)
          rw [heq]; exact hlast_k
        exact ⟨r₁, t₁ - 1, hr₁, by clear hd12; omega, by clear hd12; omega, by clear hd12; omega,
          by clear hd12; omega, hr1_loc,
          lift_p2_end ib hib hib_pos hib_end hib_k hlocb hG1_a hG1_b⟩
    · obtain ⟨i, hi, hin, hloc⟩ := hd12.1 (by omega)
      obtain ⟨r, hr, _, hrt1, hrloc⟩ := lift_p2_start_or_int i hi hin hloc
      exact ⟨⟨r, hr, hrt1, hrloc⟩, fun _ _ => Or.inr (by rw [← h_last_eq]; exact hlast_k)⟩

private theorem first_seg_V2_to_V2 {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} (hswell : IsSwellWithoutC G H inH vtype)
    {φH : EdgeLabeling H} {k : Int} (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    (φ : EdgeLabeling G) (M_H M₁ : Int) (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) {t₁ : Nat} (ht1_ge1 : 1 ≤ t₁) (ht1_lt : t₁ < C.verts.length)
    (hL_G1 : inG1 inH vtype (C.verts[C.verts.length - 1]'(by omega)) = true ∧
             inG1 inH vtype (C.verts[0]'(by omega)) = true)
    (ht1_in : inH (C.verts[t₁]'ht1_lt) = true) (ht1_t2 : vtype (C.verts[t₁]'ht1_lt) = 2)
    (hint : ∀ j (_ : 0 < j) (hj2 : j < t₁), vtype (C.verts[j]'(by omega)) ≠ 2)
    (hH : ∀ t (ht : t < t₁), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega))) :
    (∃ r, ∃ hr : r < C.verts.length, r + 1 < t₁ ∧ C.IsLocalMin φ r hr) ∧
    (inG1 inH vtype (C.verts[t₁]'ht1_lt) = true →
     inG1 inH vtype (C.verts[nextIdx C.verts.length t₁]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true →
     (∃ r₁ r₂, ∃ hr₁ : r₁ < C.verts.length, ∃ hr₂ : r₂ < C.verts.length,
        r₁ < t₁ ∧ r₂ < t₁ ∧ r₁ ≠ r₂ ∧ C.IsLocalMin φ r₁ hr₁ ∧ C.IsLocalMin φ r₂ hr₂) ∨
     (¬ (φH.val (C.verts[0]'(by omega)) (C.verts[1]'(by omega)) < k) ∧
      ¬ (φH.val (C.verts[t₁ - 1]'(by omega)) (C.verts[t₁]'ht1_lt) < k))) := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  have h0_in : inH (C.verts[0]'(by omega)) = true := (hswell.h_sub _ _ (hH 0 ht1_ge1)).1
  have h0_t2 : vtype (C.verts[0]'(by omega)) = 2 := by
    have hg := hL_G1.2; simp only [inG1, h0_in, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg; exact hg
  have ht1_ne1 : t₁ ≠ 1 := fun heq => hdec.no_t2_t2 _ _ h0_in ht1_in h0_t2 ht1_t2
    (getElem_congr_idx (by omega) ht1_lt (by omega : 0 + 1 = t₁) ▸ hH 0 ht1_ge1)
  have ht1_ne2 : t₁ ≠ 2 := by
    intro heq
    have hx_in : inH (C.verts[1]'(by omega)) = true := (hswell.h_sub _ _ (hH 0 ht1_ge1)).2.1
    have h12 : H.adj (C.verts[1]'(by omega)) (C.verts[t₁]'ht1_lt) :=
      getElem_congr_idx (by omega) ht1_lt (by omega : 1 + 1 = t₁) ▸ hH 1 (by omega)
    have heq02 := hdec.no_t2_t2_dist2 _ _ _ h0_in hx_in ht1_in h0_t2 ht1_t2 (hH 0 ht1_ge1) h12
    have h02 := nodup_getElem_inj C.nodup (by omega) ht1_lt heq02
    omega
  have ht1_ge3 : 3 ≤ t₁ := by omega
  have hs := sliceCycleVPath C 0 t₁ (by omega) ht1_lt (fun i _ hi => hH i (by omega))
  have hs_len : ((C.verts.drop 0).take (t₁ - 0 + 1)).length = t₁ + 1 :=
    list_take_drop_length (by omega : 0 ≤ t₁) ht1_lt
  have hs_ne : (C.verts.drop 0).take (t₁ - 0 + 1) ≠ [] := by intro h0; rw [h0] at hs_len; simp at hs_len
  have hs_hd := list_take_drop_head (L := C.verts) (by omega : 0 ≤ t₁) ht1_lt hs_ne
  have hs_lt := list_take_drop_getLast (L := C.verts) (by omega : 0 ≤ t₁) ht1_lt hs_ne
  have hs_int : ∀ i (hi : 0 < i ∧ i + 1 < ((C.verts.drop 0).take (t₁ - 0 + 1)).length),
      inH (((C.verts.drop 0).take (t₁ - 0 + 1))[i]'(by omega)) = true ∧
      vtype (((C.verts.drop 0).take (t₁ - 0 + 1))[i]'(by omega)) ≠ 2 := by
    intro i hi
    rw [list_take_drop_getElem (by omega : 0 ≤ t₁) ht1_lt (by omega)]
    simp only [Nat.zero_add]
    have idx_lt : i < C.verts.length := by rw [hs_len] at hi; omega
    have hin : inH (C.verts[i]'idx_lt) = true := by
      have := (hswell.h_sub (C.verts[i - 1]'(by omega)) (C.verts[i - 1 + 1]'(by omega))
        (hH (i - 1) (by rw [hs_len] at hi; omega))).2.1
      exact (getElem_congr_idx (by omega) idx_lt (by omega : i - 1 + 1 = i)) ▸ this
    exact ⟨hin, hint i hi.1 (by rw [hs_len] at hi; omega)⟩
  have lift_imin_not_last : ∀ q (hq : q + 1 < ((C.verts.drop 0).take (t₁ - 0 + 1)).length),
      q + 2 < ((C.verts.drop 0).take (t₁ - 0 + 1)).length →
      PathIsImin φH k ((C.verts.drop 0).take (t₁ - 0 + 1)) q hq →
      ∃ hr : q < C.verts.length, C.IsLocalMin φ q hr := by
    intro q hq hqn hqm
    have hq_lt : q < C.verts.length := by rw [hs_len] at hq; omega
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · have hk_neg : φH.val (C.verts[0]'(by omega)) (C.verts[1]'(by omega)) < k := by
        rcases hqm.2 with ⟨hbad, _⟩ | hk
        · omega
        · rw [slice_pel_eq C φH (by omega : 0 ≤ t₁) ht1_lt hq] at hk; exact hk
      have h0_bnds := ctx.hHm_bounds _ _ (hH 0 ht1_ge1) hk_neg
      have hp0 : prevIdx C.verts.length 0 = C.verts.length - 1 := rfl
      have hnx_L : nextIdx C.verts.length (C.verts.length - 1) = 0 := by
        dsimp [nextIdx]; simp only [show ¬ (C.verts.length - 1 + 1 < C.verts.length) by omega, ↓reduceIte]
      have hnx_0 : nextIdx C.verts.length 0 = 1 := by
        dsimp [nextIdx]; simp only [show (0 : Nat) + 1 < C.verts.length by omega, ↓reduceIte]
      refine ⟨hq_lt, ?_, ?_⟩
      · rw [C.edgeLabel_congr φ (prevIdx_lt hL_pos hq_lt) (by omega) hp0,
            cycle_edgeLabel_eq_of_next C φ (by omega) hL_pos hnx_L,
            cycle_edgeLabel_eq_of_next C φ hq_lt (by omega) hnx_0]
        have hG1_L := ctx.hG1_bounds _ _ hL_G1.1 hL_G1.2
        have hlt : φ.val (C.verts[0]'(by omega)) (C.verts[0 + 1]'(by omega)) <
            φ.val (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) := by omega
        exact hlt
      · rw [C.edgeLabel_congr φ (nextIdx_lt hL_pos) (by omega) hnx_0]
        have hcmp := hqm.1.2 hqn
        rw [slice_pel_eq C φH (by omega : 0 ≤ t₁) ht1_lt hq,
            slice_pel_eq C φH (by omega : 0 ≤ t₁) ht1_lt hqn] at hcmp
        simp only [Nat.zero_add] at hcmp
        exact lift_H_lt_next ctx C ht1_lt hH (by rw [hs_len] at hqn; omega) hcmp
    · have h1 := hqm.1.1 hpos
      have h2 := hqm.1.2 hqn
      rw [slice_pel_eq C φH (by omega : 0 ≤ t₁) ht1_lt hq,
          slice_pel_eq C φH (by omega : 0 ≤ t₁) ht1_lt (by omega)] at h1
      rw [slice_pel_eq C φH (by omega : 0 ≤ t₁) ht1_lt hq,
          slice_pel_eq C φH (by omega : 0 ≤ t₁) ht1_lt hqn] at h2
      simp only [Nat.zero_add] at h1 h2
      rw [getElem_congr_idx (by omega) (by omega) (by omega : q - 1 + 1 = q)] at h1
      exact ⟨hq_lt, lift_H_interior_local_min ctx C ht1_lt hH hpos (by rw [hs_len] at hqn; omega) h1 h2⟩
  rcases decent22_ends_or_two hdec hs hs_ne (by rw [hs_len]; omega)
      (by rw [hs_hd]; exact h0_in) (by rw [hs_lt]; exact ht1_in)
      (by rw [hs_hd]; exact h0_t2) (by rw [hs_lt]; exact ht1_t2) hs_int with
    ⟨i, j, hi, hj, hne, himi, himj⟩ | ⟨i, hi_int, himi, hk0, hkL⟩
  · have hex_one : ∃ r, ∃ hr : r < C.verts.length, r + 1 < t₁ ∧ C.IsLocalMin φ r hr := by
      by_cases hi_last : i + 2 < ((C.verts.drop 0).take (t₁ - 0 + 1)).length
      · obtain ⟨hr, hloc⟩ := lift_imin_not_last i hi hi_last himi
        exact ⟨i, hr, by rw [hs_len] at hi_last; omega, hloc⟩
      · have hj_last : j + 2 < ((C.verts.drop 0).take (t₁ - 0 + 1)).length := by rw [hs_len] at hi hj; omega
        obtain ⟨hr, hloc⟩ := lift_imin_not_last j hj hj_last himj
        exact ⟨j, hr, by rw [hs_len] at hj_last; omega, hloc⟩
    refine ⟨hex_one, fun hG1_a hG1_b => Or.inl ?_⟩
    have lift_any : ∀ q (hq : q + 1 < ((C.verts.drop 0).take (t₁ - 0 + 1)).length),
        PathIsImin φH k ((C.verts.drop 0).take (t₁ - 0 + 1)) q hq →
        ∃ hr : q < C.verts.length, C.IsLocalMin φ q hr := by
      intro q hq hqm
      by_cases hqn : q + 2 < ((C.verts.drop 0).take (t₁ - 0 + 1)).length
      · exact lift_imin_not_last q hq hqn hqm
      · have hq_eq : q = t₁ - 1 := by rw [hs_len] at hq; omega
        have hk_neg : φH.val (C.verts[q]'(by omega)) (C.verts[q + 1]'(by omega)) < k := by
          rcases hqm.2 with ⟨_, hbad⟩ | hk
          · omega
          · rw [slice_pel_eq C φH (by omega : 0 ≤ t₁) ht1_lt hq] at hk
            simp only [Nat.zero_add] at hk; exact hk
        have h1 := hqm.1.1 (by omega)
        rw [slice_pel_eq C φH (by omega : 0 ≤ t₁) ht1_lt hq,
            slice_pel_eq C φH (by omega : 0 ≤ t₁) ht1_lt (by omega)] at h1
        simp only [Nat.zero_add] at h1
        rw [getElem_congr_idx (by omega) (by omega) hq_eq,
            getElem_congr_idx (by omega) ht1_lt (by omega : q + 1 = t₁),
            getElem_congr_idx (by omega) (by omega) (by omega : q - 1 = t₁ - 2),
            getElem_congr_idx (by omega) (by omega) (by omega : q - 1 + 1 = t₁ - 1)] at h1
        rw [getElem_congr_idx (by omega) (by omega) hq_eq,
            getElem_congr_idx (by omega) ht1_lt (by omega : q + 1 = t₁)] at hk_neg
        refine ⟨by omega, ?_⟩
        have hm_end := lift_H_end_G1_local_min ctx C (by omega) ht1_lt hH hk_neg h1 hG1_a hG1_b
        dsimp [SimpleCycle.IsLocalMin] at hm_end ⊢
        rw [C.edgeLabel_congr φ (by omega) (by omega) hq_eq,
            C.edgeLabel_congr φ (prevIdx_lt hL_pos (by omega)) (prevIdx_lt hL_pos (by omega))
              (congrArg (prevIdx C.verts.length) hq_eq),
            C.edgeLabel_congr φ (nextIdx_lt hL_pos) (nextIdx_lt hL_pos)
              (congrArg (nextIdx C.verts.length) hq_eq)]
        exact hm_end
    obtain ⟨hri, hloci⟩ := lift_any i hi himi
    obtain ⟨hrj, hlocj⟩ := lift_any j hj himj
    exact ⟨i, j, hri, hrj, by rw [hs_len] at hi; omega, by rw [hs_len] at hj; omega, hne, hloci, hlocj⟩
  · obtain ⟨hri, hloci⟩ := lift_imin_not_last i (by have : i + 2 < ((C.verts.drop 0).take (t₁ - 0 + 1)).length := hi_int.2; omega) hi_int.2 himi
    refine ⟨⟨i, hri, by rw [hs_len] at hi_int; omega, hloci⟩, fun _ _ => Or.inr ⟨?_, ?_⟩⟩
    · have h0_lt : 0 + 1 < ((C.verts.drop 0).take (t₁ - 0 + 1)).length := by rw [hs_len]; omega
      rw [slice_pel_eq C φH (by omega : 0 ≤ t₁) ht1_lt h0_lt] at hk0
      simp only [Nat.zero_add] at hk0; omega
    · have hL_lt : (((C.verts.drop 0).take (t₁ - 0 + 1)).length - 2) + 1 <
          ((C.verts.drop 0).take (t₁ - 0 + 1)).length := by rw [hs_len]; omega
      rw [slice_pel_eq C φH (by omega : 0 ≤ t₁) ht1_lt hL_lt] at hkL
      have hidx1 : 0 + (((C.verts.drop 0).take (t₁ - 0 + 1)).length - 2) = t₁ - 1 := by rw [hs_len]; omega
      have hidx2 : 0 + (((C.verts.drop 0).take (t₁ - 0 + 1)).length - 2) + 1 = t₁ := by rw [hs_len]; omega
      rw [getElem_congr_idx (by omega) (by omega) hidx1,
          getElem_congr_idx (by omega) ht1_lt hidx2] at hkL
      omega

/-! ## Reversed Arc Cycle Helper (`revArcCycle`) -/

private def revArcCycle {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G) (b : Nat)
    (_hb : b < C.verts.length) : SimpleCycle G :=
  let hL_pos : 0 < C.verts.length := Nat.lt_of_lt_of_le (by omega) C.len_ge
  let b_next := (b + 1) % C.verts.length
  (C.rotate b_next (Nat.mod_lt _ hL_pos)).reverse

private theorem revArcCycle_length {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G) (b : Nat)
    (hb : b < C.verts.length) : (revArcCycle C b hb).verts.length = C.verts.length := by
  dsimp [revArcCycle]
  rw [SimpleCycle.reverse_length, C.rotate_length]

private theorem revArcCycle_getElem {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G) (b : Nat)
    (hb : b < C.verts.length) {x : Nat} (hx : x ≤ b) :
    (revArcCycle C b hb).verts[x]'(by rw [revArcCycle_length]; omega) = C.verts[b - x]'(by omega) := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  let b_next := (b + 1) % C.verts.length
  have hb_next : b_next < C.verts.length := Nat.mod_lt _ hL_pos
  let R₀ := C.rotate b_next hb_next
  have hR0_len : R₀.verts.length = C.verts.length := C.rotate_length b_next hb_next
  have hR0_rev_len : R₀.verts.reverse.length = C.verts.length := by rw [List.length_reverse, hR0_len]
  change R₀.verts.reverse[x]'(by rw [hR0_rev_len]; omega) = _
  rw [List.getElem_reverse, C.rotate_getElem b_next hb_next _ (by rw [hR0_len]; omega)]
  have hmod : (b_next + (R₀.verts.length - 1 - x)) % C.verts.length = b - x := by
    rw [hR0_len]; dsimp [b_next]
    by_cases hbl : b + 1 < C.verts.length
    · rw [Nat.mod_eq_of_lt hbl,
          show (b + 1) + (C.verts.length - 1 - x) = C.verts.length + (b - x) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have hmod0 : (b + 1) % C.verts.length = 0 := by
        rw [show b + 1 = C.verts.length by omega, Nat.mod_self]
      rw [hmod0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  exact getElem_congr_idx (Nat.mod_lt _ hL_pos) (by omega) hmod

private theorem revArcCycle_last {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G) (b : Nat)
    (hb : b < C.verts.length) :
    (revArcCycle C b hb).verts[(revArcCycle C b hb).verts.length - 1]'(by rw [revArcCycle_length]; have := C.len_ge; omega) =
      C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge)) := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  let b_next := (b + 1) % C.verts.length
  have hb_next : b_next < C.verts.length := Nat.mod_lt _ hL_pos
  let R₀ := C.rotate b_next hb_next
  have hR0_len : R₀.verts.length = C.verts.length := C.rotate_length b_next hb_next
  have hR0_rev_len : R₀.verts.reverse.length = C.verts.length := by rw [List.length_reverse, hR0_len]
  change R₀.verts.reverse[R₀.verts.reverse.length - 1]'(by rw [hR0_rev_len]; omega) = _
  rw [List.getElem_reverse, C.rotate_getElem b_next hb_next _ (by rw [hR0_len]; omega)]
  have hmod : (b_next + (R₀.verts.length - 1 - (R₀.verts.reverse.length - 1))) % C.verts.length = b_next := by
    rw [hR0_len, hR0_rev_len, show C.verts.length - 1 - (C.verts.length - 1) = 0 by omega,
        Nat.add_zero, Nat.mod_eq_of_lt hb_next]
  have hnx_b : nextIdx C.verts.length b = b_next := by
    dsimp [nextIdx, b_next]
    by_cases hbl : b + 1 < C.verts.length
    · simp only [hbl, ↓reduceIte, Nat.mod_eq_of_lt hbl]
    · simp only [hbl, ↓reduceIte]; rw [show b + 1 = C.verts.length by omega, Nat.mod_self]
  exact getElem_congr_idx (Nat.mod_lt _ hL_pos) (nextIdx_lt hL_pos) (hmod.trans hnx_b.symm)

private theorem revArcCycle_nx_b {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G) (b : Nat)
    (hb : b < C.verts.length) :
    (revArcCycle C b hb).verts[nextIdx (revArcCycle C b hb).verts.length b]'(nextIdx_lt (by rw [revArcCycle_length]; have := C.len_ge; omega)) =
      C.verts[C.verts.length - 1]'(by have := C.len_ge; omega) := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  have hL_rev : (revArcCycle C b hb).verts.length = C.verts.length := revArcCycle_length C b hb
  let b_next := (b + 1) % C.verts.length
  have hb_next : b_next < C.verts.length := Nat.mod_lt _ hL_pos
  let R₀ := C.rotate b_next hb_next
  have hR0_len : R₀.verts.length = C.verts.length := C.rotate_length b_next hb_next
  have hR0_rev_len : R₀.verts.reverse.length = C.verts.length := by rw [List.length_reverse, hR0_len]
  dsimp [nextIdx]
  by_cases hbl : b + 1 < C.verts.length
  · have hbl_rev : b + 1 < (revArcCycle C b hb).verts.length := by rw [hL_rev]; exact hbl
    simp only [hbl_rev, ↓reduceIte]
    change R₀.verts.reverse[b + 1]'(by rw [hR0_rev_len]; omega) = _
    rw [List.getElem_reverse, C.rotate_getElem b_next hb_next _ (by rw [hR0_len]; omega)]
    have hmod : (b_next + (R₀.verts.length - 1 - (b + 1))) % C.verts.length = C.verts.length - 1 := by
      rw [hR0_len]; dsimp [b_next]; rw [Nat.mod_eq_of_lt hbl]
      rw [show (b + 1) + (C.verts.length - 1 - (b + 1)) = C.verts.length - 1 by omega,
          Nat.mod_eq_of_lt (by omega)]
    exact getElem_congr_idx (Nat.mod_lt _ hL_pos) (by omega) hmod
  · have hnbl_rev : ¬ (b + 1 < (revArcCycle C b hb).verts.length) := by rw [hL_rev]; exact hbl
    simp only [hnbl_rev, ↓reduceIte]
    rw [revArcCycle_getElem C b hb (Nat.zero_le _)]
    exact getElem_congr_idx _ _ (by omega)

private theorem revArcCycle_H {n : Nat} {G H : SimpleGraph n} (C : SimpleCycle G) (b : Nat)
    (hb : b < C.verts.length)
    (hH : ∀ t (ht : t < b), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega))) :
    ∀ t (ht : t < b), H.adj ((revArcCycle C b hb).verts[t]'(by rw [revArcCycle_length]; omega))
      ((revArcCycle C b hb).verts[t + 1]'(by rw [revArcCycle_length]; omega)) := by
  intro t ht
  rw [revArcCycle_getElem C b hb (by omega), revArcCycle_getElem C b hb (by omega)]
  have h1 : C.verts[b - (t + 1)]'(by omega) = C.verts[b - 1 - t]'(by omega) := getElem_congr_idx _ _ (by omega)
  have h2 : C.verts[b - t]'(by omega) = C.verts[(b - 1 - t) + 1]'(by omega) := getElem_congr_idx _ _ (by omega)
  rw [h1, h2]
  exact H.symm (hH (b - 1 - t) (by omega))

private theorem revArcCycle_lift {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G) (φ : EdgeLabeling G)
    (b : Nat) (hb : b < C.verts.length) {m : Nat} (hm : m < (revArcCycle C b hb).verts.length)
    (hmb : m < b) (hmloc : (revArcCycle C b hb).IsLocalMin φ m hm) :
    C.IsLocalMin φ (b - 1 - m) (by omega) := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  let b_next := (b + 1) % C.verts.length
  have hb_next : b_next < C.verts.length := Nat.mod_lt _ hL_pos
  let R₀ := C.rotate b_next hb_next
  have hR0_len : R₀.verts.length = C.verts.length := C.rotate_length b_next hb_next
  have hL_rev : (revArcCycle C b hb).verts.length = C.verts.length := revArcCycle_length C b hb
  have hm_R0 : R₀.IsLocalMin φ (revEdgeIdx R₀.verts.length m)
      (revEdgeIdx_lt R₀.len_ge (by rw [hL_rev] at hm; rw [hR0_len]; exact hm)) :=
    (R₀.reverse_isLocalMin φ m hm).mp hmloc
  have hm_C : C.IsLocalMin φ ((b_next + revEdgeIdx R₀.verts.length m) % C.verts.length)
      (Nat.mod_lt _ hL_pos) :=
    (C.rotate_isLocalMin φ b_next hb_next _ _).mp hm_R0
  have hidx_eq : (b_next + revEdgeIdx R₀.verts.length m) % C.verts.length = b - 1 - m := by
    rw [hR0_len]
    have hml : m + 1 < C.verts.length := by omega
    dsimp [revEdgeIdx]; simp only [hml, ↓reduceIte]; dsimp [b_next]
    by_cases hbl : b + 1 < C.verts.length
    · rw [Nat.mod_eq_of_lt hbl,
          show (b + 1) + (C.verts.length - 2 - m) = C.verts.length + (b - 1 - m) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [show b + 1 = C.verts.length by omega, Nat.mod_self, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega)]; omega
  dsimp [SimpleCycle.IsLocalMin] at hm_C ⊢
  rw [C.edgeLabel_congr φ (by omega) (Nat.mod_lt _ hL_pos) hidx_eq.symm,
      C.edgeLabel_congr φ (prevIdx_lt hL_pos (by omega)) (prevIdx_lt hL_pos (Nat.mod_lt _ hL_pos))
        (congrArg (prevIdx C.verts.length) hidx_eq.symm),
      C.edgeLabel_congr φ (nextIdx_lt hL_pos) (nextIdx_lt hL_pos)
        (congrArg (nextIdx C.verts.length) hidx_eq.symm)]
  exact hm_C

/-! ## Modular Arc Lemmas (`arc_partA`, `arc_partA_prime`, `arc_partB`) -/

private theorem arc_first_notFm {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} (hswell : IsSwellWithoutC G H inH vtype)
    {φH : EdgeLabeling H} {k : Int} (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    (φ : EdgeLabeling G) (M_H M₁ : Int) (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) {t₁ : Nat} (ht1_ge1 : 1 ≤ t₁) (ht1_lt : t₁ < C.verts.length)
    (hL_nH : ¬ H.adj (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)))
    (ht1_in : inH (C.verts[t₁]'ht1_lt) = true) (ht1_t2 : vtype (C.verts[t₁]'ht1_lt) = 2)
    (hint : ∀ j (_ : 0 < j) (hj2 : j < t₁), vtype (C.verts[j]'(by omega)) ≠ 2)
    (hH : ∀ t (ht : t < t₁), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega)))
    (hnotFm : ¬ (isF1Edge inH vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) = true ∧
      isF1PlusEdge inH inWPlus vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) = false)) :
    ∃ m₁, ∃ hm₁ : m₁ < C.verts.length, m₁ + 1 < t₁ ∧ C.IsLocalMin φ m₁ hm₁ := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  have h0_in : inH (C.verts[0]'(by omega)) = true := (hswell.h_sub _ _ (hH 0 ht1_ge1)).1
  rcases edge_band_of_not_H ctx (C.close_adj hL_pos) hL_nH with ⟨hf, hp⟩ | ⟨hf, hp⟩ | hg
  · exact absurd ⟨hf, hp⟩ hnotFm
  · obtain ⟨hw1, _, hwp⟩ := F1_endpoint_info inH inWPlus vtype hf h0_in
    have hw0p : inWPlus (C.verts[0]'(by omega)) = true := by rw [hwp, hp]
    exact (first_seg_Wp_to_V2 hswell hdec φ M_H M₁ ctx C ht1_ge1 ht1_lt
      h0_in hw1 hw0p hf hp ht1_in ht1_t2 hint hH).1
  · exact (first_seg_V2_to_V2 hswell hdec φ M_H M₁ ctx C ht1_ge1 ht1_lt
      hg ht1_in ht1_t2 hint hH).1

private theorem arc_Fm_Fp_one {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} (hswell : IsSwellWithoutC G H inH vtype)
    {φH : EdgeLabeling H} {k : Int} (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    (φ : EdgeLabeling G) (M_H M₁ : Int) (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) {b : Nat} (hb1 : 1 ≤ b) (hb : b < C.verts.length)
    (hH : ∀ t (ht : t < b), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega)))
    (hf1 : isF1Edge inH vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) = true)
    (hp1 : isF1PlusEdge inH inWPlus vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) = false)
    (hf2 : isF1Edge inH vtype (C.verts[b]'hb) (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true)
    (hp2 : isF1PlusEdge inH inWPlus vtype (C.verts[b]'hb) (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true) :
    ∃ r, ∃ hr : r < C.verts.length, r < b ∧ C.IsLocalMin φ r hr := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  have h0_in : inH (C.verts[0]'(by omega)) = true := (hswell.h_sub _ _ (hH 0 hb1)).1
  have hb_in : inH (C.verts[b]'hb) = true := by
    have := (hswell.h_sub _ _ (hH (b - 1) (by omega))).2.1
    exact (getElem_congr_idx (by omega) hb (by omega : b - 1 + 1 = b)) ▸ this
  obtain ⟨hw1_t1, _, hwp1⟩ := F1_endpoint_info inH inWPlus vtype hf1 h0_in
  have hf2' : isF1Edge inH vtype (C.verts[nextIdx C.verts.length b]'(nextIdx_lt hL_pos)) (C.verts[b]'hb) = true := by
    rw [isF1Edge_symm']; exact hf2
  obtain ⟨hw2_t1, _, hwp2⟩ := F1_endpoint_info inH inWPlus vtype hf2' hb_in
  have h0f : inWPlus (C.verts[0]'(by omega)) = false := by rw [hwp1, hp1]
  have hbt : inWPlus (C.verts[b]'hb) = true := by rw [hwp2, isF1PlusEdge_symm, hp2]
  have hs := sliceCycleVPath C 0 b (by omega) hb (fun i _ hi => hH i hi)
  have hs_len : ((C.verts.drop 0).take (b - 0 + 1)).length = b + 1 :=
    list_take_drop_length (by omega : 0 ≤ b) hb
  have hs_ne : (C.verts.drop 0).take (b - 0 + 1) ≠ [] := by intro h0; rw [h0] at hs_len; simp at hs_len
  have hs_hd := list_take_drop_head (L := C.verts) (by omega : 0 ≤ b) hb hs_ne
  have hs_lt := list_take_drop_getLast (L := C.verts) (by omega : 0 ≤ b) hb hs_ne
  obtain ⟨j, hj, hcmp⟩ := not_inc_of_split_no_inc hdec hs hs_ne
    (by rw [hs_hd]; exact h0_in) (by rw [hs_lt]; exact hb_in)
    (by rw [hs_hd]; exact hw1_t1) (by rw [hs_lt]; exact hw2_t1)
    (by rw [hs_hd]; exact h0f) (by rw [hs_lt]; exact hbt)
  have hj_b : j + 2 ≤ b := by rw [hs_len] at hj; omega
  rw [slice_pel_eq C φH (by omega : 0 ≤ b) hb hj, slice_pel_eq C φH (by omega : 0 ≤ b) hb (by omega)] at hcmp
  simp only [Nat.zero_add] at hcmp
  rw [getElem_congr_idx (by omega) (by omega) (by omega : j + 1 + 1 = j + 2)] at hcmp
  have h_desc : C.edgeLabel φ (j + 1) (by omega) < C.edgeLabel φ j (by omega) := by
    have hnx_j : nextIdx C.verts.length j = j + 1 := by
      dsimp [nextIdx]; simp only [show j + 1 < C.verts.length by omega, ↓reduceIte]
    have hnx_j1 : nextIdx C.verts.length (j + 1) = j + 2 := by
      dsimp [nextIdx]; simp only [show j + 1 + 1 < C.verts.length by omega, ↓reduceIte]
    rw [cycle_edgeLabel_eq_of_next C φ (by omega) (by omega) hnx_j1,
        cycle_edgeLabel_eq_of_next C φ (by omega) (by omega) hnx_j]
    exact (ctx.hH_order _ _ _ _ (hH (j + 1) (by omega)) (hH j (by omega))).mp hcmp
  obtain ⟨m, hm, hmj1, hmb1, hm_min, hm_left, hm_right⟩ :=
    cycle_min_on_range C φ (j + 1) (b - 1) (by omega) (by omega)
  refine ⟨m, hm, by omega, isLocalMin_of_range_min C φ (by omega) (by omega) hmj1 hmb1 hm hm_left hm_right ?_ ?_⟩
  · have hpr : prevIdx C.verts.length (j + 1) = j := by
      simp only [prevIdx, show j + 1 ≠ 0 by omega, ↓reduceIte]; rfl
    rw [C.edgeLabel_congr φ (prevIdx_lt hL_pos (by omega)) (by omega) hpr]
    have hle := hm_min (j + 1) (by omega) (Nat.le_refl _) (by omega)
    omega
  · have hnx_b1 : nextIdx C.verts.length (b - 1) = b := by
      dsimp [nextIdx]; simp only [show b - 1 + 1 < C.verts.length by omega, ↓reduceIte]; omega
    rw [C.edgeLabel_congr φ (nextIdx_lt hL_pos) hb hnx_b1]
    have hle := hm_min (b - 1) (by omega) (by omega) (Nat.le_refl _)
    rw [cycle_edgeLabel_eq_of_next C φ (by omega) hb hnx_b1] at hle
    dsimp [SimpleCycle.edgeLabel] at hle ⊢
    have hFp := ctx.hFp_bounds _ _ hf2 hp2
    have hadj_b1 : H.adj (C.verts[b - 1]'(by omega)) (C.verts[b]'hb) :=
      getElem_congr_idx (by omega) hb (by omega : b - 1 + 1 = b) ▸ hH (b - 1) (by omega)
    have hHle := band_H_le_Fp ctx hadj_b1
    omega

private theorem arc_Fp_Fp_one {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int}
    (φ : EdgeLabeling G) (M_H M₁ : Int) (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) {b : Nat} (hb1 : 1 ≤ b) (hb : b < C.verts.length)
    (hH : ∀ t (ht : t < b), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega)))
    (hf1 : isF1Edge inH vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) = true)
    (hp1 : isF1PlusEdge inH inWPlus vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) = true)
    (hf2 : isF1Edge inH vtype (C.verts[b]'hb) (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true)
    (hp2 : isF1PlusEdge inH inWPlus vtype (C.verts[b]'hb) (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true) :
    ∃ r, ∃ hr : r < C.verts.length, r < b ∧ C.IsLocalMin φ r hr := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  obtain ⟨m, hm, hm0, hmb1, hm_min, hm_left, hm_right⟩ :=
    cycle_min_on_range C φ 0 (b - 1) (by omega) (by omega)
  have hadj_b1 : H.adj (C.verts[b - 1]'(by omega)) (C.verts[b]'hb) :=
    getElem_congr_idx (by omega) hb (by omega : b - 1 + 1 = b) ▸ hH (b - 1) (by omega)
  have hHle := band_H_le_Fp ctx hadj_b1
  have hnx_b1 : nextIdx C.verts.length (b - 1) = b := by
    dsimp [nextIdx]; simp only [show b - 1 + 1 < C.verts.length by omega, ↓reduceIte]; omega
  have hle := hm_min (b - 1) (by omega) (by omega) (Nat.le_refl _)
  rw [cycle_edgeLabel_eq_of_next C φ (by omega) hb hnx_b1] at hle
  refine ⟨m, hm, by omega, isLocalMin_of_range_min C φ (by omega) (by omega) hm0 hmb1 hm hm_left hm_right ?_ ?_⟩
  · have hpr : prevIdx C.verts.length 0 = C.verts.length - 1 := rfl
    rw [C.edgeLabel_congr φ (prevIdx_lt hL_pos (by omega)) (by omega) hpr]
    have hnx_L : nextIdx C.verts.length (C.verts.length - 1) = 0 := by
      dsimp [nextIdx]; simp only [show ¬ (C.verts.length - 1 + 1 < C.verts.length) by omega, ↓reduceIte]
    rw [cycle_edgeLabel_eq_of_next C φ (by omega) hL_pos hnx_L]
    have hFp1 := ctx.hFp_bounds _ _ hf1 hp1
    omega
  · rw [C.edgeLabel_congr φ (nextIdx_lt hL_pos) hb hnx_b1]
    dsimp [SimpleCycle.edgeLabel] at hle ⊢
    have hFp2 := ctx.hFp_bounds _ _ hf2 hp2
    omega

private theorem arc_partA {n : Nat} (G H : SimpleGraph n) (inH inWPlus : Fin n → Bool)
    (vtype : Fin n → Fin 3) (hswell : IsSwellWithoutC G H inH vtype)
    (φH : EdgeLabeling H) (k : Int) (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    (φ : EdgeLabeling G) (M_H M₁ : Int) (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) (b : Nat) (hb1 : 1 ≤ b) (hb : b < C.verts.length)
    (hL_nH : ¬ H.adj (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)))
    (hH : ∀ t (ht : t < b), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega)))
    (hb_nH : ¬ H.adj (C.verts[b]'hb) (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge)))) :
    (∃ r, ∃ hr : r < C.verts.length, r < b ∧ C.IsLocalMin φ r hr) ∨
    (isF1Edge inH vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) = true ∧
     isF1PlusEdge inH inWPlus vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) = false ∧
     isF1Edge inH vtype (C.verts[b]'hb) (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true ∧
     isF1PlusEdge inH inWPlus vtype (C.verts[b]'hb) (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = false ∧
     ∀ j (_ : 0 < j) (hj2 : j < b), vtype (C.verts[j]'(by omega)) ≠ 2) := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  have h0_in : inH (C.verts[0]'(by omega)) = true := (hswell.h_sub _ _ (hH 0 hb1)).1
  have hb_in : inH (C.verts[b]'hb) = true := by
    have := (hswell.h_sub _ _ (hH (b - 1) (by omega))).2.1
    exact (getElem_congr_idx (by omega) hb (by omega : b - 1 + 1 = b)) ▸ this
  let C_rev := revArcCycle C b hb
  have hL_rev : C_rev.verts.length = C.verts.length := revArcCycle_length C b hb
  have hC_rev_pos : 0 < C_rev.verts.length := by rw [hL_rev]; exact hL_pos
  have hrev0_in : inH (C_rev.verts[0]'hC_rev_pos) = true := by
    rw [revArcCycle_getElem C b hb (Nat.zero_le _), getElem_congr_idx (by omega) hb (by omega : b - 0 = b)]; exact hb_in
  have hrev_last_adj : G.adj (C_rev.verts[C_rev.verts.length - 1]'(by omega)) (C_rev.verts[0]'hC_rev_pos) :=
    C_rev.close_adj hC_rev_pos
  have hrev_last_nH : ¬ H.adj (C_rev.verts[C_rev.verts.length - 1]'(by omega)) (C_rev.verts[0]'hC_rev_pos) := by
    rw [revArcCycle_last C b hb, revArcCycle_getElem C b hb (Nat.zero_le _),
        getElem_congr_idx (by omega) hb (by omega : b - 0 = b)]
    exact fun h => hb_nH (H.symm h)
  have hC_rev_H := revArcCycle_H C b hb hH
  by_cases hex_t2 : ∃ j, ∃ hj : j < C.verts.length, 0 < j ∧ j < b ∧ vtype (C.verts[j]'hj) = 2
  · left
    obtain ⟨j₀, hj₀_lt, hj₀_pos, hj₀_b, hj₀_t2⟩ := hex_t2
    obtain ⟨t₁, ht1_ge1, ht1_le_j, ht1_p, ht1_min⟩ :=
      first_idx (fun t => if ht : t < C.verts.length then decide (vtype (C.verts[t]'ht) = 2) else false)
        1 j₀ hj₀_pos (by simp [hj₀_lt, hj₀_t2])
    have ht1_lt : t₁ < C.verts.length := by omega
    have ht1_t2 : vtype (C.verts[t₁]'ht1_lt) = 2 := by
      simp only [ht1_lt, ↓reduceDIte, decide_eq_true_eq] at ht1_p; exact ht1_p
    have ht1_in : inH (C.verts[t₁]'ht1_lt) = true := by
      have := (hswell.h_sub (C.verts[t₁ - 1]'(by omega)) (C.verts[t₁ - 1 + 1]'(by omega)) (hH (t₁ - 1) (by omega))).2.1
      exact (getElem_congr_idx (by omega) ht1_lt (by omega : t₁ - 1 + 1 = t₁)) ▸ this
    have ht1_hint : ∀ j (hj1 : 0 < j) (hj2 : j < t₁), vtype (C.verts[j]'(by omega)) ≠ 2 := by
      intro j hj1 hj2
      have hf := ht1_min j hj1 hj2
      simp only [show j < C.verts.length by omega, ↓reduceDIte, decide_eq_false_iff_not] at hf; exact hf
    obtain ⟨t_last, htlast_ge, htlast_le, htlast_p, htlast_max⟩ :=
      last_idx (fun t => if ht : t < C.verts.length then decide (vtype (C.verts[t]'ht) = 2) else false)
        t₁ (b - 1) (by omega) (by simp [ht1_lt, ht1_t2])
    have htlast_lt : t_last < C.verts.length := by omega
    have htlast_t2 : vtype (C.verts[t_last]'htlast_lt) = 2 := by
      simp only [htlast_lt, ↓reduceDIte, decide_eq_true_eq] at htlast_p; exact htlast_p
    have htlast_in : inH (C.verts[t_last]'htlast_lt) = true := by
      have := (hswell.h_sub (C.verts[t_last - 1]'(by omega)) (C.verts[t_last - 1 + 1]'(by omega)) (hH (t_last - 1) (by omega))).2.1
      exact (getElem_congr_idx (by omega) htlast_lt (by omega : t_last - 1 + 1 = t_last)) ▸ this
    let t_rev := b - t_last
    have htrev_ge1 : 1 ≤ t_rev := by omega
    have htrev_lt : t_rev < C_rev.verts.length := by rw [hL_rev]; omega
    have htrev_t2 : vtype (C_rev.verts[t_rev]'htrev_lt) = 2 := by
      rw [revArcCycle_getElem C b hb (by omega)]
      exact getElem_congr_idx (by omega) htlast_lt (by omega : b - (b - t_last) = t_last) ▸ htlast_t2
    have htrev_in : inH (C_rev.verts[t_rev]'htrev_lt) = true := by
      rw [revArcCycle_getElem C b hb (by omega)]
      exact getElem_congr_idx (by omega) htlast_lt (by omega : b - (b - t_last) = t_last) ▸ htlast_in
    have htrev_hint : ∀ j (hj1 : 0 < j) (hj2 : j < t_rev), vtype (C_rev.verts[j]'(by omega)) ≠ 2 := by
      intro j hj1 hj2
      rw [revArcCycle_getElem C b hb (by omega)]
      have hf := htlast_max (b - j) (by omega) (by omega)
      simp only [show b - j < C.verts.length by omega, ↓reduceDIte, decide_eq_false_iff_not] at hf; exact hf
    by_cases hprev_Fm : isF1Edge inH vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) = true ∧
        isF1PlusEdge inH inWPlus vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) = false
    · by_cases hnext_Fm : isF1Edge inH vtype (C.verts[b]'hb) (C.verts[nextIdx C.verts.length b]'(nextIdx_lt hL_pos)) = true ∧
          isF1PlusEdge inH inWPlus vtype (C.verts[b]'hb) (C.verts[nextIdx C.verts.length b]'(nextIdx_lt hL_pos)) = false
      · obtain ⟨hw0_t1, _, hwp0⟩ := F1_endpoint_info inH inWPlus vtype hprev_Fm.1 h0_in
        have h0f : inWPlus (C.verts[0]'(by omega)) = false := by rw [hwp0, hprev_Fm.2]
        obtain ⟨s₀, hs0_1, hs0_t1, hs0_lt⟩ := first_seg_Wm_drop hswell hdec φ M_H M₁ ctx
          C ht1_ge1 ht1_lt h0_in hw0_t1 h0f ht1_in ht1_t2 ht1_hint (fun t ht => hH t (by omega))
        have hrev_Fm1 : isF1Edge inH vtype (C_rev.verts[C_rev.verts.length - 1]'(by omega)) (C_rev.verts[0]'hC_rev_pos) = true := by
          rw [revArcCycle_last C b hb, revArcCycle_getElem C b hb (Nat.zero_le _),
              getElem_congr_idx (by omega) hb (by omega : b - 0 = b), isF1Edge_symm']; exact hnext_Fm.1
        have hrev_Fm2 : isF1PlusEdge inH inWPlus vtype (C_rev.verts[C_rev.verts.length - 1]'(by omega)) (C_rev.verts[0]'hC_rev_pos) = false := by
          rw [revArcCycle_last C b hb, revArcCycle_getElem C b hb (Nat.zero_le _),
              getElem_congr_idx (by omega) hb (by omega : b - 0 = b), isF1PlusEdge_symm]; exact hnext_Fm.2
        obtain ⟨hwb_t1, _, hwpb⟩ := F1_endpoint_info inH inWPlus vtype hrev_Fm1 hrev0_in
        have hrev0f : inWPlus (C_rev.verts[0]'hC_rev_pos) = false := by rw [hwpb, hrev_Fm2]
        obtain ⟨s_rev, hsrev_1, hsrev_lt, hsrev_cmp⟩ := first_seg_Wm_drop hswell hdec φ M_H M₁ ctx
          C_rev htrev_ge1 htrev_lt hrev0_in hwb_t1 hrev0f htrev_in htrev_t2 htrev_hint (fun t ht => hC_rev_H t (by omega))
        let t_R := b - 1 - s_rev
        have htR_ge : t_last ≤ t_R := by omega
        have htR_le : t_R + 1 < b := by omega
        have hs0_le_tR : s₀ ≤ t_R := by omega
        have htR_lt : C.edgeLabel φ t_R (by omega) < C.edgeLabel φ (t_R + 1) (by omega) := by
          have h1 : C_rev.edgeLabel φ s_rev (by rw [hL_rev]; omega) = C.edgeLabel φ t_R (by omega) := by
            have hnx_sr : nextIdx C_rev.verts.length s_rev = s_rev + 1 := by
              dsimp [nextIdx]; simp only [show s_rev + 1 < C_rev.verts.length by rw [hL_rev]; omega, ↓reduceIte]
            have hnx_tR : nextIdx C.verts.length t_R = t_R + 1 := by
              dsimp [nextIdx]; simp only [show t_R + 1 < C.verts.length by omega, ↓reduceIte]
            rw [cycle_edgeLabel_eq_of_next C_rev φ (by rw [hL_rev]; omega) (by rw [hL_rev]; omega) hnx_sr,
                cycle_edgeLabel_eq_of_next C φ (by omega) (by omega) hnx_tR,
                revArcCycle_getElem C b hb (by omega), revArcCycle_getElem C b hb (by omega), φ.symm]
            congr 1
            · exact getElem_congr_idx (by omega) (by omega) (by omega : b - (s_rev + 1) = t_R)
            · exact getElem_congr_idx (by omega) (by omega) (by omega : b - s_rev = t_R + 1)
          have h2 : C_rev.edgeLabel φ (s_rev - 1) (by rw [hL_rev]; omega) = C.edgeLabel φ (t_R + 1) (by omega) := by
            have hnx_sr : nextIdx C_rev.verts.length (s_rev - 1) = s_rev := by
              dsimp [nextIdx]; simp only [show s_rev - 1 + 1 < C_rev.verts.length by rw [hL_rev]; omega, ↓reduceIte]; omega
            have hnx_tR1 : nextIdx C.verts.length (t_R + 1) = t_R + 2 := by
              dsimp [nextIdx]; simp only [show t_R + 1 + 1 < C.verts.length by omega, ↓reduceIte]
            rw [cycle_edgeLabel_eq_of_next C_rev φ (by rw [hL_rev]; omega) (by rw [hL_rev]; omega) hnx_sr,
                cycle_edgeLabel_eq_of_next C φ (by omega) (by omega) hnx_tR1,
                revArcCycle_getElem C b hb (by omega), revArcCycle_getElem C b hb (by omega), φ.symm]
            congr 1
            · exact getElem_congr_idx (by omega) (by omega) (by omega : b - s_rev = t_R + 1)
            · exact getElem_congr_idx (by omega) (by omega) (by omega : b - (s_rev - 1) = t_R + 1 + 1)
          rw [← h1, ← h2]; exact hsrev_cmp
        obtain ⟨m, hm, hms0, hmtR, hm_min, hm_left, hm_right⟩ :=
          cycle_min_on_range C φ s₀ t_R hs0_le_tR (by omega)
        refine ⟨m, hm, by omega, isLocalMin_of_range_min C φ hs0_le_tR (by omega) hms0 hmtR hm hm_left hm_right ?_ ?_⟩
        · have hpr : prevIdx C.verts.length s₀ = s₀ - 1 := by
            dsimp [prevIdx]; simp only [show s₀ ≠ 0 by omega, ↓reduceIte]
          rw [C.edgeLabel_congr φ (prevIdx_lt hL_pos (by omega)) (by omega) hpr]
          have hle := hm_min s₀ (by omega) (Nat.le_refl _) hs0_le_tR
          omega
        · have hnx : nextIdx C.verts.length t_R = t_R + 1 := by
            dsimp [nextIdx]; simp only [show t_R + 1 < C.verts.length by omega, ↓reduceIte]
          rw [C.edgeLabel_congr φ (nextIdx_lt hL_pos) (by omega) hnx]
          have hle := hm_min t_R (by omega) hs0_le_tR (Nat.le_refl _)
          omega
      · have hnotFm_rev : ¬ (isF1Edge inH vtype (C_rev.verts[C_rev.verts.length - 1]'(by omega)) (C_rev.verts[0]'hC_rev_pos) = true ∧
            isF1PlusEdge inH inWPlus vtype (C_rev.verts[C_rev.verts.length - 1]'(by omega)) (C_rev.verts[0]'hC_rev_pos) = false) := by
          rw [revArcCycle_last C b hb, revArcCycle_getElem C b hb (Nat.zero_le _),
              getElem_congr_idx (by omega) hb (by omega : b - 0 = b), isF1Edge_symm', isF1PlusEdge_symm]
          exact hnext_Fm
        obtain ⟨m_rev, hm_rev, hm_rev_lt, hm_rev_loc⟩ := arc_first_notFm hswell hdec φ M_H M₁ ctx
          C_rev htrev_ge1 htrev_lt hrev_last_nH htrev_in htrev_t2 htrev_hint (fun t ht => hC_rev_H t (by omega)) hnotFm_rev
        exact ⟨b - 1 - m_rev, by omega, by omega, revArcCycle_lift C φ b hb hm_rev (by omega) hm_rev_loc⟩
    · obtain ⟨m₁, hm₁, hm1_lt, hm1_loc⟩ := arc_first_notFm hswell hdec φ M_H M₁ ctx
        C ht1_ge1 ht1_lt hL_nH ht1_in ht1_t2 ht1_hint (fun t ht => hH t (by omega)) hprev_Fm
      exact ⟨m₁, hm₁, by omega, hm1_loc⟩
  · -- `q = 1`: NO internal `V₂` vertex in `1 .. b - 1`
    have h_no_int_t2 : ∀ j (hj1 : 0 < j) (hj2 : j < b), vtype (C.verts[j]'(by omega)) ≠ 2 :=
      fun j hj1 hj2 ht2 => hex_t2 ⟨j, by omega, hj1, hj2, ht2⟩
    rcases edge_band_of_not_H ctx (C.close_adj hL_pos) hL_nH with ⟨hf1, hp1⟩ | ⟨hf1, hp1⟩ | hg1 <;>
      rcases edge_band_of_not_H ctx (C.edge_adj b hb) hb_nH with ⟨hf2, hp2⟩ | ⟨hf2, hp2⟩ | hg2
    · exact Or.inr ⟨hf1, hp1, hf2, hp2, h_no_int_t2⟩
    · exact Or.inl (arc_Fm_Fp_one hswell hdec φ M_H M₁ ctx C hb1 hb hH hf1 hp1 hf2 hp2)
    · obtain ⟨hw1_t1, _, hwp1⟩ := F1_endpoint_info inH inWPlus vtype hf1 h0_in
      have h0f : inWPlus (C.verts[0]'(by omega)) = false := by rw [hwp1, hp1]
      have hb_t2 : vtype (C.verts[b]'hb) = 2 := by
        have hg := hg2.1; simp only [inG1, hb_in, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg; exact hg
      exact Or.inl (first_seg_Wm_to_G1 hswell hdec φ M_H M₁ ctx C hb1 hb h0_in hw1_t1 h0f hb_in hb_t2
        h_no_int_t2 hH hg2.1 hg2.2)
    · -- `(F₁⁺, F₁⁻)` via `C_rev`
      have hf2_rev : isF1Edge inH vtype (C_rev.verts[C_rev.verts.length - 1]'(by omega)) (C_rev.verts[0]'hC_rev_pos) = true := by
        rw [revArcCycle_last C b hb, revArcCycle_getElem C b hb (Nat.zero_le _),
            getElem_congr_idx (by omega) hb (by omega : b - 0 = b), isF1Edge_symm']; exact hf2
      have hp2_rev : isF1PlusEdge inH inWPlus vtype (C_rev.verts[C_rev.verts.length - 1]'(by omega)) (C_rev.verts[0]'hC_rev_pos) = false := by
        rw [revArcCycle_last C b hb, revArcCycle_getElem C b hb (Nat.zero_le _),
            getElem_congr_idx (by omega) hb (by omega : b - 0 = b), isF1PlusEdge_symm]; exact hp2
      have hf1_rev : isF1Edge inH vtype (C_rev.verts[b]'(by rw [hL_rev]; exact hb))
          (C_rev.verts[nextIdx C_rev.verts.length b]'(nextIdx_lt hC_rev_pos)) = true := by
        rw [revArcCycle_getElem C b hb (Nat.le_refl _), getElem_congr_idx (by omega) (by omega) (by omega : b - b = 0),
            revArcCycle_nx_b C b hb, isF1Edge_symm']; exact hf1
      have hp1_rev : isF1PlusEdge inH inWPlus vtype (C_rev.verts[b]'(by rw [hL_rev]; exact hb))
          (C_rev.verts[nextIdx C_rev.verts.length b]'(nextIdx_lt hC_rev_pos)) = true := by
        rw [revArcCycle_getElem C b hb (Nat.le_refl _), getElem_congr_idx (by omega) (by omega) (by omega : b - b = 0),
            revArcCycle_nx_b C b hb, isF1PlusEdge_symm]; exact hp1
      obtain ⟨m_rev, hm_rev, hm_b, hmloc_rev⟩ := arc_Fm_Fp_one hswell hdec φ M_H M₁ ctx
        C_rev (by exact hb1) (by rw [hL_rev]; exact hb) hC_rev_H hf2_rev hp2_rev hf1_rev hp1_rev
      exact Or.inl ⟨b - 1 - m_rev, by omega, by omega, revArcCycle_lift C φ b hb hm_rev hm_b hmloc_rev⟩
    · exact Or.inl (arc_Fp_Fp_one φ M_H M₁ ctx C hb1 hb hH hf1 hp1 hf2 hp2)
    · obtain ⟨hw1_t1, _, hwp1⟩ := F1_endpoint_info inH inWPlus vtype hf1 h0_in
      have h0t : inWPlus (C.verts[0]'(by omega)) = true := by rw [hwp1, hp1]
      have hb_t2 : vtype (C.verts[b]'hb) = 2 := by
        have hg := hg2.1; simp only [inG1, hb_in, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg; exact hg
      obtain ⟨r, hr, hrt1, hrloc⟩ := (first_seg_Wp_to_V2 hswell hdec φ M_H M₁ ctx C hb1 hb
        h0_in hw1_t1 h0t hf1 hp1 hb_in hb_t2 h_no_int_t2 hH).1
      exact Or.inl ⟨r, hr, by omega, hrloc⟩
    · -- `(E(G₁), F₁⁻)` via `C_rev`
      have hf2_rev : isF1Edge inH vtype (C_rev.verts[C_rev.verts.length - 1]'(by omega)) (C_rev.verts[0]'hC_rev_pos) = true := by
        rw [revArcCycle_last C b hb, revArcCycle_getElem C b hb (Nat.zero_le _),
            getElem_congr_idx (by omega) hb (by omega : b - 0 = b), isF1Edge_symm']; exact hf2
      have hp2_rev : isF1PlusEdge inH inWPlus vtype (C_rev.verts[C_rev.verts.length - 1]'(by omega)) (C_rev.verts[0]'hC_rev_pos) = false := by
        rw [revArcCycle_last C b hb, revArcCycle_getElem C b hb (Nat.zero_le _),
            getElem_congr_idx (by omega) hb (by omega : b - 0 = b), isF1PlusEdge_symm]; exact hp2
      obtain ⟨hw1_t1, _, hwp1⟩ := F1_endpoint_info inH inWPlus vtype hf2_rev hrev0_in
      have hrev0f : inWPlus (C_rev.verts[0]'hC_rev_pos) = false := by rw [hwp1, hp2_rev]
      have hrevb_in : inH (C_rev.verts[b]'(by rw [hL_rev]; exact hb)) = true := by
        rw [revArcCycle_getElem C b hb (Nat.le_refl _), getElem_congr_idx (by omega) (by omega) (by omega : b - b = 0)]; exact h0_in
      have hrevb_G1 : inG1 inH vtype (C_rev.verts[b]'(by rw [hL_rev]; exact hb)) = true ∧
          inG1 inH vtype (C_rev.verts[nextIdx C_rev.verts.length b]'(nextIdx_lt hC_rev_pos)) = true := by
        rw [revArcCycle_getElem C b hb (Nat.le_refl _), getElem_congr_idx (by omega) (by omega) (by omega : b - b = 0),
            revArcCycle_nx_b C b hb]
        exact ⟨hg1.2, hg1.1⟩
      have hrevb_t2 : vtype (C_rev.verts[b]'(by rw [hL_rev]; exact hb)) = 2 := by
        have hg := hrevb_G1.1; simp only [inG1, hrevb_in, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg; exact hg
      have hrev_hint : ∀ j (hj1 : 0 < j) (hj2 : j < b), vtype (C_rev.verts[j]'(by rw [hL_rev]; omega)) ≠ 2 := by
        intro j hj1 hj2; rw [revArcCycle_getElem C b hb (by omega)]; exact h_no_int_t2 (b - j) (by omega) (by omega)
      obtain ⟨m_rev, hm_rev, hm_b, hmloc_rev⟩ := first_seg_Wm_to_G1 hswell hdec φ M_H M₁ ctx
        C_rev hb1 (by rw [hL_rev]; exact hb) hrev0_in hw1_t1 hrev0f hrevb_in hrevb_t2 hrev_hint hC_rev_H hrevb_G1.1 hrevb_G1.2
      exact Or.inl ⟨b - 1 - m_rev, by omega, by omega, revArcCycle_lift C φ b hb hm_rev hm_b hmloc_rev⟩
    · -- `(E(G₁), F₁⁺)` via `C_rev`
      have hf2_rev : isF1Edge inH vtype (C_rev.verts[C_rev.verts.length - 1]'(by omega)) (C_rev.verts[0]'hC_rev_pos) = true := by
        rw [revArcCycle_last C b hb, revArcCycle_getElem C b hb (Nat.zero_le _),
            getElem_congr_idx (by omega) hb (by omega : b - 0 = b), isF1Edge_symm']; exact hf2
      have hp2_rev : isF1PlusEdge inH inWPlus vtype (C_rev.verts[C_rev.verts.length - 1]'(by omega)) (C_rev.verts[0]'hC_rev_pos) = true := by
        rw [revArcCycle_last C b hb, revArcCycle_getElem C b hb (Nat.zero_le _),
            getElem_congr_idx (by omega) hb (by omega : b - 0 = b), isF1PlusEdge_symm]; exact hp2
      obtain ⟨hw1_t1, _, hwp1⟩ := F1_endpoint_info inH inWPlus vtype hf2_rev hrev0_in
      have hrev0t : inWPlus (C_rev.verts[0]'hC_rev_pos) = true := by rw [hwp1, hp2_rev]
      have hrevb_in : inH (C_rev.verts[b]'(by rw [hL_rev]; exact hb)) = true := by
        rw [revArcCycle_getElem C b hb (Nat.le_refl _), getElem_congr_idx (by omega) (by omega) (by omega : b - b = 0)]; exact h0_in
      have hrevb_t2 : vtype (C_rev.verts[b]'(by rw [hL_rev]; exact hb)) = 2 := by
        have hg := hg1.2; simp only [inG1, h0_in, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg
        rw [revArcCycle_getElem C b hb (Nat.le_refl _), getElem_congr_idx (by omega) (by omega) (by omega : b - b = 0)]; exact hg
      have hrev_hint : ∀ j (hj1 : 0 < j) (hj2 : j < b), vtype (C_rev.verts[j]'(by rw [hL_rev]; omega)) ≠ 2 := by
        intro j hj1 hj2; rw [revArcCycle_getElem C b hb (by omega)]; exact h_no_int_t2 (b - j) (by omega) (by omega)
      obtain ⟨m_rev, hm_rev, hm_b, hmloc_rev⟩ := (first_seg_Wp_to_V2 hswell hdec φ M_H M₁ ctx
        C_rev hb1 (by rw [hL_rev]; exact hb) hrev0_in hw1_t1 hrev0t hf2_rev hp2_rev hrevb_in hrevb_t2 hrev_hint hC_rev_H).1
      exact Or.inl ⟨b - 1 - m_rev, by omega, by omega, revArcCycle_lift C φ b hb hm_rev (by omega) hmloc_rev⟩
    · have hb_t2 : vtype (C.verts[b]'hb) = 2 := by
        have hg := hg2.1; simp only [inG1, hb_in, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg; exact hg
      obtain ⟨r, hr, hrb, hrloc⟩ := (first_seg_V2_to_V2 hswell hdec φ M_H M₁ ctx
        C hb1 hb hg1 hb_in hb_t2 h_no_int_t2 hH).1
      exact Or.inl ⟨r, hr, by omega, hrloc⟩

private theorem arc_partA_prime {n : Nat} (G H : SimpleGraph n) (inH inWPlus : Fin n → Bool)
    (vtype : Fin n → Fin 3) (hswell : IsSwellWithoutC G H inH vtype)
    (φH : EdgeLabeling H) (k : Int) (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    (hblk : HasEdgeSplitBlockCond G H inH inWPlus vtype φH)
    (φ : EdgeLabeling G) (M_H M₁ : Int) (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) (b : Nat) (hb1 : 1 ≤ b) (hb : b < C.verts.length)
    (hL_nH : ¬ H.adj (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)))
    (hH : ∀ t (ht : t < b), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega)))
    (hb_nH : ¬ H.adj (C.verts[b]'hb) (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))))
    (hb2 : b + 2 = C.verts.length) :
    ∃ r, ∃ hr : r < C.verts.length, r < b ∧ C.IsLocalMin φ r hr := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  rcases arc_partA G H inH inWPlus vtype hswell φH k hdec φ M_H M₁ ctx C b hb1 hb hL_nH hH hb_nH with
    hex | ⟨hf1, hp1, hf2, hp2, _⟩
  · exact hex
  · have h0_in : inH (C.verts[0]'(by omega)) = true := (hswell.h_sub _ _ (hH 0 hb1)).1
    have hb_in : inH (C.verts[b]'hb) = true := by
      have := (hswell.h_sub _ _ (hH (b - 1) (by omega))).2.1
      exact (getElem_congr_idx (by omega) hb (by omega : b - 1 + 1 = b)) ▸ this
    have hnx_b : nextIdx C.verts.length b = C.verts.length - 1 := by
      dsimp [nextIdx]; simp only [show b + 1 < C.verts.length by omega, ↓reduceIte]; omega
    have ha_eq : C.verts[nextIdx C.verts.length b]'(nextIdx_lt hL_pos) =
        C.verts[C.verts.length - 1]'(by omega) := getElem_congr_idx _ _ hnx_b
    have hf2' : isF1Edge inH vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[b]'hb) = true := by
      rw [isF1Edge_symm', ← ha_eq]; exact hf2
    obtain ⟨hw1_t1, ha_out, hwp1⟩ := F1_endpoint_info inH inWPlus vtype hf1 h0_in
    obtain ⟨hw2_t1, _, hwp2⟩ := F1_endpoint_info inH inWPlus vtype hf2' hb_in
    have h0f : inWPlus (C.verts[0]'(by omega)) = false := by rw [hwp1, hp1]
    have hbf : inWPlus (C.verts[b]'hb) = false := by
      rw [hwp2, isF1PlusEdge_symm, ← ha_eq]; exact hp2
    have hs := sliceCycleVPath C 0 b (by omega) hb (fun i _ hi => hH i hi)
    have hs_len : ((C.verts.drop 0).take (b - 0 + 1)).length = b + 1 :=
      list_take_drop_length (by omega : 0 ≤ b) hb
    have hs_ne : (C.verts.drop 0).take (b - 0 + 1) ≠ [] := by intro h0; rw [h0] at hs_len; simp at hs_len
    have hne_w : C.verts[0]'(by omega) ≠ C.verts[b]'hb := fun h => by
      have := nodup_getElem_inj C.nodup (by omega) hb h; omega
    have hadj_a_w2 : G.adj (C.verts[C.verts.length - 1]'(by omega)) (C.verts[b]'hb) := by
      rw [← ha_eq]; exact G.symm (C.edge_adj b hb)
    obtain ⟨r, hr_int, hcmp1, hcmp2⟩ :=
      (hblk _ _ _ _ hs hs_ne ha_out h0_in hb_in hw1_t1 hw2_t1 hne_w (C.close_adj hL_pos) hadj_a_w2
        (list_take_drop_head (by omega : 0 ≤ b) hb hs_ne)
        (list_take_drop_getLast (by omega : 0 ≤ b) hb hs_ne)).1 h0f hbf
    have hrb1 : r + 1 < b := by rw [hs_len] at hr_int; omega
    rw [slice_pel_eq C φH (by omega : 0 ≤ b) hb (by rw [hs_len]; omega),
        slice_pel_eq C φH (by omega : 0 ≤ b) hb (by rw [hs_len]; omega)] at hcmp1
    rw [slice_pel_eq C φH (by omega : 0 ≤ b) hb (by rw [hs_len]; omega),
        slice_pel_eq C φH (by omega : 0 ≤ b) hb hr_int.2] at hcmp2
    simp only [Nat.zero_add] at hcmp1 hcmp2
    rw [getElem_congr_idx (by omega) (by omega) (by omega : r - 1 + 1 = r)] at hcmp1
    rw [getElem_congr_idx (by omega) (by omega) (by omega : r + 1 + 1 = r + 2)] at hcmp2
    exact ⟨r, by omega, by omega, lift_H_interior_local_min ctx C hb hH hr_int.1 (by omega) hcmp1 hcmp2⟩

private theorem arc_partB_Fp_Fp {n : Nat} (G H : SimpleGraph n) (inH inWPlus : Fin n → Bool)
    (vtype : Fin n → Fin 3) (hswell : IsSwellWithoutC G H inH vtype)
    (φH : EdgeLabeling H) {k : Int} (hblk : HasEdgeSplitBlockCond G H inH inWPlus vtype φH)
    (φ : EdgeLabeling G) (M_H M₁ : Int) (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) (b : Nat) (hb1 : 1 ≤ b) (hb : b < C.verts.length)
    (hH : ∀ t (ht : t < b), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega)))
    (hb2 : b + 2 = C.verts.length)
    (hf1 : isF1Edge inH vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) = true)
    (hp1 : isF1PlusEdge inH inWPlus vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) = true)
    (hf2 : isF1Edge inH vtype (C.verts[b]'hb) (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true)
    (hp2 : isF1PlusEdge inH inWPlus vtype (C.verts[b]'hb) (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true) :
    ∃ r₁ r₂, ∃ hr₁ : r₁ < C.verts.length, ∃ hr₂ : r₂ < C.verts.length,
      r₁ < b ∧ r₂ < b ∧ r₁ ≠ r₂ ∧ C.IsLocalMin φ r₁ hr₁ ∧ C.IsLocalMin φ r₂ hr₂ := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  have h0_in : inH (C.verts[0]'(by omega)) = true := (hswell.h_sub _ _ (hH 0 hb1)).1
  have hb_in : inH (C.verts[b]'hb) = true := by
    have := (hswell.h_sub _ _ (hH (b - 1) (by omega))).2.1
    exact (getElem_congr_idx (by omega) hb (by omega : b - 1 + 1 = b)) ▸ this
  have hnx_b : nextIdx C.verts.length b = C.verts.length - 1 := by
    dsimp [nextIdx]; simp only [show b + 1 < C.verts.length by omega, ↓reduceIte]; omega
  have ha_eq : C.verts[nextIdx C.verts.length b]'(nextIdx_lt hL_pos) =
      C.verts[C.verts.length - 1]'(by omega) := getElem_congr_idx _ _ hnx_b
  have hf2' : isF1Edge inH vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[b]'hb) = true := by
    rw [isF1Edge_symm', ← ha_eq]; exact hf2
  obtain ⟨hw1_t1, ha_out, hwp1⟩ := F1_endpoint_info inH inWPlus vtype hf1 h0_in
  obtain ⟨hw2_t1, _, hwp2⟩ := F1_endpoint_info inH inWPlus vtype hf2' hb_in
  have h0t : inWPlus (C.verts[0]'(by omega)) = true := by rw [hwp1, hp1]
  have hbt : inWPlus (C.verts[b]'hb) = true := by
    rw [hwp2, isF1PlusEdge_symm, ← ha_eq]; exact hp2
  have hs := sliceCycleVPath C 0 b (by omega) hb (fun i _ hi => hH i hi)
  have hs_len : ((C.verts.drop 0).take (b - 0 + 1)).length = b + 1 :=
    list_take_drop_length (by omega : 0 ≤ b) hb
  have hs_ne : (C.verts.drop 0).take (b - 0 + 1) ≠ [] := by intro h0; rw [h0] at hs_len; simp at hs_len
  have hne_w : C.verts[0]'(by omega) ≠ C.verts[b]'hb := fun h => by
    have := nodup_getElem_inj C.nodup (by omega) hb h; omega
  have hadj_a_w2 : G.adj (C.verts[C.verts.length - 1]'(by omega)) (C.verts[b]'hb) := by
    rw [← ha_eq]; exact G.symm (C.edge_adj b hb)
  obtain ⟨i₁, i₂, hi₁, hi₂, hne_i, hloc₁, hloc₂⟩ :=
    (hblk _ _ _ _ hs hs_ne ha_out h0_in hb_in hw1_t1 hw2_t1 hne_w (C.close_adj hL_pos) hadj_a_w2
      (list_take_drop_head (by omega : 0 ≤ b) hb hs_ne)
      (list_take_drop_getLast (by omega : 0 ≤ b) hb hs_ne)).2 h0t hbt
  have lift_padded : ∀ i (hi : i + 1 < ((C.verts.drop 0).take (b - 0 + 1)).length),
      PathIsLocalMin φH ((C.verts.drop 0).take (b - 0 + 1)) i hi →
      ∃ hr : i < C.verts.length, C.IsLocalMin φ i hr := by
    intro i hi hloc
    have hib : i < b := by rw [hs_len] at hi; omega
    have hiL : i < C.verts.length := by omega
    refine ⟨hiL, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hpos
      · have hpr : prevIdx C.verts.length 0 = C.verts.length - 1 := rfl
        have hnx_L : nextIdx C.verts.length (C.verts.length - 1) = 0 := by
          dsimp [nextIdx]; simp only [show ¬ (C.verts.length - 1 + 1 < C.verts.length) by omega, ↓reduceIte]
        have hnx_0 : nextIdx C.verts.length 0 = 1 := by
          dsimp [nextIdx]; simp only [show (0 : Nat) + 1 < C.verts.length by omega, ↓reduceIte]
        rw [C.edgeLabel_congr φ (prevIdx_lt hL_pos hiL) (by omega) hpr,
            cycle_edgeLabel_eq_of_next C φ (by omega) hL_pos hnx_L,
            cycle_edgeLabel_eq_of_next C φ hiL (by omega) hnx_0]
        have hFp1 := ctx.hFp_bounds _ _ hf1 hp1
        have hHle := band_H_le_Fp ctx (hH 0 hb1)
        have hlt : φ.val (C.verts[0]'(by omega)) (C.verts[0 + 1]'(by omega)) <
            φ.val (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) := by omega
        exact hlt
      · have hpr : prevIdx C.verts.length i = i - 1 := by
          dsimp [prevIdx]; simp only [show i ≠ 0 by omega, ↓reduceIte]
        rw [C.edgeLabel_congr φ (prevIdx_lt hL_pos hiL) (by omega) hpr]
        have hcmp := hloc.1 hpos
        rw [slice_pel_eq C φH (by omega : 0 ≤ b) hb hi,
            slice_pel_eq C φH (by omega : 0 ≤ b) hb (by omega)] at hcmp
        simp only [Nat.zero_add] at hcmp
        rw [getElem_congr_idx (by omega) hiL (by omega : i - 1 + 1 = i)] at hcmp
        exact lift_H_lt_prev ctx C hb hH (by omega) hpos hcmp
    · by_cases hin : i + 2 < ((C.verts.drop 0).take (b - 0 + 1)).length
      · have hnx_i : nextIdx C.verts.length i = i + 1 := by
          dsimp [nextIdx]; simp only [show i + 1 < C.verts.length by omega, ↓reduceIte]
        rw [C.edgeLabel_congr φ (nextIdx_lt hL_pos) (by omega) hnx_i]
        have hcmp := hloc.2 hin
        rw [slice_pel_eq C φH (by omega : 0 ≤ b) hb hi,
            slice_pel_eq C φH (by omega : 0 ≤ b) hb hin] at hcmp
        simp only [Nat.zero_add] at hcmp
        exact lift_H_lt_next ctx C hb hH (by rw [hs_len] at hin; omega) hcmp
      · have hib_eq : i = b - 1 := by rw [hs_len] at hi hin; omega
        have hnx_i : nextIdx C.verts.length i = b := by
          dsimp [nextIdx]; simp only [show i + 1 < C.verts.length by omega, ↓reduceIte]; omega
        rw [C.edgeLabel_congr φ (nextIdx_lt hL_pos) hb hnx_i,
            cycle_edgeLabel_eq_of_next C φ hiL hb hnx_i]
        dsimp [SimpleCycle.edgeLabel]
        have hFp2 := ctx.hFp_bounds _ _ hf2 hp2
        have hadj_i : H.adj (C.verts[i]'hiL) (C.verts[b]'hb) :=
          getElem_congr_idx (by omega) hb (by omega : i + 1 = b) ▸ hH i hib
        have hHle := band_H_le_Fp ctx hadj_i
        omega
  obtain ⟨hr₁, hr₁_loc⟩ := lift_padded i₁ hi₁ hloc₁
  obtain ⟨hr₂, hr₂_loc⟩ := lift_padded i₂ hi₂ hloc₂
  exact ⟨i₁, i₂, hr₁, hr₂, by rw [hs_len] at hi₁; omega, by rw [hs_len] at hi₂; omega, hne_i, hr₁_loc, hr₂_loc⟩

private theorem arc_partB {n : Nat} (G H : SimpleGraph n) (inH inWPlus : Fin n → Bool)
    (vtype : Fin n → Fin 3) (hswell : IsSwellWithoutC G H inH vtype)
    (φH : EdgeLabeling H) (k : Int) (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    (φ : EdgeLabeling G) (M_H M₁ : Int) (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) (b : Nat) (hb1 : 1 ≤ b) (hb : b < C.verts.length)
    (hL_nH : ¬ H.adj (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)))
    (hH : ∀ t (ht : t < b), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega)))
    (hb_nH : ¬ H.adj (C.verts[b]'hb) (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))))
    (hnot1 : ¬ (isF1Edge inH vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) = true ∧
      isF1PlusEdge inH inWPlus vtype (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) = false))
    (hnot2 : ¬ (isF1Edge inH vtype (C.verts[b]'hb) (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true ∧
      isF1PlusEdge inH inWPlus vtype (C.verts[b]'hb) (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = false)) :
    (∃ r₁ r₂, ∃ hr₁ : r₁ < C.verts.length, ∃ hr₂ : r₂ < C.verts.length,
      r₁ < b ∧ r₂ < b ∧ r₁ ≠ r₂ ∧ C.IsLocalMin φ r₁ hr₁ ∧ C.IsLocalMin φ r₂ hr₂) ∨
    ((∃ r, ∃ hr : r < C.verts.length, r < b ∧ C.IsLocalMin φ r hr) ∧
     (inG1 inH vtype (C.verts[C.verts.length - 1]'(by omega)) = true →
      inG1 inH vtype (C.verts[0]'(by omega)) = true →
      ¬ (φH.val (C.verts[0]'(by omega)) (C.verts[1]'(by omega)) < k)) ∧
     (inG1 inH vtype (C.verts[b]'hb) = true →
      inG1 inH vtype (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true →
      ¬ (φH.val (C.verts[b - 1]'(by omega)) (C.verts[b]'hb) < k))) := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  have h0_in : inH (C.verts[0]'(by omega)) = true := (hswell.h_sub _ _ (hH 0 hb1)).1
  have hb_in : inH (C.verts[b]'hb) = true := by
    have := (hswell.h_sub _ _ (hH (b - 1) (by omega))).2.1
    exact (getElem_congr_idx (by omega) hb (by omega : b - 1 + 1 = b)) ▸ this
  by_cases hex_t2 : ∃ j, ∃ hj : j < C.verts.length, 0 < j ∧ j < b ∧ vtype (C.verts[j]'hj) = 2
  · left
    obtain ⟨j₀, hj₀_lt, hj₀_pos, hj₀_b, hj₀_t2⟩ := hex_t2
    obtain ⟨t₁, ht1_ge1, ht1_le_j, ht1_p, ht1_min⟩ :=
      first_idx (fun t => if ht : t < C.verts.length then decide (vtype (C.verts[t]'ht) = 2) else false)
        1 j₀ hj₀_pos (by simp [hj₀_lt, hj₀_t2])
    have ht1_lt : t₁ < C.verts.length := by omega
    have ht1_t2 : vtype (C.verts[t₁]'ht1_lt) = 2 := by
      simp only [ht1_lt, ↓reduceDIte, decide_eq_true_eq] at ht1_p; exact ht1_p
    have ht1_in : inH (C.verts[t₁]'ht1_lt) = true := by
      have := (hswell.h_sub (C.verts[t₁ - 1]'(by omega)) (C.verts[t₁ - 1 + 1]'(by omega)) (hH (t₁ - 1) (by omega))).2.1
      exact (getElem_congr_idx (by omega) ht1_lt (by omega : t₁ - 1 + 1 = t₁)) ▸ this
    have ht1_hint : ∀ j (hj1 : 0 < j) (hj2 : j < t₁), vtype (C.verts[j]'(by omega)) ≠ 2 := by
      intro j hj1 hj2
      have hf := ht1_min j hj1 hj2
      simp only [show j < C.verts.length by omega, ↓reduceDIte, decide_eq_false_iff_not] at hf; exact hf
    obtain ⟨m₁, hm₁, hm1_lt, hm1_loc⟩ := arc_first_notFm hswell hdec φ M_H M₁ ctx
      C ht1_ge1 ht1_lt hL_nH ht1_in ht1_t2 ht1_hint (fun t ht => hH t (by omega)) hnot1
    obtain ⟨t_last, htlast_ge, htlast_le, htlast_p, htlast_max⟩ :=
      last_idx (fun t => if ht : t < C.verts.length then decide (vtype (C.verts[t]'ht) = 2) else false)
        t₁ (b - 1) (by omega) (by simp [ht1_lt, ht1_t2])
    have htlast_lt : t_last < C.verts.length := by omega
    have htlast_t2 : vtype (C.verts[t_last]'htlast_lt) = 2 := by
      simp only [htlast_lt, ↓reduceDIte, decide_eq_true_eq] at htlast_p; exact htlast_p
    have htlast_in : inH (C.verts[t_last]'htlast_lt) = true := by
      have := (hswell.h_sub (C.verts[t_last - 1]'(by omega)) (C.verts[t_last - 1 + 1]'(by omega)) (hH (t_last - 1) (by omega))).2.1
      exact (getElem_congr_idx (by omega) htlast_lt (by omega : t_last - 1 + 1 = t_last)) ▸ this
    let C_rev := revArcCycle C b hb
    have hL_rev : C_rev.verts.length = C.verts.length := revArcCycle_length C b hb
    have hC_rev_pos : 0 < C_rev.verts.length := by rw [hL_rev]; exact hL_pos
    let t_rev := b - t_last
    have htrev_ge1 : 1 ≤ t_rev := by omega
    have htrev_lt : t_rev < C_rev.verts.length := by rw [hL_rev]; omega
    have htrev_t2 : vtype (C_rev.verts[t_rev]'htrev_lt) = 2 := by
      rw [revArcCycle_getElem C b hb (by omega)]
      exact getElem_congr_idx (by omega) htlast_lt (by omega : b - (b - t_last) = t_last) ▸ htlast_t2
    have htrev_in : inH (C_rev.verts[t_rev]'htrev_lt) = true := by
      rw [revArcCycle_getElem C b hb (by omega)]
      exact getElem_congr_idx (by omega) htlast_lt (by omega : b - (b - t_last) = t_last) ▸ htlast_in
    have htrev_hint : ∀ j (hj1 : 0 < j) (hj2 : j < t_rev), vtype (C_rev.verts[j]'(by omega)) ≠ 2 := by
      intro j hj1 hj2
      rw [revArcCycle_getElem C b hb (by omega)]
      have hf := htlast_max (b - j) (by omega) (by omega)
      simp only [show b - j < C.verts.length by omega, ↓reduceDIte, decide_eq_false_iff_not] at hf; exact hf
    have hrev_last_nH : ¬ H.adj (C_rev.verts[C_rev.verts.length - 1]'(by omega)) (C_rev.verts[0]'hC_rev_pos) := by
      rw [revArcCycle_last C b hb, revArcCycle_getElem C b hb (Nat.zero_le _),
          getElem_congr_idx (by omega) hb (by omega : b - 0 = b)]
      exact fun h => hb_nH (H.symm h)
    have hnotFm_rev : ¬ (isF1Edge inH vtype (C_rev.verts[C_rev.verts.length - 1]'(by omega)) (C_rev.verts[0]'hC_rev_pos) = true ∧
        isF1PlusEdge inH inWPlus vtype (C_rev.verts[C_rev.verts.length - 1]'(by omega)) (C_rev.verts[0]'hC_rev_pos) = false) := by
      rw [revArcCycle_last C b hb, revArcCycle_getElem C b hb (Nat.zero_le _),
          getElem_congr_idx (by omega) hb (by omega : b - 0 = b), isF1Edge_symm', isF1PlusEdge_symm]
      exact hnot2
    obtain ⟨m_rev, hm_rev, hm_rev_lt, hm_rev_loc⟩ := arc_first_notFm hswell hdec φ M_H M₁ ctx
      C_rev htrev_ge1 htrev_lt hrev_last_nH htrev_in htrev_t2 htrev_hint
      (fun t ht => revArcCycle_H C b hb hH t (by omega)) hnotFm_rev
    exact ⟨m₁, b - 1 - m_rev, hm₁, by omega, by omega, by omega, by omega,
      hm1_loc, revArcCycle_lift C φ b hb hm_rev (by omega) hm_rev_loc⟩
  · have h_no_int_t2 : ∀ j (hj1 : 0 < j) (hj2 : j < b), vtype (C.verts[j]'(by omega)) ≠ 2 :=
      fun j hj1 hj2 ht2 => hex_t2 ⟨j, by omega, hj1, hj2, ht2⟩
    rcases edge_band_of_not_H ctx (C.close_adj hL_pos) hL_nH with ⟨hf1, hp1⟩ | ⟨hf1, hp1⟩ | hg1 <;>
      rcases edge_band_of_not_H ctx (C.edge_adj b hb) hb_nH with ⟨hf2, hp2⟩ | ⟨hf2, hp2⟩ | hg2
    · exact absurd ⟨hf1, hp1⟩ hnot1
    · exact absurd ⟨hf1, hp1⟩ hnot1
    · exact absurd ⟨hf1, hp1⟩ hnot1
    · exact absurd ⟨hf2, hp2⟩ hnot2
    · obtain ⟨r, hr, hrb, hrloc⟩ := arc_Fp_Fp_one φ M_H M₁ ctx C hb1 hb hH hf1 hp1 hf2 hp2
      exact Or.inr ⟨⟨r, hr, hrb, hrloc⟩,
        fun h1 h2 => absurd (ctx.excl_F_G1 hf1 ⟨h1, h2⟩) id,
        fun h1 h2 => absurd (ctx.excl_F_G1 hf2 ⟨h1, h2⟩) id⟩
    · obtain ⟨hw1_t1, _, hwp1⟩ := F1_endpoint_info inH inWPlus vtype hf1 h0_in
      have h0t : inWPlus (C.verts[0]'(by omega)) = true := by rw [hwp1, hp1]
      have hb_t2 : vtype (C.verts[b]'hb) = 2 := by
        have hg := hg2.1; simp only [inG1, hb_in, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg; exact hg
      have hres := first_seg_Wp_to_V2 hswell hdec φ M_H M₁ ctx C hb1 hb
        h0_in hw1_t1 h0t hf1 hp1 hb_in hb_t2 h_no_int_t2 hH
      rcases hres.2 hg2.1 hg2.2 with htwo | hHp
      · exact Or.inl htwo
      · obtain ⟨r, hr, hrt1, hrloc⟩ := hres.1
        exact Or.inr ⟨⟨r, hr, by omega, hrloc⟩,
          fun h1 h2 => absurd (ctx.excl_F_G1 hf1 ⟨h1, h2⟩) id,
          fun _ _ => hHp⟩
    · exact absurd ⟨hf2, hp2⟩ hnot2
    · let C_rev := revArcCycle C b hb
      have hL_rev : C_rev.verts.length = C.verts.length := revArcCycle_length C b hb
      have hC_rev_pos : 0 < C_rev.verts.length := by rw [hL_rev]; exact hL_pos
      have hrev0_in : inH (C_rev.verts[0]'hC_rev_pos) = true := by
        rw [revArcCycle_getElem C b hb (Nat.zero_le _), getElem_congr_idx (by omega) hb (by omega : b - 0 = b)]; exact hb_in
      have hf2_rev : isF1Edge inH vtype (C_rev.verts[C_rev.verts.length - 1]'(by omega)) (C_rev.verts[0]'hC_rev_pos) = true := by
        rw [revArcCycle_last C b hb, revArcCycle_getElem C b hb (Nat.zero_le _),
            getElem_congr_idx (by omega) hb (by omega : b - 0 = b), isF1Edge_symm']; exact hf2
      have hp2_rev : isF1PlusEdge inH inWPlus vtype (C_rev.verts[C_rev.verts.length - 1]'(by omega)) (C_rev.verts[0]'hC_rev_pos) = true := by
        rw [revArcCycle_last C b hb, revArcCycle_getElem C b hb (Nat.zero_le _),
            getElem_congr_idx (by omega) hb (by omega : b - 0 = b), isF1PlusEdge_symm]; exact hp2
      obtain ⟨hw1_t1, _, hwp1⟩ := F1_endpoint_info inH inWPlus vtype hf2_rev hrev0_in
      have hrev0t : inWPlus (C_rev.verts[0]'hC_rev_pos) = true := by rw [hwp1, hp2_rev]
      have hrevb_in : inH (C_rev.verts[b]'(by rw [hL_rev]; exact hb)) = true := by
        rw [revArcCycle_getElem C b hb (Nat.le_refl _), getElem_congr_idx (by omega) (by omega) (by omega : b - b = 0)]; exact h0_in
      have hrevb_G1 : inG1 inH vtype (C_rev.verts[b]'(by rw [hL_rev]; exact hb)) = true ∧
          inG1 inH vtype (C_rev.verts[nextIdx C_rev.verts.length b]'(nextIdx_lt hC_rev_pos)) = true := by
        rw [revArcCycle_getElem C b hb (Nat.le_refl _), getElem_congr_idx (by omega) (by omega) (by omega : b - b = 0),
            revArcCycle_nx_b C b hb]
        exact ⟨hg1.2, hg1.1⟩
      have hrevb_t2 : vtype (C_rev.verts[b]'(by rw [hL_rev]; exact hb)) = 2 := by
        have hg := hrevb_G1.1; simp only [inG1, hrevb_in, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg; exact hg
      have hrev_hint : ∀ j (hj1 : 0 < j) (hj2 : j < b), vtype (C_rev.verts[j]'(by rw [hL_rev]; omega)) ≠ 2 := by
        intro j hj1 hj2; rw [revArcCycle_getElem C b hb (by omega)]; exact h_no_int_t2 (b - j) (by omega) (by omega)
      have hres := first_seg_Wp_to_V2 hswell hdec φ M_H M₁ ctx
        C_rev hb1 (by rw [hL_rev]; exact hb) hrev0_in hw1_t1 hrev0t hf2_rev hp2_rev hrevb_in hrevb_t2 hrev_hint
        (revArcCycle_H C b hb hH)
      rcases hres.2 hrevb_G1.1 hrevb_G1.2 with ⟨r₁, r₂, hr₁, hr₂, hr1b, hr2b, hne, h1loc, h2loc⟩ | hHp
      · exact Or.inl ⟨b - 1 - r₁, b - 1 - r₂, by omega, by omega, by omega, by omega, by omega,
          revArcCycle_lift C φ b hb hr₁ hr1b h1loc, revArcCycle_lift C φ b hb hr₂ hr2b h2loc⟩
      · obtain ⟨m_rev, hm_rev, hm_b, hmloc_rev⟩ := hres.1
        refine Or.inr ⟨⟨b - 1 - m_rev, by omega, by omega, revArcCycle_lift C φ b hb hm_rev (by omega) hmloc_rev⟩, ?_, ?_⟩
        · intro _ _
          rw [revArcCycle_getElem C b hb (by omega), revArcCycle_getElem C b hb (Nat.le_refl _),
              getElem_congr_idx (by omega) (by omega) (by omega : b - (b - 1) = 1),
              getElem_congr_idx (by omega) (by omega) (by omega : b - b = 0), φH.symm] at hHp
          exact hHp
        · intro h1 h2; exact absurd (ctx.excl_F_G1 hf2 ⟨h1, h2⟩) id
    · have hb_t2 : vtype (C.verts[b]'hb) = 2 := by
        have hg := hg2.1; simp only [inG1, hb_in, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg; exact hg
      have hres := first_seg_V2_to_V2 hswell hdec φ M_H M₁ ctx
        C hb1 hb hg1 hb_in hb_t2 h_no_int_t2 hH
      rcases hres.2 hg2.1 hg2.2 with htwo | ⟨hHp0, hHpb⟩
      · exact Or.inl htwo
      · obtain ⟨r, hr, hrt1, hrloc⟩ := hres.1
        exact Or.inr ⟨⟨r, hr, by omega, hrloc⟩, fun _ _ => hHp0, fun _ _ => hHpb⟩

/-! ## Non-`H` Arc Helpers & Global Cycle Theorem -/

private theorem nonH_Fm_min {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int} {φ : EdgeLabeling G} {M_H M₁ : Int}
    (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) {p q : Nat} (hpq : p ≤ q) (hq : q < C.verts.length)
    (h_left_H : H.adj (C.verts[prevIdx C.verts.length p]'(prevIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge) (by omega)))
      (C.verts[nextIdx C.verts.length (prevIdx C.verts.length p)]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))))
    (h_right_H : H.adj (C.verts[nextIdx C.verts.length q]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge)))
      (C.verts[nextIdx C.verts.length (nextIdx C.verts.length q)]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))))
    (hex : ∃ j, ∃ _ : p ≤ j, ∃ hj2 : j ≤ q,
      isF1Edge inH vtype (C.verts[j]'(by omega)) (C.verts[nextIdx C.verts.length j]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true ∧
      isF1PlusEdge inH inWPlus vtype (C.verts[j]'(by omega)) (C.verts[nextIdx C.verts.length j]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = false) :
    ∃ r, ∃ hr : r < C.verts.length, p ≤ r ∧ r ≤ q ∧ C.IsLocalMin φ r hr := by
  obtain ⟨j, hj1, hj2, hj_f, hj_p⟩ := hex
  obtain ⟨m, hm, hmp, hmq, hm_min, hm_left, hm_right⟩ :=
    cycle_min_on_range C φ p q hpq hq
  have hm_neg : C.edgeLabel φ m hm ≤ -1 := by
    have hle := hm_min j (by omega) hj1 hj2
    have hFm := ctx.hFm_bounds _ _ hj_f hj_p
    dsimp [SimpleCycle.edgeLabel] at hle ⊢; omega
  have h1 := band_H_ge1 ctx h_left_H
  have h2 := band_H_ge1 ctx h_right_H
  exact ⟨m, hm, hmp, hmq, isLocalMin_of_range_min C φ hpq hq hmp hmq hm hm_left hm_right
    (by dsimp [SimpleCycle.edgeLabel] at hm_neg ⊢; omega) (by dsimp [SimpleCycle.edgeLabel] at hm_neg ⊢; omega)⟩

private theorem min_G1_run {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int} {φ : EdgeLabeling G} {M_H M₁ : Int}
    (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C : SimpleCycle G) {p q : Nat} (hpq : p ≤ q) (hq : q < C.verts.length)
    (h_all_G1 : ∀ j (_ : p ≤ j) (hj2 : j ≤ q),
      inG1 inH vtype (C.verts[j]'(by omega)) = true ∧
      inG1 inH vtype (C.verts[nextIdx C.verts.length j]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true)
    (hleft_hi : M_H + M₁ + 1 ≤ C.edgeLabel φ (prevIdx C.verts.length p) (prevIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge) (by omega)))
    (hright_hi : M_H + M₁ + 1 ≤ C.edgeLabel φ (nextIdx C.verts.length q) (nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) :
    ∃ r, ∃ hr : r < C.verts.length, p ≤ r ∧ r ≤ q ∧ C.IsLocalMin φ r hr := by
  obtain ⟨m, hm, hmp, hmq, hm_min, hm_left, hm_right⟩ := cycle_min_on_range C φ p q hpq hq
  have hm_le : C.edgeLabel φ m hm ≤ M_H + M₁ := by
    have hle := hm_min p (by omega) (Nat.le_refl _) hpq
    have hG := ctx.hG1_bounds _ _ (h_all_G1 p (Nat.le_refl _) hpq).1 (h_all_G1 p (Nat.le_refl _) hpq).2
    dsimp [SimpleCycle.edgeLabel] at hle ⊢; omega
  exact ⟨m, hm, hmp, hmq, isLocalMin_of_range_min C φ hpq hq hmp hmq hm hm_left hm_right
    (by dsimp [SimpleCycle.edgeLabel] at hm_le hleft_hi ⊢; omega)
    (by dsimp [SimpleCycle.edgeLabel] at hm_le hright_hi ⊢; omega)⟩

private theorem tail_mid_G1 {n : Nat} {G H : SimpleGraph n} {inH inWPlus : Fin n → Bool}
    {vtype : Fin n → Fin 3} (hswell : IsSwellWithoutC G H inH vtype)
    {φH : EdgeLabeling H} {k : Int} {φ : EdgeLabeling G} {M_H M₁ : Int}
    (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C₁ : SimpleCycle G) {b : Nat}
    (htail_nH : ∀ j, b ≤ j → ∀ (hjL : j < C₁.verts.length),
      ¬ H.adj (C₁.verts[j]'hjL) (C₁.verts[nextIdx C₁.verts.length j]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C₁.len_ge))))
    {j : Nat} (hjb : b < j) (hjL : j < C₁.verts.length - 1) :
    inG1 inH vtype (C₁.verts[j]'(by omega)) = true ∧
    inG1 inH vtype (C₁.verts[nextIdx C₁.verts.length j]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C₁.len_ge))) = true := by
  have hL : 3 ≤ C₁.verts.length := C₁.len_ge
  have hL_pos : 0 < C₁.verts.length := by omega
  have hnH := htail_nH j (by omega) (by omega)
  have no_f1 : isF1Edge inH vtype (C₁.verts[j]'(by omega)) (C₁.verts[nextIdx C₁.verts.length j]'(nextIdx_lt hL_pos)) = true → False := by
    intro hf
    simp only [isF1Edge, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hf
    rcases hf with ⟨⟨ha_out, hw_in⟩, hw_t1⟩ | ⟨⟨ha_out, hw_in⟩, hw_t1⟩
    · have hnx_j : nextIdx C₁.verts.length j = j + 1 := by
        dsimp [nextIdx]; simp only [show j + 1 < C₁.verts.length by omega, ↓reduceIte]
      have hw_in' : inH (C₁.verts[j + 1]'(by omega)) = true :=
        getElem_congr_idx (nextIdx_lt hL_pos) (by omega) hnx_j ▸ hw_in
      have hw_t1' : vtype (C₁.verts[j + 1]'(by omega)) = 1 :=
        getElem_congr_idx (nextIdx_lt hL_pos) (by omega) hnx_j ▸ hw_t1
      have hadj_ja : G.adj (C₁.verts[j]'(by omega)) (C₁.verts[j + 1]'(by omega)) :=
        getElem_congr_idx (nextIdx_lt hL_pos) (by omega) hnx_j ▸ C₁.edge_adj j (by omega)
      have hadj_jn : G.adj (C₁.verts[j + 1]'(by omega))
          (C₁.verts[nextIdx C₁.verts.length (j + 1)]'(nextIdx_lt hL_pos)) := C₁.edge_adj (j + 1) (by omega)
      have hn_in : inH (C₁.verts[nextIdx C₁.verts.length (j + 1)]'(nextIdx_lt hL_pos)) = true := by
        cases hni : inH (C₁.verts[nextIdx C₁.verts.length (j + 1)]'(nextIdx_lt hL_pos))
        · exfalso
          have heq := hswell.t1_le1_ext (C₁.verts[j + 1]'(by omega)) (C₁.verts[j]'(by omega))
            (C₁.verts[nextIdx C₁.verts.length (j + 1)]'(nextIdx_lt hL_pos))
            hw_in' hw_t1' ha_out hni hadj_ja (G.symm hadj_jn)
          have hinj := nodup_getElem_inj C₁.nodup (by omega) (nextIdx_lt hL_pos) heq
          dsimp [nextIdx] at hinj
          by_cases h2 : j + 1 + 1 < C₁.verts.length
          · simp only [h2, ↓reduceIte] at hinj; omega
          · simp only [h2, ↓reduceIte] at hinj; omega
        · rfl
      exact htail_nH (j + 1) (by omega) (by omega)
        (hswell.h_induced_V01 _ _ hw_in' hn_in (Or.inl (by rw [hw_t1']; decide)) hadj_jn)
    · have hnx_jm : nextIdx C₁.verts.length (j - 1) = j := by
        dsimp [nextIdx]; simp only [show j - 1 + 1 < C₁.verts.length by omega, ↓reduceIte]; omega
      have hadj_jm : G.adj (C₁.verts[j - 1]'(by omega)) (C₁.verts[j]'(by omega)) :=
        getElem_congr_idx (nextIdx_lt hL_pos) (by omega) hnx_jm ▸ C₁.edge_adj (j - 1) (by omega)
      have hadj_ja : G.adj (C₁.verts[j]'(by omega)) (C₁.verts[nextIdx C₁.verts.length j]'(nextIdx_lt hL_pos)) :=
        C₁.edge_adj j (by omega)
      have hjm_in : inH (C₁.verts[j - 1]'(by omega)) = true := by
        cases hji : inH (C₁.verts[j - 1]'(by omega))
        · exfalso
          have heq := hswell.t1_le1_ext (C₁.verts[j]'(by omega))
            (C₁.verts[nextIdx C₁.verts.length j]'(nextIdx_lt hL_pos))
            (C₁.verts[j - 1]'(by omega)) hw_in hw_t1 ha_out hji (G.symm hadj_ja) hadj_jm
          have hinj := nodup_getElem_inj C₁.nodup (nextIdx_lt hL_pos) (by omega) heq
          dsimp [nextIdx] at hinj
          simp only [show j + 1 < C₁.verts.length by omega, ↓reduceIte] at hinj; omega
        · rfl
      have hH_jm := hswell.h_induced_V01 _ _ hjm_in hw_in (Or.inr (by rw [hw_t1]; decide)) hadj_jm
      exact htail_nH (j - 1) (by omega) (by omega) (getElem_congr_idx (by omega) (nextIdx_lt hL_pos) hnx_jm.symm ▸ hH_jm)
  rcases edge_band_of_not_H ctx (C₁.edge_adj j (by omega)) hnH with ⟨hf, _⟩ | ⟨hf, _⟩ | hg
  · exact absurd hf no_f1
  · exact absurd hf no_f1
  · exact hg

private theorem case3_s2 {n : Nat} (G H : SimpleGraph n) (inH inWPlus : Fin n → Bool)
    (vtype : Fin n → Fin 3) (hswell : IsSwellWithoutC G H inH vtype)
    (φH : EdgeLabeling H) (k : Int) (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    (φ : EdgeLabeling G) (M_H M₁ : Int) (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C₁ : SimpleCycle G) {b j' : Nat} (hb1 : 1 ≤ b) (hb_lt : b < C₁.verts.length)
    (hC1_0_H : H.adj (C₁.verts[0]'(by have := C₁.len_ge; omega)) (C₁.verts[nextIdx C₁.verts.length 0]'(nextIdx_lt (by have := C₁.len_ge; omega))))
    (hC1_last_nH : ¬ H.adj (C₁.verts[C₁.verts.length - 1]'(by have := C₁.len_ge; omega)) (C₁.verts[0]'(by have := C₁.len_ge; omega)))
    (hC1_last_nH' : ¬ H.adj (C₁.verts[C₁.verts.length - 1]'(by have := C₁.len_ge; omega))
      (C₁.verts[nextIdx C₁.verts.length (C₁.verts.length - 1)]'(nextIdx_lt (by have := C₁.len_ge; omega))))
    (hb_H_prev : ∀ t (ht : t < b), H.adj (C₁.verts[t]'(by omega)) (C₁.verts[t + 1]'(by omega)))
    (hb_nH : ¬ H.adj (C₁.verts[b]'hb_lt) (C₁.verts[nextIdx C₁.verts.length b]'(nextIdx_lt (by have := C₁.len_ge; omega))))
    (hj'1 : b ≤ j') (hj'2 : j' < C₁.verts.length)
    (hj'_H : H.adj (C₁.verts[j']'hj'2) (C₁.verts[nextIdx C₁.verts.length j']'(nextIdx_lt (by have := C₁.len_ge; omega)))) :
    HasTwoLocalMin C₁ φ := by
  have hL : 3 ≤ C₁.verts.length := C₁.len_ge
  have hC1_pos : 0 < C₁.verts.length := by omega
  have hj'_gt : b < j' := by
    rcases Nat.eq_or_lt_of_le hj'1 with rfl | hgt
    · exact absurd hj'_H hb_nH
    · exact hgt
  obtain ⟨k₂, hk2_ge, hk2_le, hk2_H, hk2_min⟩ :=
    first_idx (fun idx => if hidx : idx < C₁.verts.length then
      adjBool H (C₁.verts[idx]'hidx) (C₁.verts[nextIdx C₁.verts.length idx]'(nextIdx_lt hC1_pos))
      else false) (b + 1) j' hj'_gt (by simp only [hj'2, ↓reduceDIte, adjBool_true]; exact hj'_H)
  have hk2_lt : k₂ < C₁.verts.length := by omega
  have hk2_H' : H.adj (C₁.verts[k₂]'hk2_lt) (C₁.verts[nextIdx C₁.verts.length k₂]'(nextIdx_lt hC1_pos)) := by
    simp only [hk2_lt, ↓reduceDIte, adjBool_true] at hk2_H; exact hk2_H
  obtain ⟨b₂, hb2_ge, hb2_le, hb2_p, hb2_min⟩ :=
    first_idx (fun idx => if hidx : idx < C₁.verts.length then
      !(adjBool H (C₁.verts[idx]'hidx) (C₁.verts[nextIdx C₁.verts.length idx]'(nextIdx_lt hC1_pos)))
      else false) (k₂ + 1) (C₁.verts.length - 1) (by
        rcases Nat.eq_or_lt_of_le (show k₂ ≤ C₁.verts.length - 1 by omega) with heq | hlt
        · exfalso
          have he1 : C₁.verts[k₂]'hk2_lt = C₁.verts[C₁.verts.length - 1]'(by omega) := getElem_congr_idx _ _ heq
          have he2 : C₁.verts[nextIdx C₁.verts.length k₂]'(nextIdx_lt hC1_pos) =
              C₁.verts[nextIdx C₁.verts.length (C₁.verts.length - 1)]'(nextIdx_lt hC1_pos) :=
            getElem_congr_idx _ _ (congrArg (nextIdx C₁.verts.length) heq)
          rw [he1, he2] at hk2_H'; exact hC1_last_nH' hk2_H'
        · exact hlt)
      (by simp only [show C₁.verts.length - 1 < C₁.verts.length by omega, ↓reduceDIte,
            Bool.not_eq_true', adjBool_false]; exact hC1_last_nH')
  have hb2_lt : b₂ < C₁.verts.length := by omega
  have hb2_nH : ¬ H.adj (C₁.verts[b₂]'hb2_lt) (C₁.verts[nextIdx C₁.verts.length b₂]'(nextIdx_lt hC1_pos)) := by
    simp only [hb2_lt, ↓reduceDIte, Bool.not_eq_true', adjBool_false] at hb2_p; exact hb2_p
  let C₂ := C₁.rotate k₂ hk2_lt
  have hL2 : C₂.verts.length = C₁.verts.length := C₁.rotate_length k₂ hk2_lt
  have hC2_pos : 0 < C₂.verts.length := by omega
  let len2 := b₂ - k₂
  have hlen2_1 : 1 ≤ len2 := by omega
  have hlen2_lt : len2 < C₂.verts.length := by omega
  have hC2_last_nH : ¬ H.adj (C₂.verts[C₂.verts.length - 1]'(by omega)) (C₂.verts[0]'hC2_pos) := by
    rw [C₁.rotate_getElem k₂ hk2_lt (C₂.verts.length - 1) (Nat.sub_lt hC2_pos Nat.one_pos),
        C₁.rotate_getElem k₂ hk2_lt 0 hC2_pos]
    have h1 : (k₂ + (C₂.verts.length - 1)) % C₁.verts.length = k₂ - 1 := by
      rw [hL2, show k₂ + (C₁.verts.length - 1) = C₁.verts.length + (k₂ - 1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have h2 : (k₂ + 0) % C₁.verts.length = nextIdx C₁.verts.length (k₂ - 1) := by
      rw [Nat.add_zero, Nat.mod_eq_of_lt hk2_lt]
      dsimp [nextIdx]; simp only [show k₂ - 1 + 1 < C₁.verts.length by omega, ↓reduceIte]; omega
    rw [getElem_congr_idx (Nat.mod_lt _ hC1_pos) (by omega) h1,
        getElem_congr_idx (Nat.mod_lt _ hC1_pos) (nextIdx_lt hC1_pos) h2]
    rcases Nat.eq_or_lt_of_le hk2_ge with hbeq | hgt
    · have hkm1 : k₂ - 1 = b := by omega
      rw [getElem_congr_idx (by omega) hb_lt hkm1,
          getElem_congr_idx (nextIdx_lt hC1_pos) (nextIdx_lt hC1_pos) (congrArg (nextIdx C₁.verts.length) hkm1)]
      exact hb_nH
    · have hf := hk2_min (k₂ - 1) (by omega) (by omega)
      simp only [show k₂ - 1 < C₁.verts.length by omega, ↓reduceDIte, adjBool_false] at hf; exact hf
  have hC2_H : ∀ t (ht : t < len2), H.adj (C₂.verts[t]'(by rw [hL2]; omega)) (C₂.verts[t + 1]'(by rw [hL2]; omega)) := by
    intro t ht
    rw [C₁.rotate_getElem k₂ hk2_lt t (by rw [hL2]; omega), C₁.rotate_getElem k₂ hk2_lt (t + 1) (by rw [hL2]; omega)]
    have h1 : (k₂ + t) % C₁.verts.length = k₂ + t := Nat.mod_eq_of_lt (by omega)
    have h2 : (k₂ + (t + 1)) % C₁.verts.length = nextIdx C₁.verts.length (k₂ + t) := by
      dsimp [nextIdx]; simp only [show k₂ + t + 1 < C₁.verts.length by omega, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]; rfl
    rw [getElem_congr_idx (Nat.mod_lt _ hC1_pos) (by omega) h1,
        getElem_congr_idx (Nat.mod_lt _ hC1_pos) (nextIdx_lt hC1_pos) h2]
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · exact hk2_H'
    · have hf := hb2_min (k₂ + t) (by omega) (by omega)
      simp only [show k₂ + t < C₁.verts.length by omega, ↓reduceDIte, Bool.not_eq_false', adjBool_true] at hf; exact hf
  have hC2_b_nH : ¬ H.adj (C₂.verts[len2]'hlen2_lt) (C₂.verts[nextIdx C₂.verts.length len2]'(nextIdx_lt hC2_pos)) := by
    rw [C₁.rotate_getElem k₂ hk2_lt len2 hlen2_lt,
        C₁.rotate_getElem k₂ hk2_lt (nextIdx C₂.verts.length len2) (nextIdx_lt hC2_pos)]
    have h1 : (k₂ + len2) % C₁.verts.length = b₂ := by
      rw [show k₂ + len2 = b₂ by omega, Nat.mod_eq_of_lt hb2_lt]
    have h2 : (k₂ + nextIdx C₂.verts.length len2) % C₁.verts.length = nextIdx C₁.verts.length b₂ := by
      rw [hL2]; have h := nextIdx_mod_add C₁.verts.length k₂ len2 (by omega) hk2_lt (by omega); rw [h, h1]
    rw [getElem_congr_idx (Nat.mod_lt _ hC1_pos) hb2_lt h1,
        getElem_congr_idx (Nat.mod_lt _ hC1_pos) (nextIdx_lt hC1_pos) h2]
    exact hb2_nH
  have hA1 := arc_partA G H inH inWPlus vtype hswell φH k hdec φ M_H M₁ ctx C₁ b hb1 hb_lt
    hC1_last_nH hb_H_prev hb_nH
  have hA2 := arc_partA G H inH inWPlus vtype hswell φH k hdec φ M_H M₁ ctx C₂ len2 hlen2_1 hlen2_lt
    hC2_last_nH hC2_H hC2_b_nH
  have hT1_left : H.adj (C₁.verts[prevIdx C₁.verts.length b]'(prevIdx_lt hC1_pos hb_lt))
      (C₁.verts[nextIdx C₁.verts.length (prevIdx C₁.verts.length b)]'(nextIdx_lt hC1_pos)) := by
    have hp : prevIdx C₁.verts.length b = b - 1 := by
      dsimp [prevIdx]; simp only [show b ≠ 0 by omega, ↓reduceIte]
    have hnx : nextIdx C₁.verts.length (b - 1) = b := by
      dsimp [nextIdx]; simp only [show b - 1 + 1 < C₁.verts.length by omega, ↓reduceIte]; omega
    rw [getElem_congr_idx (prevIdx_lt hC1_pos hb_lt) (by omega) hp,
        getElem_congr_idx (nextIdx_lt hC1_pos) hb_lt (by rw [hp, hnx])]
    exact getElem_congr_idx (by omega) hb_lt (by omega : b - 1 + 1 = b) ▸ hb_H_prev (b - 1) (by omega)
  have hT1_right : H.adj (C₁.verts[nextIdx C₁.verts.length (k₂ - 1)]'(nextIdx_lt hC1_pos))
      (C₁.verts[nextIdx C₁.verts.length (nextIdx C₁.verts.length (k₂ - 1))]'(nextIdx_lt hC1_pos)) := by
    have hnx : nextIdx C₁.verts.length (k₂ - 1) = k₂ := by
      dsimp [nextIdx]; simp only [show k₂ - 1 + 1 < C₁.verts.length by omega, ↓reduceIte]; omega
    rw [getElem_congr_idx (nextIdx_lt hC1_pos) hk2_lt hnx,
        getElem_congr_idx (nextIdx_lt hC1_pos) (nextIdx_lt hC1_pos) (congrArg (nextIdx C₁.verts.length) hnx)]
    exact hk2_H'
  rcases hA1 with ⟨r₁, hr₁, hr1_b, hr1_loc⟩ | ⟨hf1_L, hp1_L, hf1_b, hp1_b, _⟩
  · rcases hA2 with ⟨r₂, hr₂, hr2_len, hr2_loc⟩ | ⟨hf2_L, hp2_L, hf2_b, hp2_b, _⟩
    · have hr2_C1 : C₁.IsLocalMin φ ((k₂ + r₂) % C₁.verts.length) (Nat.mod_lt _ hC1_pos) :=
        (C₁.rotate_isLocalMin φ k₂ hk2_lt r₂ hr₂).mp hr2_loc
      have hmod : (k₂ + r₂) % C₁.verts.length = k₂ + r₂ := Nat.mod_eq_of_lt (by omega)
      refine ⟨r₁, (k₂ + r₂) % C₁.verts.length, hr₁, Nat.mod_lt _ hC1_pos, ?_, hr1_loc, hr2_C1⟩
      rw [hmod]; omega
    · have hT1_ex : ∃ j, ∃ hj1 : b ≤ j, ∃ hj2 : j ≤ k₂ - 1,
          isF1Edge inH vtype (C₁.verts[j]'(by omega)) (C₁.verts[nextIdx C₁.verts.length j]'(nextIdx_lt hC1_pos)) = true ∧
          isF1PlusEdge inH inWPlus vtype (C₁.verts[j]'(by omega)) (C₁.verts[nextIdx C₁.verts.length j]'(nextIdx_lt hC1_pos)) = false := by
        refine ⟨k₂ - 1, by omega, Nat.le_refl _, ?_⟩
        rw [C₁.rotate_getElem k₂ hk2_lt (C₂.verts.length - 1) (Nat.sub_lt hC2_pos Nat.one_pos),
            C₁.rotate_getElem k₂ hk2_lt 0 hC2_pos] at hf2_L hp2_L
        have h1 : (k₂ + (C₂.verts.length - 1)) % C₁.verts.length = k₂ - 1 := by
          rw [hL2, show k₂ + (C₁.verts.length - 1) = C₁.verts.length + (k₂ - 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have h2 : (k₂ + 0) % C₁.verts.length = nextIdx C₁.verts.length (k₂ - 1) := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt hk2_lt]
          dsimp [nextIdx]; simp only [show k₂ - 1 + 1 < C₁.verts.length by omega, ↓reduceIte]; omega
        rw [getElem_congr_idx (Nat.mod_lt _ hC1_pos) (by omega) h1,
            getElem_congr_idx (Nat.mod_lt _ hC1_pos) (nextIdx_lt hC1_pos) h2] at hf2_L hp2_L
        exact ⟨hf2_L, hp2_L⟩
      obtain ⟨m₁, hm₁, _, hm1_le, hm1_loc⟩ := nonH_Fm_min ctx C₁ (by omega) (by omega) hT1_left hT1_right hT1_ex
      have hT2_info : ∃ q, b₂ ≤ q ∧ q < C₁.verts.length ∧
          H.adj (C₁.verts[nextIdx C₁.verts.length q]'(nextIdx_lt hC1_pos))
            (C₁.verts[nextIdx C₁.verts.length (nextIdx C₁.verts.length q)]'(nextIdx_lt hC1_pos)) := by
        by_cases hex3 : ∃ j3, ∃ hj3a : b₂ ≤ j3, ∃ hj3b : j3 < C₁.verts.length,
            H.adj (C₁.verts[j3]'hj3b) (C₁.verts[nextIdx C₁.verts.length j3]'(nextIdx_lt hC1_pos))
        · obtain ⟨j3, hj3a, hj3b, hj3_H⟩ := hex3
          have hj3_gt : b₂ < j3 := by
            rcases Nat.eq_or_lt_of_le hj3a with rfl | hgt
            · exact absurd hj3_H hb2_nH
            · exact hgt
          obtain ⟨k₃, hk3_ge, hk3_le, hk3_H, _⟩ :=
            first_idx (fun idx => if hidx : idx < C₁.verts.length then
              adjBool H (C₁.verts[idx]'hidx) (C₁.verts[nextIdx C₁.verts.length idx]'(nextIdx_lt hC1_pos))
              else false) (b₂ + 1) j3 hj3_gt (by simp only [hj3b, ↓reduceDIte, adjBool_true]; exact hj3_H)
          have hk3_lt : k₃ < C₁.verts.length := by omega
          have hnx : nextIdx C₁.verts.length (k₃ - 1) = k₃ := by
            dsimp [nextIdx]; simp only [show k₃ - 1 + 1 < C₁.verts.length by omega, ↓reduceIte]; omega
          refine ⟨k₃ - 1, by omega, by omega, ?_⟩
          rw [getElem_congr_idx (nextIdx_lt hC1_pos) hk3_lt hnx,
              getElem_congr_idx (nextIdx_lt hC1_pos) (nextIdx_lt hC1_pos) (congrArg (nextIdx C₁.verts.length) hnx)]
          simp only [hk3_lt, ↓reduceDIte, adjBool_true] at hk3_H; exact hk3_H
        · refine ⟨C₁.verts.length - 1, by omega, by omega, ?_⟩
          have hnx : nextIdx C₁.verts.length (C₁.verts.length - 1) = 0 := by
            dsimp [nextIdx]; simp only [show ¬ (C₁.verts.length - 1 + 1 < C₁.verts.length) by omega, ↓reduceIte]
          rw [getElem_congr_idx (nextIdx_lt hC1_pos) hC1_pos hnx,
              getElem_congr_idx (nextIdx_lt hC1_pos) (nextIdx_lt hC1_pos) (congrArg (nextIdx C₁.verts.length) hnx)]
          exact hC1_0_H
      obtain ⟨q, hqb2, hqL, hT2_right⟩ := hT2_info
      have hT2_left : H.adj (C₁.verts[prevIdx C₁.verts.length b₂]'(prevIdx_lt hC1_pos hb2_lt))
          (C₁.verts[nextIdx C₁.verts.length (prevIdx C₁.verts.length b₂)]'(nextIdx_lt hC1_pos)) := by
        have hp : prevIdx C₁.verts.length b₂ = b₂ - 1 := by
          dsimp [prevIdx]; simp only [show b₂ ≠ 0 by omega, ↓reduceIte]
        have hnx : nextIdx C₁.verts.length (b₂ - 1) = b₂ := by
          dsimp [nextIdx]; simp only [show b₂ - 1 + 1 < C₁.verts.length by omega, ↓reduceIte]; omega
        rw [getElem_congr_idx (prevIdx_lt hC1_pos hb2_lt) (by omega) hp,
            getElem_congr_idx (nextIdx_lt hC1_pos) hb2_lt (by rw [hp, hnx])]
        have h_pre := hC2_H (len2 - 1) (by omega)
        rw [C₁.rotate_getElem k₂ hk2_lt (len2 - 1) (by rw [hL2]; omega),
            C₁.rotate_getElem k₂ hk2_lt (len2 - 1 + 1) (by rw [hL2]; omega)] at h_pre
        have h1 : (k₂ + (len2 - 1)) % C₁.verts.length = b₂ - 1 := by
          rw [show k₂ + (len2 - 1) = b₂ - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        have h2 : (k₂ + (len2 - 1 + 1)) % C₁.verts.length = b₂ := by
          rw [show k₂ + (len2 - 1 + 1) = b₂ by omega, Nat.mod_eq_of_lt hb2_lt]
        rw [getElem_congr_idx (Nat.mod_lt _ hC1_pos) (by omega) h1,
            getElem_congr_idx (Nat.mod_lt _ hC1_pos) hb2_lt h2] at h_pre
        exact h_pre
      have hT2_ex : ∃ j, ∃ hj1 : b₂ ≤ j, ∃ hj2 : j ≤ q,
          isF1Edge inH vtype (C₁.verts[j]'(by omega)) (C₁.verts[nextIdx C₁.verts.length j]'(nextIdx_lt hC1_pos)) = true ∧
          isF1PlusEdge inH inWPlus vtype (C₁.verts[j]'(by omega)) (C₁.verts[nextIdx C₁.verts.length j]'(nextIdx_lt hC1_pos)) = false := by
        refine ⟨b₂, Nat.le_refl _, hqb2, ?_⟩
        rw [C₁.rotate_getElem k₂ hk2_lt len2 hlen2_lt,
            C₁.rotate_getElem k₂ hk2_lt (nextIdx C₂.verts.length len2) (nextIdx_lt hC2_pos)] at hf2_b hp2_b
        have h1 : (k₂ + len2) % C₁.verts.length = b₂ := by
          rw [show k₂ + len2 = b₂ by omega, Nat.mod_eq_of_lt hb2_lt]
        have h2 : (k₂ + nextIdx C₂.verts.length len2) % C₁.verts.length = nextIdx C₁.verts.length b₂ := by
          rw [hL2]; have h := nextIdx_mod_add C₁.verts.length k₂ len2 (by omega) hk2_lt (by omega); rw [h, h1]
        rw [getElem_congr_idx (Nat.mod_lt _ hC1_pos) hb2_lt h1,
            getElem_congr_idx (Nat.mod_lt _ hC1_pos) (nextIdx_lt hC1_pos) h2] at hf2_b hp2_b
        exact ⟨hf2_b, hp2_b⟩
      obtain ⟨m₂, hm₂, hm2_ge, _, hm2_loc⟩ := nonH_Fm_min ctx C₁ hqb2 hqL hT2_left hT2_right hT2_ex
      exact ⟨m₁, m₂, hm₁, hm₂, by omega, hm1_loc, hm2_loc⟩
  · have hT1_ex : ∃ j, ∃ hj1 : b ≤ j, ∃ hj2 : j ≤ k₂ - 1,
        isF1Edge inH vtype (C₁.verts[j]'(by omega)) (C₁.verts[nextIdx C₁.verts.length j]'(nextIdx_lt hC1_pos)) = true ∧
        isF1PlusEdge inH inWPlus vtype (C₁.verts[j]'(by omega)) (C₁.verts[nextIdx C₁.verts.length j]'(nextIdx_lt hC1_pos)) = false :=
      ⟨b, Nat.le_refl _, by omega, hf1_b, hp1_b⟩
    obtain ⟨m₁, hm₁, _, hm1_le, hm1_loc⟩ := nonH_Fm_min ctx C₁ (by omega) (by omega) hT1_left hT1_right hT1_ex
    have hb2m1_H : H.adj (C₁.verts[b₂ - 1]'(by omega)) (C₁.verts[nextIdx C₁.verts.length (b₂ - 1)]'(nextIdx_lt hC1_pos)) := by
      have hnx : nextIdx C₁.verts.length (b₂ - 1) = b₂ := by
        dsimp [nextIdx]; simp only [show b₂ - 1 + 1 < C₁.verts.length by omega, ↓reduceIte]; omega
      rw [getElem_congr_idx (nextIdx_lt hC1_pos) hb2_lt hnx]
      have h_pre := hC2_H (len2 - 1) (by omega)
      rw [C₁.rotate_getElem k₂ hk2_lt (len2 - 1) (by rw [hL2]; omega),
          C₁.rotate_getElem k₂ hk2_lt (len2 - 1 + 1) (by rw [hL2]; omega)] at h_pre
      have h1 : (k₂ + (len2 - 1)) % C₁.verts.length = b₂ - 1 := by
        have hlen2_eq : k₂ + (len2 - 1) = b₂ - 1 := by dsimp [len2]; omega
        rw [hlen2_eq, Nat.mod_eq_of_lt (by omega)]
      have h2 : (k₂ + (len2 - 1 + 1)) % C₁.verts.length = b₂ := by
        have hlen2_eq : k₂ + (len2 - 1 + 1) = b₂ := by dsimp [len2]; omega
        rw [hlen2_eq, Nat.mod_eq_of_lt hb2_lt]
      rw [getElem_congr_idx (Nat.mod_lt _ hC1_pos) (by omega) h1,
          getElem_congr_idx (Nat.mod_lt _ hC1_pos) hb2_lt h2] at h_pre
      exact h_pre
    obtain ⟨h_last, hh_ge, hh_le, hh_p, _⟩ :=
      last_idx (fun idx => if hidx : idx < C₁.verts.length then
        adjBool H (C₁.verts[idx]'hidx) (C₁.verts[nextIdx C₁.verts.length idx]'(nextIdx_lt hC1_pos))
        else false) (b₂ - 1) (C₁.verts.length - 1) (by omega)
        (by simp only [show b₂ - 1 < C₁.verts.length by omega, ↓reduceDIte, adjBool_true]; exact hb2m1_H)
    have hh_ltL1 : h_last < C₁.verts.length - 1 := by
      rcases Nat.lt_or_eq_of_le hh_le with hlt | heq
      · exact hlt
      · exfalso
        rw [heq] at hh_p
        simp only [show C₁.verts.length - 1 < C₁.verts.length by omega, ↓reduceDIte, adjBool_true] at hh_p
        exact hC1_last_nH' hh_p
    let p_last := h_last + 1
    have hp_last_ge : b₂ ≤ p_last := by omega
    have hp_last_le : p_last ≤ C₁.verts.length - 1 := by omega
    have hTlast_left : H.adj (C₁.verts[prevIdx C₁.verts.length p_last]'(prevIdx_lt hC1_pos (by omega)))
        (C₁.verts[nextIdx C₁.verts.length (prevIdx C₁.verts.length p_last)]'(nextIdx_lt hC1_pos)) := by
      have hp : prevIdx C₁.verts.length p_last = h_last := by
        simp only [prevIdx, p_last, show h_last + 1 ≠ 0 by omega, ↓reduceIte]; rfl
      rw [getElem_congr_idx (prevIdx_lt hC1_pos (by omega)) (by omega) hp,
          getElem_congr_idx (nextIdx_lt hC1_pos) (nextIdx_lt hC1_pos) (congrArg (nextIdx C₁.verts.length) hp)]
      simp only [show h_last < C₁.verts.length by omega, ↓reduceDIte, adjBool_true] at hh_p; exact hh_p
    have hTlast_right : H.adj (C₁.verts[nextIdx C₁.verts.length (C₁.verts.length - 1)]'(nextIdx_lt hC1_pos))
        (C₁.verts[nextIdx C₁.verts.length (nextIdx C₁.verts.length (C₁.verts.length - 1))]'(nextIdx_lt hC1_pos)) := by
      have hnx : nextIdx C₁.verts.length (C₁.verts.length - 1) = 0 := by
        dsimp [nextIdx]; simp only [show ¬ (C₁.verts.length - 1 + 1 < C₁.verts.length) by omega, ↓reduceIte]
      rw [getElem_congr_idx (nextIdx_lt hC1_pos) hC1_pos hnx,
          getElem_congr_idx (nextIdx_lt hC1_pos) (nextIdx_lt hC1_pos) (congrArg (nextIdx C₁.verts.length) hnx)]
      exact hC1_0_H
    have hTlast_ex : ∃ j, ∃ hj1 : p_last ≤ j, ∃ hj2 : j ≤ C₁.verts.length - 1,
        isF1Edge inH vtype (C₁.verts[j]'(by omega)) (C₁.verts[nextIdx C₁.verts.length j]'(nextIdx_lt hC1_pos)) = true ∧
        isF1PlusEdge inH inWPlus vtype (C₁.verts[j]'(by omega)) (C₁.verts[nextIdx C₁.verts.length j]'(nextIdx_lt hC1_pos)) = false := by
      refine ⟨C₁.verts.length - 1, hp_last_le, Nat.le_refl _, ?_⟩
      have hnx : nextIdx C₁.verts.length (C₁.verts.length - 1) = 0 := by
        dsimp [nextIdx]; simp only [show ¬ (C₁.verts.length - 1 + 1 < C₁.verts.length) by omega, ↓reduceIte]
      rw [getElem_congr_idx (nextIdx_lt hC1_pos) hC1_pos hnx]
      exact ⟨hf1_L, hp1_L⟩
    obtain ⟨m₂, hm₂, hm2_ge, _, hm2_loc⟩ :=
      nonH_Fm_min ctx C₁ hp_last_le (by omega) hTlast_left hTlast_right hTlast_ex
    exact ⟨m₁, m₂, hm₁, hm₂, by omega, hm1_loc, hm2_loc⟩

private theorem case3_s1 {n : Nat} (G H : SimpleGraph n) (inH inWPlus : Fin n → Bool)
    (vtype : Fin n → Fin 3) (hswell : IsSwellWithoutC G H inH vtype)
    (φH : EdgeLabeling H) (k : Int) (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    (hblk : HasEdgeSplitBlockCond G H inH inWPlus vtype φH)
    (φ : EdgeLabeling G) (M_H M₁ : Int) (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (C₁ : SimpleCycle G) {b : Nat} (hb1 : 1 ≤ b) (hb_lt : b < C₁.verts.length)
    (hC1_0_H : H.adj (C₁.verts[0]'(by have := C₁.len_ge; omega)) (C₁.verts[nextIdx C₁.verts.length 0]'(nextIdx_lt (by have := C₁.len_ge; omega))))
    (hC1_last_nH : ¬ H.adj (C₁.verts[C₁.verts.length - 1]'(by have := C₁.len_ge; omega)) (C₁.verts[0]'(by have := C₁.len_ge; omega)))
    (hb_H_prev : ∀ t (ht : t < b), H.adj (C₁.verts[t]'(by omega)) (C₁.verts[t + 1]'(by omega)))
    (hb_nH : ¬ H.adj (C₁.verts[b]'hb_lt) (C₁.verts[nextIdx C₁.verts.length b]'(nextIdx_lt (by have := C₁.len_ge; omega))))
    (htail_nH : ∀ j, b ≤ j → ∀ (hjL : j < C₁.verts.length),
      ¬ H.adj (C₁.verts[j]'hjL) (C₁.verts[nextIdx C₁.verts.length j]'(nextIdx_lt (by have := C₁.len_ge; omega)))) :
    HasTwoLocalMin C₁ φ := by
  have hL : 3 ≤ C₁.verts.length := C₁.len_ge
  have hC1_pos : 0 < C₁.verts.length := by omega
  have hT1_left : H.adj (C₁.verts[prevIdx C₁.verts.length b]'(prevIdx_lt hC1_pos hb_lt))
      (C₁.verts[nextIdx C₁.verts.length (prevIdx C₁.verts.length b)]'(nextIdx_lt hC1_pos)) := by
    have hp : prevIdx C₁.verts.length b = b - 1 := by
      dsimp [prevIdx]; simp only [show b ≠ 0 by omega, ↓reduceIte]
    have hnx : nextIdx C₁.verts.length (b - 1) = b := by
      dsimp [nextIdx]; simp only [show b - 1 + 1 < C₁.verts.length by omega, ↓reduceIte]; omega
    rw [getElem_congr_idx (prevIdx_lt hC1_pos hb_lt) (by omega) hp,
        getElem_congr_idx (nextIdx_lt hC1_pos) hb_lt (by rw [hp, hnx])]
    exact getElem_congr_idx (by omega) hb_lt (by omega : b - 1 + 1 = b) ▸ hb_H_prev (b - 1) (by omega)
  have hT1_right : H.adj (C₁.verts[nextIdx C₁.verts.length (C₁.verts.length - 1)]'(nextIdx_lt hC1_pos))
      (C₁.verts[nextIdx C₁.verts.length (nextIdx C₁.verts.length (C₁.verts.length - 1))]'(nextIdx_lt hC1_pos)) := by
    have hnx : nextIdx C₁.verts.length (C₁.verts.length - 1) = 0 := by
      dsimp [nextIdx]; simp only [show ¬ (C₁.verts.length - 1 + 1 < C₁.verts.length) by omega, ↓reduceIte]
    rw [getElem_congr_idx (nextIdx_lt hC1_pos) hC1_pos hnx,
        getElem_congr_idx (nextIdx_lt hC1_pos) (nextIdx_lt hC1_pos) (congrArg (nextIdx C₁.verts.length) hnx)]
    exact hC1_0_H
  have hA := arc_partA G H inH inWPlus vtype hswell φH k hdec φ M_H M₁ ctx C₁ b hb1 hb_lt
    hC1_last_nH hb_H_prev hb_nH
  have hAp := arc_partA_prime G H inH inWPlus vtype hswell φH k hdec hblk φ M_H M₁ ctx C₁ b hb1 hb_lt
    hC1_last_nH hb_H_prev hb_nH
  have hB := arc_partB G H inH inWPlus vtype hswell φH k hdec φ M_H M₁ ctx C₁ b hb1 hb_lt
    hC1_last_nH hb_H_prev hb_nH
  have hb_ltL1_of_F1 : isF1Edge inH vtype (C₁.verts[C₁.verts.length - 1]'(by omega)) (C₁.verts[0]'hC1_pos) = true →
      b < C₁.verts.length - 1 := by
    intro hf
    have h0_in : inH (C₁.verts[0]'hC1_pos) = true := (hswell.h_sub _ _ hC1_0_H).1
    have hL_out : inH (C₁.verts[C₁.verts.length - 1]'(by omega)) = false :=
      (F1_endpoint_info inH inWPlus vtype hf h0_in).2.1
    have hb_in : inH (C₁.verts[b]'hb_lt) = true :=
      getElem_congr_idx (by omega) hb_lt (by omega : b - 1 + 1 = b) ▸
        (hswell.h_sub _ _ (hb_H_prev (b - 1) (by omega))).2.1
    have hb_neq : b ≠ C₁.verts.length - 1 := fun heq => by
      have h1 := getElem_congr_idx hb_lt (by omega) heq ▸ hb_in
      rw [h1] at hL_out; contradiction
    omega
  rcases edge_band_of_not_H ctx (C₁.close_adj hC1_pos) hC1_last_nH with ⟨hf1, hp1⟩ | ⟨hf1, hp1⟩ | hg1 <;>
    rcases edge_band_of_not_H ctx (C₁.edge_adj b hb_lt) hb_nH with ⟨hf2, hp2⟩ | ⟨hf2, hp2⟩ | hg2
  · -- `(F₁⁻, F₁⁻)`
    by_cases hb2 : b + 2 = C₁.verts.length
    · obtain ⟨r₁, hr₁, hr1_b, hr1_loc⟩ := hAp hb2
      obtain ⟨r₂, hr₂, hr2_ge, _, hr2_loc⟩ :=
        nonH_Fm_min ctx C₁ (by omega) (by omega) hT1_left hT1_right ⟨b, Nat.le_refl _, by omega, hf2, hp2⟩
      exact ⟨r₁, r₂, hr₁, hr₂, by omega, hr1_loc, hr2_loc⟩
    · have hb_ltL1 : b < C₁.verts.length - 1 := hb_ltL1_of_F1 hf1
      have hLm1_lt : C₁.verts.length - 1 < C₁.verts.length := by omega
      have hb_loc : C₁.IsLocalMin φ b hb_lt := by
        refine ⟨?_, ?_⟩
        · have hpr : prevIdx C₁.verts.length b = b - 1 := by
            dsimp [prevIdx]; simp only [show b ≠ 0 by omega, ↓reduceIte]
          rw [C₁.edgeLabel_congr φ (prevIdx_lt hC1_pos hb_lt) (by omega) hpr]
          dsimp [SimpleCycle.edgeLabel]
          have := ctx.hFm_bounds _ _ hf2 hp2
          have hnx_b1 : nextIdx C₁.verts.length (b - 1) = b := by
            dsimp [nextIdx]; simp only [show b - 1 + 1 < C₁.verts.length by omega, ↓reduceIte]; omega
          have hH_b1 : H.adj (C₁.verts[b - 1]'(by omega)) (C₁.verts[nextIdx C₁.verts.length (b - 1)]'(nextIdx_lt hC1_pos)) :=
            getElem_congr_idx hb_lt (nextIdx_lt hC1_pos) hnx_b1.symm ▸
              (getElem_congr_idx (by omega) hb_lt (by omega : b - 1 + 1 = b) ▸ hb_H_prev (b - 1) (by omega))
          have := band_H_ge1 ctx hH_b1; omega
        · have hnx_b : nextIdx C₁.verts.length b = b + 1 := by
            dsimp [nextIdx]; simp only [show b + 1 < C₁.verts.length by omega, ↓reduceIte]
          rw [C₁.edgeLabel_congr φ (nextIdx_lt hC1_pos) (by omega) hnx_b]
          dsimp [SimpleCycle.edgeLabel]
          have := ctx.hFm_bounds _ _ hf2 hp2
          have hm := tail_mid_G1 hswell ctx C₁ htail_nH (by omega : b < b + 1) (by omega)
          have := band_G1_ge1 ctx hm.1 hm.2; omega
      have hL_loc : C₁.IsLocalMin φ (C₁.verts.length - 1) hLm1_lt := by
        refine ⟨?_, ?_⟩
        · have hpr : prevIdx C₁.verts.length (C₁.verts.length - 1) = C₁.verts.length - 2 := by
            dsimp [prevIdx]; simp only [show C₁.verts.length - 1 ≠ 0 by omega, ↓reduceIte]; omega
          rw [C₁.edgeLabel_congr φ (prevIdx_lt hC1_pos hLm1_lt) (by omega) hpr]
          have hnx_L : nextIdx C₁.verts.length (C₁.verts.length - 1) = 0 := by
            dsimp [nextIdx]; simp only [show ¬ (C₁.verts.length - 1 + 1 < C₁.verts.length) by omega, ↓reduceIte]
          rw [cycle_edgeLabel_eq_of_next C₁ φ hLm1_lt hC1_pos hnx_L]
          dsimp [SimpleCycle.edgeLabel]
          have := ctx.hFm_bounds _ _ hf1 hp1
          have hm := tail_mid_G1 hswell ctx C₁ htail_nH (by omega : b < C₁.verts.length - 2) (by omega)
          have := band_G1_ge1 ctx hm.1 hm.2; omega
        · have hnx_L : nextIdx C₁.verts.length (C₁.verts.length - 1) = 0 := by
            dsimp [nextIdx]; simp only [show ¬ (C₁.verts.length - 1 + 1 < C₁.verts.length) by omega, ↓reduceIte]
          rw [C₁.edgeLabel_congr φ (nextIdx_lt hC1_pos) hC1_pos hnx_L,
              cycle_edgeLabel_eq_of_next C₁ φ hLm1_lt hC1_pos hnx_L]
          dsimp [SimpleCycle.edgeLabel]
          have := ctx.hFm_bounds _ _ hf1 hp1
          have := band_H_ge1 ctx hC1_0_H; omega
      exact ⟨b, C₁.verts.length - 1, hb_lt, hLm1_lt, by omega, hb_loc, hL_loc⟩
  · -- `(F₁⁻, F₁⁺)`
    have hr₁_ex : ∃ r₁, ∃ hr₁ : r₁ < C₁.verts.length, r₁ < b ∧ C₁.IsLocalMin φ r₁ hr₁ := by
      rcases hA with h | ⟨_, _, _, hp2', _⟩
      · exact h
      · exfalso; rw [hp2] at hp2'; exact Bool.noConfusion hp2'
    obtain ⟨r₁, hr₁, hr1_b, hr1_loc⟩ := hr₁_ex
    have hnx : nextIdx C₁.verts.length (C₁.verts.length - 1) = 0 := by
      dsimp [nextIdx]; simp only [show ¬ (C₁.verts.length - 1 + 1 < C₁.verts.length) by omega, ↓reduceIte]
    obtain ⟨r₂, hr₂, hr2_ge, _, hr2_loc⟩ :=
      nonH_Fm_min ctx C₁ (by omega) (by omega) hT1_left hT1_right
        ⟨C₁.verts.length - 1, by omega, Nat.le_refl _,
         by rw [getElem_congr_idx (nextIdx_lt hC1_pos) hC1_pos hnx]; exact hf1,
         by rw [getElem_congr_idx (nextIdx_lt hC1_pos) hC1_pos hnx]; exact hp1⟩
    exact ⟨r₁, r₂, hr₁, hr₂, by omega, hr1_loc, hr2_loc⟩
  · -- `(F₁⁻, E(G₁))`
    have hr₁_ex : ∃ r₁, ∃ hr₁ : r₁ < C₁.verts.length, r₁ < b ∧ C₁.IsLocalMin φ r₁ hr₁ := by
      rcases hA with h | ⟨_, _, hf2', _, _⟩
      · exact h
      · exact absurd (ctx.excl_F_G1 hf2' hg2) id
    obtain ⟨r₁, hr₁, hr1_b, hr1_loc⟩ := hr₁_ex
    have hnx : nextIdx C₁.verts.length (C₁.verts.length - 1) = 0 := by
      dsimp [nextIdx]; simp only [show ¬ (C₁.verts.length - 1 + 1 < C₁.verts.length) by omega, ↓reduceIte]
    obtain ⟨r₂, hr₂, hr2_ge, _, hr2_loc⟩ :=
      nonH_Fm_min ctx C₁ (by omega) (by omega) hT1_left hT1_right
        ⟨C₁.verts.length - 1, by omega, Nat.le_refl _,
         by rw [getElem_congr_idx (nextIdx_lt hC1_pos) hC1_pos hnx]; exact hf1,
         by rw [getElem_congr_idx (nextIdx_lt hC1_pos) hC1_pos hnx]; exact hp1⟩
    exact ⟨r₁, r₂, hr₁, hr₂, by omega, hr1_loc, hr2_loc⟩
  · -- `(F₁⁺, F₁⁻)`
    have hr₁_ex : ∃ r₁, ∃ hr₁ : r₁ < C₁.verts.length, r₁ < b ∧ C₁.IsLocalMin φ r₁ hr₁ := by
      rcases hA with h | ⟨_, hp1', _, _, _⟩
      · exact h
      · exfalso; rw [hp1] at hp1'; exact Bool.noConfusion hp1'
    obtain ⟨r₁, hr₁, hr1_b, hr1_loc⟩ := hr₁_ex
    obtain ⟨r₂, hr₂, hr2_ge, _, hr2_loc⟩ :=
      nonH_Fm_min ctx C₁ (by omega) (by omega) hT1_left hT1_right ⟨b, Nat.le_refl _, by omega, hf2, hp2⟩
    exact ⟨r₁, r₂, hr₁, hr₂, by omega, hr1_loc, hr2_loc⟩
  · -- `(F₁⁺, F₁⁺)`
    have hB' := hB (fun h => by rw [hp1] at h; exact Bool.noConfusion h.2)
      (fun h => by rw [hp2] at h; exact Bool.noConfusion h.2)
    by_cases hb2 : b + 2 = C₁.verts.length
    · obtain ⟨r₁, r₂, hr₁, hr₂, _, _, hne, hr1_loc, hr2_loc⟩ :=
        arc_partB_Fp_Fp G H inH inWPlus vtype hswell φH hblk φ M_H M₁ ctx C₁ b hb1 hb_lt hb_H_prev hb2 hf1 hp1 hf2 hp2
      exact ⟨r₁, r₂, hr₁, hr₂, hne, hr1_loc, hr2_loc⟩
    · have hr₁_ex : ∃ r₁, ∃ hr₁ : r₁ < C₁.verts.length, r₁ < b ∧ C₁.IsLocalMin φ r₁ hr₁ := by
        rcases hB' with ⟨r₁, _, hr₁, _, hr1_b, _, _, h1, _⟩ | ⟨h1, _, _⟩
        · exact ⟨r₁, hr₁, hr1_b, h1⟩
        · exact h1
      obtain ⟨r₁, hr₁, hr1_b, hr1_loc⟩ := hr₁_ex
      have hb_ltL1 : b < C₁.verts.length - 1 := hb_ltL1_of_F1 hf1
      have hleft_Fp : M_H + M₁ + 1 ≤ C₁.edgeLabel φ (prevIdx C₁.verts.length (b + 1)) (prevIdx_lt hC1_pos (by omega)) := by
        have hp : prevIdx C₁.verts.length (b + 1) = b := by
          simp only [prevIdx, show b + 1 ≠ 0 by omega, ↓reduceIte]; rfl
        rw [C₁.edgeLabel_congr φ (prevIdx_lt hC1_pos (by omega)) hb_lt hp]
        dsimp [SimpleCycle.edgeLabel]; have := ctx.hFp_bounds _ _ hf2 hp2; have := ctx.hM_H_pos; omega
      have hright_Fp : M_H + M₁ + 1 ≤ C₁.edgeLabel φ (nextIdx C₁.verts.length (C₁.verts.length - 2)) (nextIdx_lt hC1_pos) := by
        have hnx : nextIdx C₁.verts.length (C₁.verts.length - 2) = C₁.verts.length - 1 := by
          dsimp [nextIdx]; simp only [show C₁.verts.length - 2 + 1 < C₁.verts.length by omega, ↓reduceIte]; omega
        rw [C₁.edgeLabel_congr φ (nextIdx_lt hC1_pos) (by omega) hnx]
        have hnx_L : nextIdx C₁.verts.length (C₁.verts.length - 1) = 0 := by
          dsimp [nextIdx]; simp only [show ¬ (C₁.verts.length - 1 + 1 < C₁.verts.length) by omega, ↓reduceIte]
        rw [cycle_edgeLabel_eq_of_next C₁ φ (by omega) hC1_pos hnx_L]
        have := ctx.hFp_bounds _ _ hf1 hp1; have := ctx.hM_H_pos; omega
      obtain ⟨r₂, hr₂, hr2_ge, _, hr2_loc⟩ :=
        min_G1_run ctx C₁ (by omega : b + 1 ≤ C₁.verts.length - 2) (by omega)
          (fun j hj1 hj2 => tail_mid_G1 hswell ctx C₁ htail_nH (by omega) (by omega)) hleft_Fp hright_Fp
      exact ⟨r₁, r₂, hr₁, hr₂, by omega, hr1_loc, hr2_loc⟩
  · -- `(F₁⁺, E(G₁))`
    have hB' := hB (fun h => by rw [hp1] at h; exact Bool.noConfusion h.2)
      (fun h => ctx.excl_F_G1 h.1 hg2)
    rcases hB' with ⟨r₁, r₂, hr₁, hr₂, _, _, hne, hr1_loc, hr2_loc⟩ | ⟨⟨r₁, hr₁, hr1_b, hr1_loc⟩, _, hHpb⟩
    · exact ⟨r₁, r₂, hr₁, hr₂, hne, hr1_loc, hr2_loc⟩
    · have hleft_Hp : M_H + M₁ + 1 ≤ C₁.edgeLabel φ (prevIdx C₁.verts.length b) (prevIdx_lt hC1_pos hb_lt) := by
        have hp : prevIdx C₁.verts.length b = b - 1 := by
          dsimp [prevIdx]; simp only [show b ≠ 0 by omega, ↓reduceIte]
        have hnx : nextIdx C₁.verts.length (b - 1) = b := by
          dsimp [nextIdx]; simp only [show b - 1 + 1 < C₁.verts.length by omega, ↓reduceIte]; omega
        rw [C₁.edgeLabel_congr φ (prevIdx_lt hC1_pos hb_lt) (by omega) hp,
            cycle_edgeLabel_eq_of_next C₁ φ (by omega) hb_lt hnx]
        have hadj_b1 : H.adj (C₁.verts[b - 1]'(by omega)) (C₁.verts[b]'hb_lt) :=
          getElem_congr_idx (by omega) hb_lt (by omega : b - 1 + 1 = b) ▸ hb_H_prev (b - 1) (by omega)
        exact (ctx.hHp_bounds _ _ hadj_b1 (hHpb hg2.1 hg2.2)).1
      have hb_neq : b ≠ C₁.verts.length - 1 := by
        intro heq
        have hf1' : isF1Edge inH vtype (C₁.verts[b]'hb_lt) (C₁.verts[nextIdx C₁.verts.length b]'(nextIdx_lt hC1_pos)) = true := by
          have hnx : nextIdx C₁.verts.length (C₁.verts.length - 1) = 0 := by
            dsimp [nextIdx]; simp only [show ¬ (C₁.verts.length - 1 + 1 < C₁.verts.length) by omega, ↓reduceIte]
          rw [getElem_congr_idx hb_lt (by omega) heq,
              getElem_congr_idx (nextIdx_lt hC1_pos) hC1_pos (by rw [heq, hnx])]
          exact hf1
        exact ctx.excl_F_G1 hf1' hg2
      have hright_Fp : M_H + M₁ + 1 ≤ C₁.edgeLabel φ (nextIdx C₁.verts.length (C₁.verts.length - 2)) (nextIdx_lt hC1_pos) := by
        have hnx : nextIdx C₁.verts.length (C₁.verts.length - 2) = C₁.verts.length - 1 := by
          dsimp [nextIdx]; simp only [show C₁.verts.length - 2 + 1 < C₁.verts.length by omega, ↓reduceIte]; omega
        rw [C₁.edgeLabel_congr φ (nextIdx_lt hC1_pos) (by omega) hnx]
        have hnx_L : nextIdx C₁.verts.length (C₁.verts.length - 1) = 0 := by
          dsimp [nextIdx]; simp only [show ¬ (C₁.verts.length - 1 + 1 < C₁.verts.length) by omega, ↓reduceIte]
        rw [cycle_edgeLabel_eq_of_next C₁ φ (by omega) hC1_pos hnx_L]
        have := ctx.hFp_bounds _ _ hf1 hp1; have := ctx.hM_H_pos; omega
      obtain ⟨r₂, hr₂, hr2_ge, _, hr2_loc⟩ :=
        min_G1_run ctx C₁ (by omega : b ≤ C₁.verts.length - 2) (by omega)
          (fun j hj1 hj2 => by
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hgt
            · exact hg2
            · exact tail_mid_G1 hswell ctx C₁ htail_nH hgt (by omega))
          hleft_Hp hright_Fp
      exact ⟨r₁, r₂, hr₁, hr₂, by omega, hr1_loc, hr2_loc⟩
  · -- `(E(G₁), F₁⁻)`
    have hr₁_ex : ∃ r₁, ∃ hr₁ : r₁ < C₁.verts.length, r₁ < b ∧ C₁.IsLocalMin φ r₁ hr₁ := by
      rcases hA with h | ⟨hf1', _, _, _, _⟩
      · exact h
      · exact absurd (ctx.excl_F_G1 hf1' hg1) id
    obtain ⟨r₁, hr₁, hr1_b, hr1_loc⟩ := hr₁_ex
    obtain ⟨r₂, hr₂, hr2_ge, _, hr2_loc⟩ :=
      nonH_Fm_min ctx C₁ (by omega) (by omega) hT1_left hT1_right ⟨b, Nat.le_refl _, by omega, hf2, hp2⟩
    exact ⟨r₁, r₂, hr₁, hr₂, by omega, hr1_loc, hr2_loc⟩
  · -- `(E(G₁), F₁⁺)`
    have hB' := hB (fun h => ctx.excl_F_G1 h.1 hg1)
      (fun h => by rw [hp2] at h; exact Bool.noConfusion h.2)
    rcases hB' with ⟨r₁, r₂, hr₁, hr₂, _, _, hne, hr1_loc, hr2_loc⟩ | ⟨⟨r₁, hr₁, hr1_b, hr1_loc⟩, hHp0, _⟩
    · exact ⟨r₁, r₂, hr₁, hr₂, hne, hr1_loc, hr2_loc⟩
    · have hb_neq : b ≠ C₁.verts.length - 1 := by
        intro heq
        have hf2' : isF1Edge inH vtype (C₁.verts[C₁.verts.length - 1]'(by omega)) (C₁.verts[0]'hC1_pos) = true := by
          have hnx : nextIdx C₁.verts.length (C₁.verts.length - 1) = 0 := by
            dsimp [nextIdx]; simp only [show ¬ (C₁.verts.length - 1 + 1 < C₁.verts.length) by omega, ↓reduceIte]
          have hnx_b : nextIdx C₁.verts.length b = 0 := by rw [heq, hnx]
          rw [getElem_congr_idx (by omega) hb_lt heq.symm,
              getElem_congr_idx hC1_pos (nextIdx_lt hC1_pos) hnx_b.symm]
          exact hf2
        exact ctx.excl_F_G1 hf2' hg1
      have hleft_Fp : M_H + M₁ + 1 ≤ C₁.edgeLabel φ (prevIdx C₁.verts.length (b + 1)) (prevIdx_lt hC1_pos (by omega)) := by
        have hp : prevIdx C₁.verts.length (b + 1) = b := by
          simp only [prevIdx, show b + 1 ≠ 0 by omega, ↓reduceIte]; rfl
        rw [C₁.edgeLabel_congr φ (prevIdx_lt hC1_pos (by omega)) hb_lt hp]
        dsimp [SimpleCycle.edgeLabel]; have := ctx.hFp_bounds _ _ hf2 hp2; have := ctx.hM_H_pos; omega
      have hright_Hp : M_H + M₁ + 1 ≤ C₁.edgeLabel φ (nextIdx C₁.verts.length (C₁.verts.length - 1)) (nextIdx_lt hC1_pos) := by
        have hnx_L : nextIdx C₁.verts.length (C₁.verts.length - 1) = 0 := by
          dsimp [nextIdx]; simp only [show ¬ (C₁.verts.length - 1 + 1 < C₁.verts.length) by omega, ↓reduceIte]
        have hnx_0 : nextIdx C₁.verts.length 0 = 1 := by
          dsimp [nextIdx]; simp only [show (0 : Nat) + 1 < C₁.verts.length by omega, ↓reduceIte]
        rw [C₁.edgeLabel_congr φ (nextIdx_lt hC1_pos) hC1_pos hnx_L,
            cycle_edgeLabel_eq_of_next C₁ φ hC1_pos (by omega) hnx_0]
        exact (ctx.hHp_bounds _ _ (hb_H_prev 0 hb1) (hHp0 hg1.1 hg1.2)).1
      obtain ⟨r₂, hr₂, hr2_ge, _, hr2_loc⟩ :=
        min_G1_run ctx C₁ (by omega : b + 1 ≤ C₁.verts.length - 1) (by omega)
          (fun j hj1 hj2 => by
            rcases Nat.lt_or_eq_of_le hj2 with hlt | heq
            · exact tail_mid_G1 hswell ctx C₁ htail_nH (by omega) hlt
            · have hnx_L : nextIdx C₁.verts.length j = 0 := by
                dsimp [nextIdx]; simp only [show ¬ (j + 1 < C₁.verts.length) by omega, ↓reduceIte]
              rw [getElem_congr_idx (by omega) (by omega) heq,
                  getElem_congr_idx (nextIdx_lt hC1_pos) hC1_pos hnx_L]
              exact hg1)
          hleft_Fp hright_Hp
      exact ⟨r₁, r₂, hr₁, hr₂, by omega, hr1_loc, hr2_loc⟩
  · -- `(E(G₁), E(G₁))`
    have hB' := hB (fun h => ctx.excl_F_G1 h.1 hg1) (fun h => ctx.excl_F_G1 h.1 hg2)
    rcases hB' with ⟨r₁, r₂, hr₁, hr₂, _, _, hne, hr1_loc, hr2_loc⟩ | ⟨⟨r₁, hr₁, hr1_b, hr1_loc⟩, hHp0, hHpb⟩
    · exact ⟨r₁, r₂, hr₁, hr₂, hne, hr1_loc, hr2_loc⟩
    · have hleft_Hp : M_H + M₁ + 1 ≤ C₁.edgeLabel φ (prevIdx C₁.verts.length b) (prevIdx_lt hC1_pos hb_lt) := by
        have hp : prevIdx C₁.verts.length b = b - 1 := by
          dsimp [prevIdx]; simp only [show b ≠ 0 by omega, ↓reduceIte]
        have hnx : nextIdx C₁.verts.length (b - 1) = b := by
          dsimp [nextIdx]; simp only [show b - 1 + 1 < C₁.verts.length by omega, ↓reduceIte]; omega
        rw [C₁.edgeLabel_congr φ (prevIdx_lt hC1_pos hb_lt) (by omega) hp,
            cycle_edgeLabel_eq_of_next C₁ φ (by omega) hb_lt hnx]
        have hadj_b1 : H.adj (C₁.verts[b - 1]'(by omega)) (C₁.verts[b]'hb_lt) :=
          getElem_congr_idx (by omega) hb_lt (by omega : b - 1 + 1 = b) ▸ hb_H_prev (b - 1) (by omega)
        exact (ctx.hHp_bounds _ _ hadj_b1 (hHpb hg2.1 hg2.2)).1
      have hright_Hp : M_H + M₁ + 1 ≤ C₁.edgeLabel φ (nextIdx C₁.verts.length (C₁.verts.length - 1)) (nextIdx_lt hC1_pos) := by
        have hnx_L : nextIdx C₁.verts.length (C₁.verts.length - 1) = 0 := by
          dsimp [nextIdx]; simp only [show ¬ (C₁.verts.length - 1 + 1 < C₁.verts.length) by omega, ↓reduceIte]
        have hnx_0 : nextIdx C₁.verts.length 0 = 1 := by
          dsimp [nextIdx]; simp only [show (0 : Nat) + 1 < C₁.verts.length by omega, ↓reduceIte]
        rw [C₁.edgeLabel_congr φ (nextIdx_lt hC1_pos) hC1_pos hnx_L,
            cycle_edgeLabel_eq_of_next C₁ φ hC1_pos (by omega) hnx_0]
        exact (ctx.hHp_bounds _ _ (hb_H_prev 0 hb1) (hHp0 hg1.1 hg1.2)).1
      obtain ⟨r₂, hr₂, hr2_ge, _, hr2_loc⟩ :=
        min_G1_run ctx C₁ (by omega : b ≤ C₁.verts.length - 1) (by omega)
          (fun j hj1 hj2 => by
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hgt
            · exact hg2
            · rcases Nat.lt_or_eq_of_le hj2 with hlt | heq
              · exact tail_mid_G1 hswell ctx C₁ htail_nH hgt hlt
              · have hnx_L : nextIdx C₁.verts.length j = 0 := by
                  dsimp [nextIdx]; simp only [show ¬ (j + 1 < C₁.verts.length) by omega, ↓reduceIte]
                rw [getElem_congr_idx (by omega) (by omega) heq,
                    getElem_congr_idx (nextIdx_lt hC1_pos) hC1_pos hnx_L]
                exact hg1)
          hleft_Hp hright_Hp
      exact ⟨r₁, r₂, hr₁, hr₂, by omega, hr1_loc, hr2_loc⟩

private theorem edgeSplitType2_cycles_two_minima {n : Nat} (G H : SimpleGraph n) (inH inWPlus : Fin n → Bool)
    (vtype : Fin n → Fin 3) (hswell : IsSwellWithoutC G H inH vtype)
    (φH : EdgeLabeling H) (hgoodH : IsGood H φH) (k : Int)
    (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    (φ₁ : EdgeLabeling (G.induced (fun v => inG1 inH vtype v = true)))
    (hgood₁ : IsGood (G.induced (fun v => inG1 inH vtype v = true)) φ₁)
    (hblk : HasEdgeSplitBlockCond G H inH inWPlus vtype φH)
    (φ : EdgeLabeling G) (M_H M₁ s1 : Int)
    (ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁)
    (hG1_val : ∀ u v, inG1 inH vtype u = true → inG1 inH vtype v = true →
      φ.val u v = φ₁.val u v + s1) :
    ∀ C : SimpleCycle G, HasTwoLocalMin C φ := by
  intro C
  let G₁ := G.induced (fun v => inG1 inH vtype v = true)
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  by_cases hall_G1 : ∀ v ∈ C.verts, inG1 inH vtype v = true
  · let C₁ : SimpleCycle G₁ :=
      { verts := C.verts
        len_ge := C.len_ge
        nodup := C.nodup
        adjChain := by
          have hne : C.verts ≠ [] := by intro h0; rw [h0] at hL; simp at hL
          apply isAdjChain_of_get hne
          intro i hi
          exact ⟨hall_G1 _ (List.getElem_mem _), hall_G1 _ (List.getElem_mem _), isAdjChain_get C.adjChain i hi⟩
        close_adj := fun h =>
          ⟨hall_G1 _ (List.getElem_mem _), hall_G1 _ (List.getElem_mem _), C.close_adj h⟩ }
    obtain ⟨i, j, hi, hj, hne, hmi, hmj⟩ := cycles_two_minima_of_good hgood₁ C₁
    refine ⟨i, j, hi, hj, hne, ?_, ?_⟩
    · dsimp [SimpleCycle.IsLocalMin, SimpleCycle.edgeLabel, C₁] at hmi ⊢
      rw [hG1_val _ _ (hall_G1 _ (List.getElem_mem _)) (hall_G1 _ (List.getElem_mem _)),
          hG1_val _ _ (hall_G1 _ (List.getElem_mem _)) (hall_G1 _ (List.getElem_mem _)),
          hG1_val _ _ (hall_G1 _ (List.getElem_mem _)) (hall_G1 _ (List.getElem_mem _))]
      exact ⟨by omega, by omega⟩
    · dsimp [SimpleCycle.IsLocalMin, SimpleCycle.edgeLabel, C₁] at hmj ⊢
      rw [hG1_val _ _ (hall_G1 _ (List.getElem_mem _)) (hall_G1 _ (List.getElem_mem _)),
          hG1_val _ _ (hall_G1 _ (List.getElem_mem _)) (hall_G1 _ (List.getElem_mem _)),
          hG1_val _ _ (hall_G1 _ (List.getElem_mem _)) (hall_G1 _ (List.getElem_mem _))]
      exact ⟨by omega, by omega⟩
  · by_cases hall_H : ∀ i (hi : i < C.verts.length),
        H.adj (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt hL_pos))
    · let CH : SimpleCycle H :=
        { verts := C.verts
          len_ge := C.len_ge
          nodup := C.nodup
          adjChain := by
            have hne : C.verts ≠ [] := by intro h0; rw [h0] at hL; simp at hL
            apply isAdjChain_of_get hne
            intro i hi
            have hnx : nextIdx C.verts.length i = i + 1 := by
              dsimp [nextIdx]; simp only [hi, ↓reduceIte]
            exact getElem_congr_idx _ _ hnx ▸ hall_H i (by omega)
          close_adj := fun h => by
            have hnx : nextIdx C.verts.length (C.verts.length - 1) = 0 := by
              dsimp [nextIdx]; simp only [show ¬ (C.verts.length - 1 + 1 < C.verts.length) by omega, ↓reduceIte]
            exact getElem_congr_idx _ _ hnx ▸ hall_H (C.verts.length - 1) (by omega) }
      obtain ⟨i, j, hi, hj, hne, hmi, hmj⟩ := cycles_two_minima_of_good hgoodH CH
      refine ⟨i, j, hi, hj, hne, ?_, ?_⟩
      · dsimp [SimpleCycle.IsLocalMin, SimpleCycle.edgeLabel] at hmi ⊢
        exact ⟨(ctx.hH_order _ _ _ _ (hall_H i hi) (hall_H _ _)).mp hmi.1,
               (ctx.hH_order _ _ _ _ (hall_H i hi) (hall_H _ _)).mp hmi.2⟩
      · dsimp [SimpleCycle.IsLocalMin, SimpleCycle.edgeLabel] at hmj ⊢
        exact ⟨(ctx.hH_order _ _ _ _ (hall_H j hj) (hall_H _ _)).mp hmj.1,
               (ctx.hH_order _ _ _ _ (hall_H j hj) (hall_H _ _)).mp hmj.2⟩
    · have hex_nH : ∃ i, ∃ hi : i < C.verts.length,
          ¬ H.adj (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt hL_pos)) :=
        Classical.byContradiction fun hno =>
          hall_H (fun i hi => Classical.byContradiction fun hn => hno ⟨i, hi, hn⟩)
      have hex_H : ∃ i, ∃ hi : i < C.verts.length,
          H.adj (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt hL_pos)) := by
        refine Classical.byContradiction fun hno_H => ?_
        have hnoF : ∀ i (hi : i < C.verts.length),
            isF1Edge inH vtype (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt hL_pos)) = false := by
          intro i hi
          cases hf : isF1Edge inH vtype (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt hL_pos))
          · rfl
          · exfalso
            simp only [isF1Edge, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hf
            rcases hf with ⟨⟨ha_out, hw_in⟩, hw_t1⟩ | ⟨⟨ha_out, hw_in⟩, hw_t1⟩
            · let j := nextIdx C.verts.length i
              have hj : j < C.verts.length := nextIdx_lt hL_pos
              have hadj_ja : G.adj (C.verts[i]'hi) (C.verts[j]'hj) := C.edge_adj i hi
              have hadj_jn : G.adj (C.verts[j]'hj) (C.verts[nextIdx C.verts.length j]'(nextIdx_lt hL_pos)) := C.edge_adj j hj
              have hn_in : inH (C.verts[nextIdx C.verts.length j]'(nextIdx_lt hL_pos)) = true := by
                cases hni : inH (C.verts[nextIdx C.verts.length j]'(nextIdx_lt hL_pos))
                · exfalso
                  have heq := hswell.t1_le1_ext (C.verts[j]'hj) (C.verts[i]'hi)
                    (C.verts[nextIdx C.verts.length j]'(nextIdx_lt hL_pos))
                    hw_in hw_t1 ha_out hni hadj_ja (G.symm hadj_jn)
                  have hinj := nodup_getElem_inj C.nodup hi (nextIdx_lt hL_pos) heq
                  dsimp [j, nextIdx] at hinj
                  by_cases hi1 : i + 1 < C.verts.length
                  · by_cases hi2 : i + 1 + 1 < C.verts.length
                    · simp only [hi1, hi2, ↓reduceIte] at hinj; omega
                    · simp only [hi1, hi2, ↓reduceIte] at hinj; omega
                  · exfalso
                    simp only [hi1, ↓reduceIte, show (0 : Nat) + 1 < C.verts.length by omega] at hinj
                    omega
                · rfl
              exact hno_H ⟨j, hj, hswell.h_induced_V01 _ _ hw_in hn_in (Or.inl (by rw [hw_t1]; decide)) hadj_jn⟩
            · let p := prevIdx C.verts.length i
              have hp : p < C.verts.length := prevIdx_lt hL_pos hi
              have hnx_p : nextIdx C.verts.length p = i := by
                dsimp [p, nextIdx, prevIdx]
                by_cases hi0 : i = 0
                · subst hi0; simp only [↓reduceIte, show ¬ (C.verts.length - 1 + 1 < C.verts.length) by omega]
                · simp only [hi0, ↓reduceIte, show i - 1 + 1 < C.verts.length by omega]; omega
              have hadj_pi : G.adj (C.verts[p]'hp) (C.verts[i]'hi) :=
                getElem_congr_idx (nextIdx_lt hL_pos) hi hnx_p ▸ C.edge_adj p hp
              have hadj_ia : G.adj (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt hL_pos)) := C.edge_adj i hi
              have hp_in : inH (C.verts[p]'hp) = true := by
                cases hpi : inH (C.verts[p]'hp)
                · exfalso
                  have heq := hswell.t1_le1_ext (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt hL_pos))
                    (C.verts[p]'hp) hw_in hw_t1 ha_out hpi (G.symm hadj_ia) hadj_pi
                  have hinj := nodup_getElem_inj C.nodup (nextIdx_lt hL_pos) hp heq
                  dsimp [p, nextIdx, prevIdx] at hinj
                  by_cases hi0 : i = 0
                  · simp only [hi0, ↓reduceIte, show (0 : Nat) + 1 < C.verts.length by omega] at hinj; omega
                  · by_cases hi1 : i + 1 < C.verts.length
                    · simp only [hi0, hi1, ↓reduceIte] at hinj; omega
                    · simp only [hi0, hi1, ↓reduceIte] at hinj; omega
                · rfl
              have hH_pi : H.adj (C.verts[p]'hp) (C.verts[i]'hi) :=
                hswell.h_induced_V01 _ _ hp_in hw_in (Or.inr (by rw [hw_t1]; decide)) hadj_pi
              exact hno_H ⟨p, hp, getElem_congr_idx hi (nextIdx_lt hL_pos) hnx_p.symm ▸ hH_pi⟩
        exact hall_G1 fun v hv => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
          rcases ctx.classify (C.edge_adj i hi) with hf | hg | hh
          · rw [hnoF i hi] at hf; contradiction
          · exact hg.1
          · exact absurd hh (fun h => hno_H ⟨i, hi, h⟩)
      obtain ⟨iG, hiG, hiG_nH⟩ := hex_nH
      obtain ⟨iH, hiH, hiH_H⟩ := hex_H
      let C0 := C.rotate iG hiG
      have hL0 : C0.verts.length = C.verts.length := C.rotate_length iG hiG
      have hC0_pos : 0 < C0.verts.length := by rw [hL0]; exact hL_pos
      have hC0_0_nH : ¬ H.adj (C0.verts[0]'hC0_pos) (C0.verts[nextIdx C0.verts.length 0]'(nextIdx_lt hC0_pos)) := by
        rw [C.rotate_getElem iG hiG 0 hC0_pos,
            C.rotate_getElem iG hiG (nextIdx C0.verts.length 0) (nextIdx_lt hC0_pos)]
        have h1 : (iG + 0) % C.verts.length = iG := by rw [Nat.add_zero, Nat.mod_eq_of_lt hiG]
        have h2 : (iG + nextIdx C0.verts.length 0) % C.verts.length = nextIdx C.verts.length iG := by
          rw [hL0]; have h := nextIdx_mod_add C.verts.length iG 0 (by omega) hiG hL_pos; rw [h1] at h; exact h
        rw [getElem_congr_idx (Nat.mod_lt _ hL_pos) hiG h1,
            getElem_congr_idx (Nat.mod_lt _ hL_pos) (nextIdx_lt hL_pos) h2]
        exact hiG_nH
      have hC0_exH : ∃ t, ∃ ht : t < C0.verts.length,
          H.adj (C0.verts[t]'ht) (C0.verts[nextIdx C0.verts.length t]'(nextIdx_lt hC0_pos)) := by
        let t := (C.verts.length + iH - iG) % C.verts.length
        have ht : t < C0.verts.length := by rw [hL0]; exact Nat.mod_lt _ hL_pos
        have htC : t < C.verts.length := by rw [← hL0]; exact ht
        refine ⟨t, ht, ?_⟩
        rw [C.rotate_getElem iG hiG t ht,
            C.rotate_getElem iG hiG (nextIdx C0.verts.length t) (nextIdx_lt hC0_pos)]
        have hmod_t : (iG + t) % C.verts.length = iH := by
          dsimp [t]
          by_cases hle : iG ≤ iH
          · have hsub : (C.verts.length + iH - iG) % C.verts.length = iH - iG := by
              rw [show C.verts.length + iH - iG = C.verts.length + (iH - iG) by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hsub, show iG + (iH - iG) = iH by omega, Nat.mod_eq_of_lt hiH]
          · have hsub : (C.verts.length + iH - iG) % C.verts.length = C.verts.length + iH - iG :=
              Nat.mod_eq_of_lt (by omega)
            rw [hsub, show iG + (C.verts.length + iH - iG) = C.verts.length + iH by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt hiH]
        have hmod_nt : (iG + nextIdx C0.verts.length t) % C.verts.length = nextIdx C.verts.length iH := by
          rw [hL0]; have h := nextIdx_mod_add C.verts.length iG t (by omega) hiG htC; rw [h, hmod_t]
        rw [getElem_congr_idx (Nat.mod_lt _ hL_pos) hiH hmod_t,
            getElem_congr_idx (Nat.mod_lt _ hL_pos) (nextIdx_lt hL_pos) hmod_nt]
        exact hiH_H
      obtain ⟨tH, htH, htH_H⟩ := hC0_exH
      have htH_pos : 1 ≤ tH := by
        rcases Nat.eq_zero_or_pos tH with rfl | hpos
        · exfalso; exact hC0_0_nH htH_H
        · exact hpos
      obtain ⟨kH, hkH1, hkH2, hkH_p, hkH_min⟩ :=
        first_idx (fun idx => if hidx : idx < C0.verts.length then
          adjBool H (C0.verts[idx]'hidx) (C0.verts[nextIdx C0.verts.length idx]'(nextIdx_lt hC0_pos))
          else false) 1 tH htH_pos (by simp only [htH, ↓reduceDIte, adjBool_true]; exact htH_H)
      have hkH_lt : kH < C0.verts.length := by omega
      let C₁ := C0.rotate kH hkH_lt
      have hC1_eq : C₁.verts.length = C0.verts.length := C0.rotate_length kH hkH_lt
      have hL1 : C₁.verts.length = C.verts.length := by rw [hC1_eq, hL0]
      have hC1_pos : 0 < C₁.verts.length := by omega
      have hC1_0_H : H.adj (C₁.verts[0]'hC1_pos) (C₁.verts[nextIdx C₁.verts.length 0]'(nextIdx_lt hC1_pos)) := by
        rw [C0.rotate_getElem kH hkH_lt 0 hC1_pos,
            C0.rotate_getElem kH hkH_lt (nextIdx C₁.verts.length 0) (nextIdx_lt hC1_pos)]
        have h1 : (kH + 0) % C0.verts.length = kH := by rw [Nat.add_zero, Nat.mod_eq_of_lt hkH_lt]
        have h2 : (kH + nextIdx C₁.verts.length 0) % C0.verts.length = nextIdx C0.verts.length kH := by
          rw [hC1_eq]; have h := nextIdx_mod_add C0.verts.length kH 0 (by rw [hL0]; omega) hkH_lt hC0_pos
          rw [h1] at h; exact h
        rw [getElem_congr_idx (Nat.mod_lt _ hC0_pos) hkH_lt h1,
            getElem_congr_idx (Nat.mod_lt _ hC0_pos) (nextIdx_lt hC0_pos) h2]
        simp only [hkH_lt, ↓reduceDIte, adjBool_true] at hkH_p; exact hkH_p
      have hC1_last_nH : ¬ H.adj (C₁.verts[C₁.verts.length - 1]'(by omega)) (C₁.verts[0]'hC1_pos) := by
        rw [C0.rotate_getElem kH hkH_lt (C₁.verts.length - 1) (Nat.sub_lt hC1_pos Nat.one_pos),
            C0.rotate_getElem kH hkH_lt 0 hC1_pos]
        have h1 : (kH + (C₁.verts.length - 1)) % C0.verts.length = kH - 1 := by
          rw [hC1_eq]
          have hsub : kH + (C0.verts.length - 1) = C0.verts.length + (kH - 1) := by rw [hL0]; omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by rw [hL0]; omega)]
        have h2 : (kH + 0) % C0.verts.length = nextIdx C0.verts.length (kH - 1) := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt hkH_lt]
          dsimp [nextIdx]; simp only [show kH - 1 + 1 < C0.verts.length by omega, ↓reduceIte]; omega
        rw [getElem_congr_idx (Nat.mod_lt _ hC0_pos) (by omega) h1,
            getElem_congr_idx (Nat.mod_lt _ hC0_pos) (nextIdx_lt hC0_pos) h2]
        rcases Nat.eq_or_lt_of_le hkH1 with h1eq | hgt
        · have hkm1 : kH - 1 = 0 := by omega
          rw [getElem_congr_idx (by omega) hC0_pos hkm1,
              getElem_congr_idx (nextIdx_lt hC0_pos) (nextIdx_lt hC0_pos) (congrArg (nextIdx C0.verts.length) hkm1)]
          exact hC0_0_nH
        · have hf := hkH_min (kH - 1) (by omega) (by omega)
          simp only [show kH - 1 < C0.verts.length by omega, ↓reduceDIte, adjBool_false] at hf; exact hf
      have hC1_last_nH' : ¬ H.adj (C₁.verts[C₁.verts.length - 1]'(by omega))
          (C₁.verts[nextIdx C₁.verts.length (C₁.verts.length - 1)]'(nextIdx_lt hC1_pos)) := by
        have hnx : nextIdx C₁.verts.length (C₁.verts.length - 1) = 0 := by
          dsimp [nextIdx]; simp only [show ¬ (C₁.verts.length - 1 + 1 < C₁.verts.length) by omega, ↓reduceIte]
        rw [getElem_congr_idx (nextIdx_lt hC1_pos) hC1_pos hnx]; exact hC1_last_nH
      obtain ⟨b, hb1, hble, hb_p, hb_min⟩ :=
        first_idx (fun idx => if hidx : idx < C₁.verts.length then
          !(adjBool H (C₁.verts[idx]'hidx) (C₁.verts[nextIdx C₁.verts.length idx]'(nextIdx_lt hC1_pos)))
          else false) 1 (C₁.verts.length - 1) (by omega)
          (by simp only [show C₁.verts.length - 1 < C₁.verts.length by omega, ↓reduceDIte,
                Bool.not_eq_true', adjBool_false]; exact hC1_last_nH')
      have hb_lt : b < C₁.verts.length := by omega
      have hb_H_prev : ∀ t (ht : t < b), H.adj (C₁.verts[t]'(by omega)) (C₁.verts[t + 1]'(by omega)) := by
        intro t ht
        have hnx : nextIdx C₁.verts.length t = t + 1 := by
          dsimp [nextIdx]; simp only [show t + 1 < C₁.verts.length by omega, ↓reduceIte]
        rcases Nat.eq_zero_or_pos t with rfl | hpos
        · rw [← getElem_congr_idx (nextIdx_lt hC1_pos) (by omega) hnx]; exact hC1_0_H
        · have hf := hb_min t hpos ht
          simp only [show t < C₁.verts.length by omega, ↓reduceDIte, Bool.not_eq_false', adjBool_true] at hf
          rw [← getElem_congr_idx (nextIdx_lt hC1_pos) (by omega) hnx]; exact hf
      have hb_nH : ¬ H.adj (C₁.verts[b]'hb_lt) (C₁.verts[nextIdx C₁.verts.length b]'(nextIdx_lt hC1_pos)) := by
        simp only [hb_lt, ↓reduceDIte, Bool.not_eq_true', adjBool_false] at hb_p; exact hb_p
      apply hasTwoLocalMin_of_rotate iG hiG
      apply hasTwoLocalMin_of_rotate kH hkH_lt
      by_cases h_more_H : ∃ j', ∃ hj'1 : b ≤ j', ∃ hj'2 : j' < C₁.verts.length,
          H.adj (C₁.verts[j']'hj'2) (C₁.verts[nextIdx C₁.verts.length j']'(nextIdx_lt hC1_pos))
      · obtain ⟨j', hj'1, hj'2, hj'_H⟩ := h_more_H
        exact case3_s2 G H inH inWPlus vtype hswell φH k hdec φ M_H M₁ ctx C₁
          hb1 hb_lt hC1_0_H hC1_last_nH hC1_last_nH' hb_H_prev hb_nH hj'1 hj'2 hj'_H
      · exact case3_s1 G H inH inWPlus vtype hswell φH k hdec hblk φ M_H M₁ ctx C₁
          hb1 hb_lt hC1_0_H hC1_last_nH hb_H_prev hb_nH
          (fun j hjb hjL hH' => h_more_H ⟨j, hjb, hjL, hH'⟩)

/-- **Theorem (Candidate A: 5-Band Edge-Split Type-2 Absorption)**:
    Let `H ⊆ G` be a typed subgraph (`inH`, `vtype : Fin n → Fin 3`) satisfying
    `IsSwellWithoutC` (including `(V₀ ∪ V₁) × V(H)` inducedness), with boundary split
    `W = W⁻ ⊔ W⁺` (`inWPlus`), a Candidate A decent good edge-labeling `(φH, k)` on `H`,
    a good edge-labeling `φ₁` on `G₁ = G - (V₀ ∪ V₁)`, and the Candidate A block conditions
    `HasEdgeSplitBlockCond` (`W⁻` interior local min, `W⁺` doubly-padded 2 local mins).
    Then `G` admits a good edge-labeling via the 5-band order
    `F₁⁻ < H⁻ < E(G₁) < H⁺ < F₁⁺` (`edgeSplitType2Labeling`). -/
theorem edge_split_type2_absorption {n : Nat} (G H : SimpleGraph n) (inH inWPlus : Fin n → Bool)
    (vtype : Fin n → Fin 3)
    (hswell : IsSwellWithoutC G H inH vtype)
    (φH : EdgeLabeling H) (hgoodH : IsGood H φH) (k : Int)
    (hdec : IsEdgeSplitDecent H inH inWPlus vtype φH k)
    (φ₁ : EdgeLabeling (G.induced (fun v => inG1 inH vtype v = true)))
    (hgood₁ : IsGood (G.induced (fun v => inG1 inH vtype v = true)) φ₁)
    (hblk : HasEdgeSplitBlockCond G H inH inWPlus vtype φH) :
    HasGoodLabeling G := by
  let φ := edgeSplitType2Labeling G H inH inWPlus vtype hswell hdec.no_t2_t2 φ₁ φH k
  refine ⟨φ, good_of_cycles_two_minima ?_⟩
  let M_H := 2 * boundAbs φH + 1
  let M₁ := 2 * boundAbs φ₁ + 1
  have hM_H : 0 ≤ boundAbs φH := boundAbs_nonneg φH
  have hM₁ : 0 ≤ boundAbs φ₁ := boundAbs_nonneg φ₁
  have classify : ∀ {a b : Fin n}, G.adj a b →
      isF1Edge inH vtype a b = true ∨
      (inG1 inH vtype a = true ∧ inG1 inH vtype b = true) ∨
      H.adj a b := by
    intro a b hab
    cases ha : inH a <;> cases hb : inH b
    · exact Or.inr (Or.inl ⟨by simp [inG1, ha], by simp [inG1, hb]⟩)
    · have hne0 : vtype b ≠ 0 := fun h0 => hswell.t0_no_ext b a hb h0 ha hab
      have hfin : (vtype b).val < 3 := (vtype b).isLt
      by_cases h1 : vtype b = 1
      · exact Or.inl (by simp [isF1Edge, ha, hb, h1])
      · have h2 : vtype b = 2 := by
          apply Fin.ext; dsimp
          have hv0 : (vtype b).val ≠ 0 := fun h => hne0 (Fin.ext h)
          have hv1 : (vtype b).val ≠ 1 := fun h => h1 (Fin.ext h)
          omega
        exact Or.inr (Or.inl ⟨by simp [inG1, ha], by simp [inG1, hb, h2]⟩)
    · have hne0 : vtype a ≠ 0 := fun h0 => hswell.t0_no_ext a b ha h0 hb (G.symm hab)
      have hfin : (vtype a).val < 3 := (vtype a).isLt
      by_cases h1 : vtype a = 1
      · exact Or.inl (by simp [isF1Edge, ha, hb, h1])
      · have h2 : vtype a = 2 := by
          apply Fin.ext; dsimp
          have hv0 : (vtype a).val ≠ 0 := fun h => hne0 (Fin.ext h)
          have hv1 : (vtype a).val ≠ 1 := fun h => h1 (Fin.ext h)
          omega
        exact Or.inr (Or.inl ⟨by simp [inG1, ha, h2], by simp [inG1, hb]⟩)
    · by_cases h2 : vtype a = 2 ∧ vtype b = 2
      · exact Or.inr (Or.inl ⟨by simp [inG1, ha, h2.1], by simp [inG1, hb, h2.2]⟩)
      · have hne2 : vtype a ≠ 2 ∨ vtype b ≠ 2 := by
          by_cases ha2 : vtype a = 2
          · exact Or.inr (fun hb2 => h2 ⟨ha2, hb2⟩)
          · exact Or.inl ha2
        exact Or.inr (Or.inr (hswell.h_induced_V01 a b ha hb hne2 hab))
  have excl_F_G1 : ∀ {a b}, isF1Edge inH vtype a b = true →
      ¬ (inG1 inH vtype a = true ∧ inG1 inH vtype b = true) := by
    intro a b hf hg
    simp only [isF1Edge, inG1, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hf hg
    rcases hf with ⟨⟨_, hba⟩, hb1⟩ | ⟨⟨_, haa⟩, ha1⟩
    · rcases hg.2 with h1 | h2
      · rw [hba] at h1; contradiction
      · rw [hb1] at h2; revert h2; decide
    · rcases hg.1 with h1 | h2
      · rw [haa] at h1; contradiction
      · rw [ha1] at h2; revert h2; decide
  have excl_F_H : ∀ {a b}, isF1Edge inH vtype a b = true → ¬ H.adj a b := by
    intro a b hf hadj
    have ⟨ha, hb, _⟩ := hswell.h_sub a b hadj
    simp only [isF1Edge, ha, hb, Bool.not_true, Bool.false_and, Bool.or_self] at hf
    contradiction
  have excl_G1_H : ∀ {a b}, inG1 inH vtype a = true → inG1 inH vtype b = true → ¬ H.adj a b := by
    intro a b ha hb hadj
    have ⟨haH, hbH, _⟩ := hswell.h_sub a b hadj
    simp only [inG1, haH, hbH, Bool.not_true, Bool.false_or, decide_eq_true_eq] at ha hb
    exact hdec.no_t2_t2 a b haH hbH ha hb hadj
  have hFm_bounds : ∀ u v, isF1Edge inH vtype u v = true →
      isF1PlusEdge inH inWPlus vtype u v = false → φ.val u v ≤ -1 := fun u v hf hp => by
    have hlt := edgeCode_lt_bound n u v
    dsimp only [φ, edgeSplitType2Labeling]; simp only [hf, hp, Bool.false_eq_true, ↓reduceIte]; omega
  have hFp_bounds : ∀ u v, isF1Edge inH vtype u v = true →
      isF1PlusEdge inH inWPlus vtype u v = true → 2 * M_H + M₁ + 1 ≤ φ.val u v := fun u v hf hp => by
    have h0 := edgeCode_nonneg n u v
    dsimp only [φ, edgeSplitType2Labeling, M_H, M₁]; simp only [hf, hp, ↓reduceIte]; omega
  have hG1_bounds : ∀ u v, inG1 inH vtype u = true → inG1 inH vtype v = true →
      M_H + 1 ≤ φ.val u v ∧ φ.val u v ≤ M_H + M₁ := fun u v hu hv => by
    have hf : ¬ (isF1Edge inH vtype u v = true) := fun h => excl_F_G1 h ⟨hu, hv⟩
    have b1 := φ₁.normalize_bounds u v
    dsimp only [φ, edgeSplitType2Labeling, M_H, M₁]
    simp only [hf, hu, hv, and_self, Bool.false_eq_true, ↓reduceIte]; omega
  have hG1_val : ∀ u v, inG1 inH vtype u = true → inG1 inH vtype v = true →
      φ.val u v = φ₁.val u v + (boundAbs φ₁ + 1 + M_H) := fun u v hu hv => by
    have hf : ¬ (isF1Edge inH vtype u v = true) := fun h => excl_F_G1 h ⟨hu, hv⟩
    dsimp only [φ, edgeSplitType2Labeling, M_H, EdgeLabeling.normalize, EdgeLabeling.shift]
    simp only [hf, hu, hv, and_self, Bool.false_eq_true, ↓reduceIte]; omega
  have hHm_bounds : ∀ u v, H.adj u v → φH.val u v < k →
      1 ≤ φ.val u v ∧ φ.val u v ≤ M_H := fun u v hadj hk => by
    have hf : ¬ (isF1Edge inH vtype u v = true) := fun h => excl_F_H h hadj
    have hg : ¬ (inG1 inH vtype u = true ∧ inG1 inH vtype v = true) :=
      fun h => excl_G1_H h.1 h.2 hadj
    have bH := φH.normalize_bounds u v
    dsimp only [φ, edgeSplitType2Labeling, M_H]
    simp only [hf, hg, hk, Bool.false_eq_true, ↓reduceIte]; omega
  have hHp_bounds : ∀ u v, H.adj u v → ¬ (φH.val u v < k) →
      M_H + M₁ + 1 ≤ φ.val u v ∧ φ.val u v ≤ 2 * M_H + M₁ := fun u v hadj hnk => by
    have hf : ¬ (isF1Edge inH vtype u v = true) := fun h => excl_F_H h hadj
    have hg : ¬ (inG1 inH vtype u = true ∧ inG1 inH vtype v = true) :=
      fun h => excl_G1_H h.1 h.2 hadj
    have bH := φH.normalize_bounds u v
    dsimp only [φ, edgeSplitType2Labeling, M_H, M₁]
    simp only [hf, hg, hnk, Bool.false_eq_true, ↓reduceIte]; omega
  have hH_order : ∀ u v x y, H.adj u v → H.adj x y →
      (φH.val u v < φH.val x y ↔ φ.val u v < φ.val x y) := by
    intro u v x y huv hxy
    have hfu : ¬ (isF1Edge inH vtype u v = true) := fun h => excl_F_H h huv
    have hgu : ¬ (inG1 inH vtype u = true ∧ inG1 inH vtype v = true) :=
      fun h => excl_G1_H h.1 h.2 huv
    have hfx : ¬ (isF1Edge inH vtype x y = true) := fun h => excl_F_H h hxy
    have hgx : ¬ (inG1 inH vtype x = true ∧ inG1 inH vtype y = true) :=
      fun h => excl_G1_H h.1 h.2 hxy
    have bH_uv := φH.normalize_bounds u v
    have bH_xy := φH.normalize_bounds x y
    dsimp only [φ, edgeSplitType2Labeling, M_H, M₁, EdgeLabeling.normalize, EdgeLabeling.shift]
    simp only [hfu, hgu, hfx, hgx, Bool.false_eq_true, ↓reduceIte]
    by_cases hku : φH.val u v < k <;> by_cases hkx : φH.val x y < k
    · simp only [hku, hkx, ↓reduceIte]; omega
    · simp only [hku, hkx, ↓reduceIte]; constructor <;> intro <;> omega
    · simp only [hku, hkx, ↓reduceIte]; constructor <;> intro <;> omega
    · simp only [hku, hkx, ↓reduceIte]; omega
  let ctx : BandContext G H inH inWPlus vtype φH k φ M_H M₁ :=
    { hM_H_pos := by omega
      hM₁_pos := by omega
      classify := classify
      excl_F_G1 := excl_F_G1
      excl_F_H := excl_F_H
      excl_G1_H := excl_G1_H
      hFm_bounds := hFm_bounds
      hFp_bounds := hFp_bounds
      hG1_bounds := hG1_bounds
      hHm_bounds := hHm_bounds
      hHp_bounds := hHp_bounds
      hH_order := hH_order }
  exact edgeSplitType2_cycles_two_minima G H inH inWPlus vtype hswell φH hgoodH k hdec φ₁ hgood₁ hblk
    φ M_H M₁ (boundAbs φ₁ + 1 + M_H) ctx hG1_val

end Problem14

#print axioms Problem14.edge_split_type2_absorption
