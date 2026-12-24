/-
Lemma3.lean
Formalization of Lemma 3 (Star-Separated Cut) and the Leaf-Boundary Island Lemma
(using Lean 4.36.0 core, no Mathlib).
-/

import GoodLabeling

namespace Problem14

/-! ## Star-Separated Cut Definitions -/

/-- A partition `V₁ ⊔ V₂` defined by `inV2 : Fin n → Bool` is a 1-island if every vertex
    in `V₂` has at most one neighbor in `V₁`. -/
def IsOneIsland {n : Nat} (G : SimpleGraph n) (inV2 : Fin n → Bool) : Prop :=
  ∀ v : Fin n, inV2 v = true → ∀ a₁ a₂ : Fin n,
    inV2 a₁ = false → inV2 a₂ = false → G.adj v a₁ → G.adj v a₂ → a₁ = a₂

/-- Star-separation condition of Lemma 3: no vertex `p ∈ V₂` can reach two distinct neighbors
    `w₁ ≠ w₂ ∈ N_G(a) ∩ V₂` of the same `a ∈ V₁` along `φ₂`-increasing paths in `G[V₂]`
    (including 0-edge paths when `p = w₁` or `p = w₂`). -/
def IsStarSeparated {n : Nat} (G : SimpleGraph n) (inV2 : Fin n → Bool)
    (φ₂ : EdgeLabeling (G.induced (fun v => inV2 v = true))) : Prop :=
  ∀ a : Fin n, inV2 a = false → ∀ p w₁ w₂ : Fin n,
    inV2 p = true → inV2 w₁ = true → inV2 w₂ = true →
    G.adj a w₁ → G.adj a w₂ →
    Reachable (G.induced (fun v => inV2 v = true)) φ₂ p w₁ →
    Reachable (G.induced (fun v => inV2 v = true)) φ₂ p w₂ →
    w₁ = w₂

/-- A vertex `w ∈ V₂` is a boundary vertex of `V₂` if it has at least one neighbor in `V₁`. -/
def IsBoundaryV2 {n : Nat} (G : SimpleGraph n) (inV2 : Fin n → Bool) (w : Fin n) : Prop :=
  inV2 w = true ∧ ∃ a : Fin n, inV2 a = false ∧ G.adj w a

/-! ## General Path-Splitting Helpers -/

/-- Prefix `[P.verts[0], ..., P.verts[k]]` of an `IncPath` as an `IncPath`. -/
def IncPath.takePrefix {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G} {u v : Fin n}
    (P : IncPath G φ u v) (k : Nat) (hk : k < P.verts.length) :
    IncPath G φ u (P.verts[k]'hk) where
  verts := P.verts.take (k + 1)
  head_eq := by
    cases h : P.verts with
    | nil => simp [h] at hk
    | cons x xs =>
      have hx : x = u := head?_eq_some_of_cons (h ▸ P.head_eq)
      simp [hx]
  last_eq := by
    have hlen : (P.verts.take (k + 1)).length = k + 1 := by
      rw [List.length_take]; omega
    have hne : P.verts.take (k + 1) ≠ [] := by
      intro h0; rw [h0] at hlen; simp at hlen
    rw [List.getLast?_eq_some_getLast hne]
    congr 1
    rw [List.getLast_eq_getElem]
    rw [List.getElem_take]
    exact getElem_congr_idx _ _ (by rw [hlen]; omega)
  nodup := List.Nodup.sublist (List.take_sublist _ _) P.nodup
  adjChain := by
    have hne : P.verts.take (k + 1) ≠ [] := by
      intro h0
      have hlen : (P.verts.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
      rw [h0] at hlen; simp at hlen
    apply isAdjChain_of_get hne
    intro j hj
    have hlen : (P.verts.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
    rw [List.getElem_take, List.getElem_take]
    exact isAdjChain_get P.adjChain j (by rw [hlen] at hj; omega)
  incChain := by
    have hne : P.verts.take (k + 1) ≠ [] := by
      intro h0
      have hlen : (P.verts.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
      rw [h0] at hlen; simp at hlen
    apply isIncChain_of_get hne
    intro j hj
    have hlen : (P.verts.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
    rw [List.getElem_take, List.getElem_take, List.getElem_take]
    exact isIncChain_get P.incChain j (by rw [hlen] at hj; omega)

/-- Suffix `[P.verts[k], ..., v]` of an `IncPath` as an `IncPath`. -/
def IncPath.dropSuffix {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G} {u v : Fin n}
    (P : IncPath G φ u v) (k : Nat) (hk : k < P.verts.length) :
    IncPath G φ (P.verts[k]'hk) v where
  verts := P.verts.drop k
  head_eq := by
    have hne : P.verts.drop k ≠ [] := by
      intro h0
      have hlen : (P.verts.drop k).length = P.verts.length - k := List.length_drop
      rw [h0] at hlen; simp at hlen; omega
    cases hd : P.verts.drop k with
    | nil => exact absurd hd hne
    | cons x xs =>
      simp only [List.head?_cons]
      have h0 : (P.verts.drop k)[0]'(by rw [hd]; simp) = x := by simp [hd]
      rw [List.getElem_drop] at h0
      exact congrArg some (h0.symm.trans (getElem_congr_idx _ _ (Nat.add_zero k)))
  last_eq := by
    have hne : P.verts.drop k ≠ [] := by
      intro h0
      have hlen : (P.verts.drop k).length = P.verts.length - k := List.length_drop
      rw [h0] at hlen; simp at hlen; omega
    have hneP : P.verts ≠ [] := by intro h0; rw [h0] at hk; simp at hk
    have hv : P.verts[P.verts.length - 1]'(by omega) = v := by
      have hl := P.last_eq
      rw [List.getLast?_eq_some_getLast hneP, Option.some.injEq, List.getLast_eq_getElem] at hl
      exact hl
    rw [List.getLast?_eq_some_getLast hne]
    congr 1
    rw [List.getLast_eq_getElem, List.getElem_drop]
    have hlen : (P.verts.drop k).length = P.verts.length - k := List.length_drop
    exact (getElem_congr_idx _ _ (by rw [hlen]; omega)).trans hv
  nodup := List.Nodup.sublist (List.drop_sublist _ _) P.nodup
  adjChain := by
    have hne : P.verts.drop k ≠ [] := by
      intro h0
      have hlen : (P.verts.drop k).length = P.verts.length - k := List.length_drop
      rw [h0] at hlen; simp at hlen; omega
    apply isAdjChain_of_get hne
    intro j hj
    have hlen : (P.verts.drop k).length = P.verts.length - k := List.length_drop
    rw [List.getElem_drop, List.getElem_drop]
    have hadj := isAdjChain_get P.adjChain (k + j) (by rw [hlen] at hj; omega)
    exact (getElem_congr_idx _ _ (by omega : k + j + 1 = k + (j + 1))) ▸ hadj
  incChain := by
    have hne : P.verts.drop k ≠ [] := by
      intro h0
      have hlen : (P.verts.drop k).length = P.verts.length - k := List.length_drop
      rw [h0] at hlen; simp at hlen; omega
    apply isIncChain_of_get hne
    intro j hj
    have hlen : (P.verts.drop k).length = P.verts.length - k := List.length_drop
    rw [List.getElem_drop, List.getElem_drop, List.getElem_drop]
    have hinc := isIncChain_get P.incChain (k + j) (by rw [hlen] at hj; omega)
    rw [getElem_congr_idx _ _ (by omega : k + j + 1 = k + (j + 1)),
        getElem_congr_idx _ _ (by omega : k + j + 2 = k + (j + 2))] at hinc
    exact hinc

theorem IncPath.takePrefix_verts {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G} {u v : Fin n}
    (P : IncPath G φ u v) (k : Nat) (hk : k < P.verts.length) :
    (P.takePrefix k hk).verts = P.verts.take (k + 1) := rfl

theorem IncPath.takePrefix_length {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G} {u v : Fin n}
    (P : IncPath G φ u v) (k : Nat) (hk : k < P.verts.length) :
    (P.takePrefix k hk).verts.length = k + 1 := by
  change (P.verts.take (k + 1)).length = k + 1
  rw [List.length_take]; omega

theorem IncPath.takePrefix_getElem {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G} {u v : Fin n}
    (P : IncPath G φ u v) (k : Nat) (hk : k < P.verts.length)
    (i : Nat) (hi : i < (P.takePrefix k hk).verts.length) :
    (P.takePrefix k hk).verts[i]'hi = P.verts[i]'(by
      have hlen := P.takePrefix_length k hk; omega) := by
  have hi' : i < (P.verts.take (k + 1)).length := hi
  exact List.getElem_take (h := hi')

theorem IncPath.dropSuffix_verts {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G} {u v : Fin n}
    (P : IncPath G φ u v) (k : Nat) (hk : k < P.verts.length) :
    (P.dropSuffix k hk).verts = P.verts.drop k := rfl

theorem IncPath.dropSuffix_length {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G} {u v : Fin n}
    (P : IncPath G φ u v) (k : Nat) (hk : k < P.verts.length) :
    (P.dropSuffix k hk).verts.length = P.verts.length - k :=
  List.length_drop

theorem IncPath.dropSuffix_getElem {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G} {u v : Fin n}
    (P : IncPath G φ u v) (k : Nat) (hk : k < P.verts.length)
    (i : Nat) (hi : i < (P.dropSuffix k hk).verts.length) :
    (P.dropSuffix k hk).verts[i]'hi = P.verts[k + i]'(by
      have hlen := P.dropSuffix_length k hk; omega) := by
  have hi' : i < (P.verts.drop k).length := hi
  exact List.getElem_drop (h := hi')

/-- If an `IncPath` takes an edge `(P.verts[k], P.verts[k+1])` with label ≥ `T` and all
    edges of a subset `Low` have label `< T`, then no edge after index `k` is in `Low`. -/
theorem no_low_edge_after {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    {u v : Fin n} (P : IncPath G φ u v) (T : Int)
    {k : Nat} (hk : k + 1 < P.verts.length)
    (hge : T ≤ φ.val (P.verts[k]'(by omega)) (P.verts[k + 1]'hk))
    {j : Nat} (hj : j + 1 < P.verts.length) (hkj : k < j) :
    T < φ.val (P.verts[j]'(by omega)) (P.verts[j + 1]'hj) := by
  have hmono : ∀ d, ∀ (hd : k + d + 1 < P.verts.length), d ≥ 1 →
      φ.val (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) <
      φ.val (P.verts[k + d]'(by omega)) (P.verts[k + d + 1]'hd) := by
    intro d
    induction d with
    | zero => intro _ h1; omega
    | succ d ih =>
      intro hd h1
      by_cases hd0 : d = 0
      · subst hd0
        exact isIncChain_get P.incChain k (by omega)
      · have hprev := ih (by omega) (by omega)
        have hstep := isIncChain_get P.incChain (k + d) (by omega)
        exact Int.lt_trans hprev hstep
  have h1 := hmono (j - k) (by omega) (by omega)
  have hl1 : P.verts[k + (j - k)]'(by omega) = P.verts[j]'(by omega) :=
    getElem_congr_idx _ _ (by omega)
  have hl2 : P.verts[k + (j - k) + 1]'(by omega) = P.verts[j + 1]'hj :=
    getElem_congr_idx _ _ (by omega)
  rw [hl1, hl2] at h1
  exact Int.lt_of_le_of_lt hge h1

/-- Two distinct `IncPath`s from `u` to `v` that agree at index `1`? More generally,
    reconstruct equality of two `IncPath`s from equality of their `k`-prefixes and equality
    of their tail vertices. -/
theorem incPath_verts_of_drop_eq {α : Type} (L₁ L₂ : List α)
    (k : Nat) (htake : L₁.take k = L₂.take k) (hdrop : L₁.drop k = L₂.drop k) :
    L₁ = L₂ := by
  rw [← List.take_append_drop k L₁, ← List.take_append_drop k L₂, htake, hdrop]

/-- Any `IncPath` has positive vertex-list length. -/
theorem IncPath.length_pos {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    {u v : Fin n} (P : IncPath G φ u v) : 0 < P.verts.length := by
  cases h : P.verts with
  | nil => have := P.head_eq; rw [h] at this; simp at this
  | cons _ _ => simp

/-- In a path where `L[0] = u` and `L[L.length - 1] = v`, if `u ≠ v` then `2 ≤ L.length`. -/
theorem IncPath.length_ge_two {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    {u v : Fin n} (P : IncPath G φ u v) (hne : u ≠ v) : 2 ≤ P.verts.length := by
  cases h : P.verts with
  | nil => have := P.head_eq; rw [h] at this; simp at this
  | cons a rest =>
    cases rest with
    | nil =>
      have hh := P.head_eq; have hl := P.last_eq
      rw [h] at hh hl; simp at hh hl
      exact absurd (hh.symm.trans hl) hne
    | cons b bs => simp

/-- Helper: extract the `0`-th vertex equality from `P.head_eq`. -/
theorem IncPath.get_zero {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    {u v : Fin n} (P : IncPath G φ u v) (h0 : 0 < P.verts.length) :
    P.verts[0]'h0 = u := by
  cases P with
  | mk verts head_eq last_eq nodup adjChain incChain =>
    cases verts with
    | nil => simp at h0
    | cons x xs => simp at head_eq; simp [head_eq]

/-- Helper: extract the last vertex equality from `P.last_eq`. -/
theorem IncPath.get_last {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    {u v : Fin n} (P : IncPath G φ u v) (hl : P.verts.length - 1 < P.verts.length) :
    P.verts[P.verts.length - 1]'hl = v := by
  have hne : P.verts ≠ [] := by intro h0; rw [h0] at hl; simp at hl
  have hlast := P.last_eq
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at hlast
  exact hlast

/-- Any `IncPath` from `u` to `u` must be `[u]` (singleton) by `Nodup`. -/
theorem IncPath.eq_refl_verts {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    {u : Fin n} (P : IncPath G φ u u) : P.verts = [u] := by
  cases h : P.verts with
  | nil => have := P.head_eq; rw [h] at this; simp at this
  | cons x xs =>
    have hx : x = u := head?_eq_some_of_cons (h ▸ P.head_eq)
    cases xs with
    | nil => simp [hx]
    | cons y ys =>
      have hl := P.last_eq
      rw [h, getLast?_cons_cons] at hl
      have hmem : u ∈ y :: ys := mem_of_getLast? hl
      have hnd := P.nodup
      rw [h, List.nodup_cons] at hnd
      exact absurd (hx ▸ hmem) hnd.1

/-- An `IncPath` all of whose vertices satisfy `S` maps to an `IncPath` in `G.induced S`
    when `φ_S` agrees with `φ` on `S × S`. -/
def IncPath.toInduced {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    (S : Fin n → Prop) (φS : EdgeLabeling (G.induced S))
    (heq : ∀ {x y : Fin n}, S x → S y → G.adj x y → φS.val x y = φ.val x y)
    {u v : Fin n} (P : IncPath G φ u v)
    (hS : ∀ i (hi : i < P.verts.length), S (P.verts[i]'hi)) :
    IncPath (G.induced S) φS u v where
  verts := P.verts
  head_eq := P.head_eq
  last_eq := P.last_eq
  nodup := P.nodup
  adjChain := by
    have hne : P.verts ≠ [] := by intro h0; have := P.head_eq; rw [h0] at this; simp at this
    apply isAdjChain_of_get hne
    intro j hj
    exact ⟨hS j (by omega), hS (j + 1) hj, isAdjChain_get P.adjChain j hj⟩
  incChain := by
    have hne : P.verts ≠ [] := by intro h0; have := P.head_eq; rw [h0] at this; simp at this
    apply isIncChain_of_get hne
    intro j hj
    have h1 := heq (hS j (by omega)) (hS (j + 1) (by omega)) (isAdjChain_get P.adjChain j (by omega))
    have h2 := heq (hS (j + 1) (by omega)) (hS (j + 2) hj) (isAdjChain_get P.adjChain (j + 1) hj)
    rw [h1, h2]
    exact isIncChain_get P.incChain j hj

/-- Reverse order preservation on `E₁`/`E₂`: if `φ` on `S × S` is a shift of `φS.normalize`,
    then `IncPath.toInduced` gives an `IncPath (G.induced S) φS u v`. -/
def IncPath.toInducedShift {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    (S : Fin n → Prop) (φS : EdgeLabeling (G.induced S)) (c : Int)
    (heq : ∀ {x y : Fin n}, S x → S y → G.adj x y → φ.val x y = φS.val x y + c)
    {u v : Fin n} (P : IncPath G φ u v)
    (hS : ∀ i (hi : i < P.verts.length), S (P.verts[i]'hi)) :
    IncPath (G.induced S) φS u v :=
  let P_norm := IncPath.toInduced S (φS.shift c) (fun hx hy hadj => (heq hx hy hadj).symm) P hS
  IncPath.mapOrder (φ₁ := φS.shift c) (φ₂ := φS)
    (fun _ _ hlt => by simp [EdgeLabeling.shift] at hlt; omega) P_norm

/-! ## Theorem: Lemma 3 (Star-Separated Cut) -/

/-- Canonical star-separated gluing labeling of `G` from normalized `φ₁` (`[1, M₁]`),
    normalized `φ₂` (`[M₁+1, M₁+M₂]`), and cut edges `F` strictly above `M₁ + M₂`. -/
private noncomputable def lemma3Labeling {n : Nat} (G : SimpleGraph n) (inV2 : Fin n → Bool)
    (φ₁ : EdgeLabeling (G.induced (fun v => inV2 v = false)))
    (φ₂ : EdgeLabeling (G.induced (fun v => inV2 v = true))) : EdgeLabeling G :=
  { val := fun u v =>
      if inV2 u = false ∧ inV2 v = false then φ₁.normalize.val u v
      else if inV2 u = true ∧ inV2 v = true then φ₂.normalize.val u v + (2 * boundAbs φ₁ + 1)
      else (2 * boundAbs φ₁ + 1) + (2 * boundAbs φ₂ + 1) + 1 + edgeCode n u v
    symm := fun u v => by
      cases hu : inV2 u <;> cases hv : inV2 v <;>
        simp [φ₁.normalize.symm, φ₂.normalize.symm, edgeCode_symm]
    adj_inj := fun {u v x y} huv hxy heq => by
      have hM₁ : 0 ≤ boundAbs φ₁ := boundAbs_nonneg φ₁
      have hM₂ : 0 ≤ boundAbs φ₂ := boundAbs_nonneg φ₂
      have b1_uv := φ₁.normalize_bounds u v
      have b1_xy := φ₁.normalize_bounds x y
      have b2_uv := φ₂.normalize_bounds u v
      have b2_xy := φ₂.normalize_bounds x y
      have ec_uv := edgeCode_nonneg n u v
      have ec_xy := edgeCode_nonneg n x y
      cases hu : inV2 u <;> cases hv : inV2 v <;> cases hx : inV2 x <;> cases hy : inV2 y
      all_goals
        simp only [hu, hv, hx, hy, Bool.false_eq_true, Bool.true_eq_false,
          and_self, and_false, false_and, ↓reduceIte] at heq
      · exact φ₁.normalize.adj_inj ⟨hu, hv, huv⟩ ⟨hx, hy, hxy⟩ heq
      · omega
      · omega
      · omega
      · omega
      · exact edgeCode_inj n (by omega)
      · exact edgeCode_inj n (by omega)
      · omega
      · omega
      · exact edgeCode_inj n (by omega)
      · exact edgeCode_inj n (by omega)
      · omega
      · omega
      · omega
      · omega
      · exact φ₂.normalize.adj_inj ⟨hu, hv, huv⟩ ⟨hx, hy, hxy⟩ (by omega) }

/-- **Lemma 3 (Star-Separated Cut)**:
    If `V₁ ⊔ V₂` is a 1-island, `φ₁` is good on `G[V₁]`, `φ₂` is good on `G[V₂]`, and
    `IsStarSeparated G inV2 φ₂` holds, then `G` admits a good edge-labeling. -/
theorem lemma3_star_separated_cut {n : Nat} (G : SimpleGraph n) (inV2 : Fin n → Bool)
    (h_one : IsOneIsland G inV2)
    (φ₁ : EdgeLabeling (G.induced (fun v => inV2 v = false))) (hgood₁ : IsGood _ φ₁)
    (φ₂ : EdgeLabeling (G.induced (fun v => inV2 v = true))) (hgood₂ : IsGood _ φ₂)
    (hsep : IsStarSeparated G inV2 φ₂) :
    HasGoodLabeling G := by
  let φ := lemma3Labeling G inV2 φ₁ φ₂
  refine ⟨φ, ?_⟩
  let M₁ := 2 * boundAbs φ₁ + 1
  let M₂ := 2 * boundAbs φ₂ + 1
  have hM₁ : 0 ≤ boundAbs φ₁ := boundAbs_nonneg φ₁
  have hM₂ : 0 ≤ boundAbs φ₂ := boundAbs_nonneg φ₂
  have hcut_ge : ∀ x y, inV2 x ≠ inV2 y → M₁ + M₂ + 1 ≤ φ.val x y := by
    intro x y hne
    have hc := edgeCode_nonneg n x y
    change M₁ + M₂ + 1 ≤ (lemma3Labeling G inV2 φ₁ φ₂).val x y
    dsimp only [lemma3Labeling, M₁, M₂]
    cases hx : inV2 x <;> cases hy : inV2 y <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte]
    · exact absurd (hx.trans hy.symm) hne
    · omega
    · omega
    · exact absurd (hx.trans hy.symm) hne
  have hnoncut_le : ∀ x y, inV2 x = inV2 y → φ.val x y ≤ M₁ + M₂ := by
    intro x y heq
    have b1 := φ₁.normalize_bounds x y
    have b2 := φ₂.normalize_bounds x y
    dsimp only [φ, lemma3Labeling, M₁, M₂]
    cases hx : inV2 x <;> cases hy : inV2 y <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte]
    · omega
    · rw [hx] at heq; rw [hy] at heq; contradiction
    · rw [hx] at heq; rw [hy] at heq; contradiction
    · omega
  have hV1_val : ∀ x y, inV2 x = false → inV2 y = false → G.adj x y →
      φ.val x y = φ₁.val x y + (boundAbs φ₁ + 1) := by
    intro x y hx hy _
    dsimp only [φ, lemma3Labeling]
    simp only [hx, hy, and_self, ↓reduceIte, EdgeLabeling.normalize, EdgeLabeling.shift]
  have hV2_val : ∀ x y, inV2 x = true → inV2 y = true → G.adj x y →
      φ.val x y = φ₂.val x y + (boundAbs φ₂ + 1 + M₁) := by
    intro x y hx hy _
    dsimp only [φ, lemma3Labeling, M₁]
    simp only [hx, hy, Bool.true_eq_false, and_self, ↓reduceIte,
      EdgeLabeling.normalize, EdgeLabeling.shift]
    omega
  -- For any `IncPath G φ u v`:
  -- Helper 1: if `u ∈ V₁`, any cut edge `(a, b)` must be the very last edge of `P`!
  have cut_at_end_from_V1 : ∀ {u v} (P : IncPath G φ u v), inV2 u = false →
      ∀ k (hk : k + 1 < P.verts.length),
      inV2 (P.verts[k]'(by omega)) = false → inV2 (P.verts[k + 1]'hk) = true →
      k + 2 = P.verts.length := by
    intro u v P _ k hk hkf hkt
    by_cases hlast : k + 2 = P.verts.length
    · exact hlast
    · exfalso
      have hk2 : k + 2 < P.verts.length := by omega
      have hge := hcut_ge (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) (by rw [hkf, hkt]; decide)
      have hinc := isIncChain_get P.incChain k hk2
      have hadj1 := isAdjChain_get P.adjChain k (by omega)
      have hadj2 := isAdjChain_get P.adjChain (k + 1) hk2
      cases hc : inV2 (P.verts[k + 2]'hk2)
      · have heqv := h_one (P.verts[k + 1]'hk) hkt (P.verts[k]'(by omega)) (P.verts[k + 2]'hk2)
          hkf hc (G.symm hadj1) hadj2
        exact absurd (nodup_getElem_inj P.nodup (by omega) (by omega) heqv) (by omega)
      · have hle := hnoncut_le (P.verts[k + 1]'hk) (P.verts[k + 2]'hk2) (by rw [hkt, hc])
        omega
  -- Helper 2: starting in `V₁`, all vertices strictly before the end (or all if `v ∈ V₁`) are in `V₁`.
  have all_V1_of_V1_V1 : ∀ {u v} (P : IncPath G φ u v), inV2 u = false → inV2 v = false →
      ∀ i (hi : i < P.verts.length), inV2 (P.verts[i]'hi) = false := by
    intro u v P hu hv i hi
    induction i with
    | zero => rw [P.get_zero hi]; exact hu
    | succ i ih =>
      have hprev := ih (by omega)
      cases hi1 : inV2 (P.verts[i + 1]'hi)
      · rfl
      · exfalso
        have hend := cut_at_end_from_V1 P hu i hi hprev hi1
        have hlast := P.get_last (by omega : P.verts.length - 1 < P.verts.length)
        have heqv : P.verts[i + 1]'hi = v := (getElem_congr_idx _ _ (by omega)).trans hlast
        rw [heqv, hv] at hi1
        contradiction
  -- Helper 3: starting in `V₁` and ending in `V₂`, `P.verts` is `init ++ [v]` with `init` all in `V₁`.
  have init_V1_of_V1_V2 : ∀ {u v} (P : IncPath G φ u v), inV2 u = false → inV2 v = true →
      ∀ i (hi : i + 1 < P.verts.length), inV2 (P.verts[i]'(by omega)) = false := by
    intro u v P hu hv i hi
    induction i with
    | zero => rw [P.get_zero (by omega)]; exact hu
    | succ i ih =>
      have hprev := ih (by omega)
      cases hi1 : inV2 (P.verts[i + 1]'(by omega))
      · rfl
      · exfalso
        have hend := cut_at_end_from_V1 P hu i (by omega) hprev hi1
        omega
  -- Helper 4: starting in `V₂`, if `P` takes a cut edge `k -> k+1` (`V₂ -> V₁`), then either `k+2 = len`
  -- or `k+3 = len` and `P.verts[k+2] ∈ V₂`.
  have cut_structure_from_V2 : ∀ {u v} (P : IncPath G φ u v),
      ∀ k (hk : k + 1 < P.verts.length),
      inV2 (P.verts[k]'(by omega)) = true → inV2 (P.verts[k + 1]'hk) = false →
      k + 2 = P.verts.length ∨
      (∃ (hk2 : k + 2 < P.verts.length), k + 3 = P.verts.length ∧ inV2 (P.verts[k + 2]'hk2) = true) := by
    intro u v P k hk hkt hkf
    by_cases h2 : k + 2 = P.verts.length
    · exact Or.inl h2
    · right
      have hk2 : k + 2 < P.verts.length := by omega
      have hge := hcut_ge (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) (by rw [hkt, hkf]; decide)
      have hinc1 := isIncChain_get P.incChain k hk2
      cases hc2 : inV2 (P.verts[k + 2]'hk2)
      · exfalso
        have hle := hnoncut_le (P.verts[k + 1]'hk) (P.verts[k + 2]'hk2) (by rw [hkf, hc2])
        omega
      · refine ⟨hk2, ?_, hc2⟩
        by_cases h3 : k + 3 = P.verts.length
        · exact h3
        · exfalso
          have hk3 : k + 3 < P.verts.length := by omega
          have hinc2 := isIncChain_get P.incChain (k + 1) hk3
          rw [getElem_congr_idx (by omega) (by omega) (by omega : k + 1 + 1 = k + 2),
              getElem_congr_idx (by omega) (by omega) (by omega : k + 1 + 2 = k + 3)] at hinc2
          have hadj2 := isAdjChain_get P.adjChain (k + 1) (by omega)
          have hadj3 := isAdjChain_get P.adjChain (k + 2) hk3
          cases hc3 : inV2 (P.verts[k + 3]'hk3)
          · have heqv := h_one (P.verts[k + 2]'hk2) hc2 (P.verts[k + 1]'hk) (P.verts[k + 3]'hk3)
              hkf hc3 (G.symm hadj2) hadj3
            exact absurd (nodup_getElem_inj P.nodup (by omega) (by omega) heqv) (by omega)
          · have hle := hnoncut_le (P.verts[k + 2]'hk2) (P.verts[k + 3]'hk3) (by rw [hc2, hc3])
            omega
  -- Helper 5: any `P : IncPath G φ u v` with `u ∈ V₂` either has all vertices in `V₂`,
  -- OR has a first index `k` (`k + 1 < len`) where `0..k` are in `V₂` and `k+1` is in `V₁`.
  have split_from_V2 : ∀ {u v} (P : IncPath G φ u v), inV2 u = true →
      (∀ i (hi : i < P.verts.length), inV2 (P.verts[i]'hi) = true) ∨
      (∃ k, ∃ (hk : k + 1 < P.verts.length),
        (∀ i (hi : i ≤ k), inV2 (P.verts[i]'(by omega)) = true) ∧
        inV2 (P.verts[k + 1]'hk) = false) := by
    intro u v P hu
    by_cases hall : ∀ i (hi : i < P.verts.length), inV2 (P.verts[i]'hi) = true
    · exact Or.inl hall
    · right
      have hex : ∃ m, ∃ (hm : m < P.verts.length), inV2 (P.verts[m]'hm) = false := by
        refine Classical.byContradiction fun hno => hall fun i hi => ?_
        cases hc : inV2 (P.verts[i]'hi)
        · exact absurd ⟨i, hi, hc⟩ hno
        · rfl
      -- Find minimal such `m` by induction/Nat.find-style loop
      have hmin : ∀ N, (∃ m, ∃ (hm : m < P.verts.length), m ≤ N ∧ inV2 (P.verts[m]'hm) = false) →
          ∃ k, ∃ (hk : k + 1 < P.verts.length),
            (∀ i (hi : i ≤ k), inV2 (P.verts[i]'(by omega)) = true) ∧
            inV2 (P.verts[k + 1]'hk) = false := by
        intro N
        induction N with
        | zero =>
          rintro ⟨m, hm, hm0, hmf⟩
          have hm_eq : m = 0 := by omega
          subst hm_eq
          rw [P.get_zero hm, hu] at hmf
          contradiction
        | succ N ih =>
          rintro ⟨m, hm, hmle, hmf⟩
          by_cases hexN : ∃ m', ∃ (hm' : m' < P.verts.length), m' ≤ N ∧ inV2 (P.verts[m']'hm') = false
          · exact ih hexN
          · have hgt : N < m := Classical.byContradiction fun hle => hexN ⟨m, hm, by omega, hmf⟩
            have hm_eq : m = N + 1 := by omega
            subst hm_eq
            refine ⟨N, hm, ?_, hmf⟩
            intro i hi
            cases hc : inV2 (P.verts[i]'(by omega))
            · exact absurd ⟨i, by omega, hi, hc⟩ hexN
            · rfl
      obtain ⟨m, hm, hmf⟩ := hex
      exact hmin m ⟨m, hm, Nat.le_refl m, hmf⟩
  -- Main uniqueness proof
  intro u v P₁ P₂
  apply IncPath.ext
  cases hu : inV2 u <;> cases hv : inV2 v
  · -- Case `u ∈ V₁`, `v ∈ V₁`: both lie entirely in `G[V₁]`
    let Q₁ := IncPath.toInducedShift (fun x => inV2 x = false) φ₁ (boundAbs φ₁ + 1)
      (fun hx hy hadj => hV1_val _ _ hx hy hadj) P₁ (all_V1_of_V1_V1 P₁ hu hv)
    let Q₂ := IncPath.toInducedShift (fun x => inV2 x = false) φ₁ (boundAbs φ₁ + 1)
      (fun hx hy hadj => hV1_val _ _ hx hy hadj) P₂ (all_V1_of_V1_V1 P₂ hu hv)
    have hv_eq : Q₁.verts = Q₂.verts := congrArg IncPath.verts (hgood₁ u v Q₁ Q₂)
    exact hv_eq
  · -- Case `u ∈ V₁`, `v ∈ V₂`: both end with `(w, v)` where `w ∈ V₁`, unique by `IsOneIsland`
    have hlen1 := P₁.length_ge_two (by intro heq; rw [heq, hv] at hu; contradiction)
    have hlen2 := P₂.length_ge_two (by intro heq; rw [heq, hv] at hu; contradiction)
    have hw1_inV1 : inV2 (P₁.verts[P₁.verts.length - 2]'(by omega)) = false :=
      init_V1_of_V1_V2 P₁ hu hv (P₁.verts.length - 2) (by omega)
    have hw2_inV1 : inV2 (P₂.verts[P₂.verts.length - 2]'(by omega)) = false :=
      init_V1_of_V1_V2 P₂ hu hv (P₂.verts.length - 2) (by omega)
    have hadj1 : G.adj (P₁.verts[P₁.verts.length - 2]'(by omega)) v := by
      have h := isAdjChain_get P₁.adjChain (P₁.verts.length - 2) (by omega)
      have hlast := P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length)
      rw [getElem_congr_idx (by omega) (by omega) (by omega : P₁.verts.length - 2 + 1 = P₁.verts.length - 1), hlast] at h
      exact h
    have hadj2 : G.adj (P₂.verts[P₂.verts.length - 2]'(by omega)) v := by
      have h := isAdjChain_get P₂.adjChain (P₂.verts.length - 2) (by omega)
      have hlast := P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length)
      rw [getElem_congr_idx (by omega) (by omega) (by omega : P₂.verts.length - 2 + 1 = P₂.verts.length - 1), hlast] at h
      exact h
    have hw_eq := h_one v hv _ _ hw1_inV1 hw2_inV1 (G.symm hadj1) (G.symm hadj2)
    let R₁ := P₁.takePrefix (P₁.verts.length - 2) (by omega)
    let R₂ := P₂.takePrefix (P₂.verts.length - 2) (by omega)
    have hR1_V1 : ∀ i (hi : i < R₁.verts.length), inV2 (R₁.verts[i]'hi) = false := by
      intro i hi
      have hlen : R₁.verts.length = (P₁.verts.length - 2) + 1 := P₁.takePrefix_length (P₁.verts.length - 2) (by omega)
      rw [P₁.takePrefix_getElem (P₁.verts.length - 2) (by omega) i hi]
      exact init_V1_of_V1_V2 P₁ hu hv i (by omega)
    have hR2_V1 : ∀ i (hi : i < R₂.verts.length), inV2 (R₂.verts[i]'hi) = false := by
      intro i hi
      have hlen : R₂.verts.length = (P₂.verts.length - 2) + 1 := P₂.takePrefix_length (P₂.verts.length - 2) (by omega)
      rw [P₂.takePrefix_getElem (P₂.verts.length - 2) (by omega) i hi]
      exact init_V1_of_V1_V2 P₂ hu hv i (by omega)
    let Q₁ := IncPath.toInducedShift (fun x => inV2 x = false) φ₁ (boundAbs φ₁ + 1)
      (fun hx hy hadj => hV1_val _ _ hx hy hadj) R₁ hR1_V1
    let Q₂ := IncPath.toInducedShift (fun x => inV2 x = false) φ₁ (boundAbs φ₁ + 1)
      (fun hx hy hadj => hV1_val _ _ hx hy hadj) R₂ hR2_V1
    let Q₂' : IncPath (G.induced (fun x => inV2 x = false)) φ₁ u (P₁.verts[P₁.verts.length - 2]'(by omega)) :=
      { verts := Q₂.verts
        head_eq := Q₂.head_eq
        last_eq := by rw [hw_eq]; exact Q₂.last_eq
        nodup := Q₂.nodup
        adjChain := Q₂.adjChain
        incChain := Q₂.incChain }
    have hpref : P₁.verts.take (P₁.verts.length - 1) = P₂.verts.take (P₂.verts.length - 1) := by
      have hq : Q₁.verts = Q₂'.verts := congrArg IncPath.verts (hgood₁ u _ Q₁ Q₂')
      dsimp [Q₁, Q₂', Q₂, IncPath.toInducedShift, IncPath.toInduced, IncPath.mapOrder,
        R₁, R₂, IncPath.takePrefix] at hq
      have h1 : P₁.verts.length - 2 + 1 = P₁.verts.length - 1 := by omega
      have h2 : P₂.verts.length - 2 + 1 = P₂.verts.length - 1 := by omega
      rw [← h1, ← h2]
      exact hq
    obtain ⟨L₁, hL₁⟩ := exists_init_last P₁.last_eq
    obtain ⟨L₂, hL₂⟩ := exists_init_last P₂.last_eq
    have hlen_L1 : L₁.length = P₁.verts.length - 1 := by
      have : P₁.verts.length = L₁.length + 1 := by rw [hL₁]; simp
      omega
    have hlen_L2 : L₂.length = P₂.verts.length - 1 := by
      have : P₂.verts.length = L₂.length + 1 := by rw [hL₂]; simp
      omega
    have htake1 : P₁.verts.take (P₁.verts.length - 1) = L₁ := by
      rw [← hlen_L1, hL₁, List.take_left]
    have htake2 : P₂.verts.take (P₂.verts.length - 1) = L₂ := by
      rw [← hlen_L2, hL₂, List.take_left]
    rw [hL₁, hL₂, ← htake1, ← htake2, hpref]
  · -- Case `u ∈ V₂`, `v ∈ V₁`: both stay in `V₂` until final `(w₁, v)` / `(w₂, v)`, equal by `IsStarSeparated`
    have hp1_pos := P₁.length_pos
    have hp2_pos := P₂.length_pos
    have hs1 := split_from_V2 P₁ hu
    have hs2 := split_from_V2 P₂ hu
    rcases hs1 with hall1 | ⟨k₁, hk₁, hV2_1, hkf1⟩
    · exfalso
      have hlast := P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length)
      have h1 := hall1 (P₁.verts.length - 1) (by omega)
      rw [hlast, hv] at h1
      contradiction
    rcases hs2 with hall2 | ⟨k₂, hk₂, hV2_2, hkf2⟩
    · exfalso
      have hlast := P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length)
      have h2 := hall2 (P₂.verts.length - 1) (by omega)
      rw [hlast, hv] at h2
      contradiction
    have hcs1 := cut_structure_from_V2 P₁ k₁ hk₁ (hV2_1 k₁ (Nat.le_refl k₁)) hkf1
    have hcs2 := cut_structure_from_V2 P₂ k₂ hk₂ (hV2_2 k₂ (Nat.le_refl k₂)) hkf2
    have hlen1 : k₁ + 2 = P₁.verts.length := by
      rcases hcs1 with h | ⟨hk2', h3, hc2'⟩
      · exact h
      · exfalso
        have hlast := P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length)
        have heqv := (getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 2 = P₁.verts.length - 1)).trans hlast
        rw [heqv, hv] at hc2'; contradiction
    have hlen2 : k₂ + 2 = P₂.verts.length := by
      rcases hcs2 with h | ⟨hk2', h3, hc2'⟩
      · exact h
      · exfalso
        have hlast := P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length)
        have heqv := (getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 2 = P₂.verts.length - 1)).trans hlast
        rw [heqv, hv] at hc2'; contradiction
    let R₁ := P₁.takePrefix k₁ (by omega)
    let R₂ := P₂.takePrefix k₂ (by omega)
    have hR1_V2 : ∀ i (hi : i < R₁.verts.length), inV2 (R₁.verts[i]'hi) = true := by
      intro i hi
      have hlen : R₁.verts.length = k₁ + 1 := P₁.takePrefix_length k₁ (by omega)
      rw [P₁.takePrefix_getElem k₁ (by omega) i hi]
      exact hV2_1 i (by omega)
    have hR2_V2 : ∀ i (hi : i < R₂.verts.length), inV2 (R₂.verts[i]'hi) = true := by
      intro i hi
      have hlen : R₂.verts.length = k₂ + 1 := P₂.takePrefix_length k₂ (by omega)
      rw [P₂.takePrefix_getElem k₂ (by omega) i hi]
      exact hV2_2 i (by omega)
    let Q₁ := IncPath.toInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
      (fun hx hy hadj => hV2_val _ _ hx hy hadj) R₁ hR1_V2
    let Q₂ := IncPath.toInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
      (fun hx hy hadj => hV2_val _ _ hx hy hadj) R₂ hR2_V2
    have hadj1 : G.adj v (P₁.verts[k₁]'(by omega)) := by
      have h := isAdjChain_get P₁.adjChain k₁ hk₁
      have hlast := P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length)
      rw [getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 1 = P₁.verts.length - 1), hlast] at h
      exact G.symm h
    have hadj2 : G.adj v (P₂.verts[k₂]'(by omega)) := by
      have h := isAdjChain_get P₂.adjChain k₂ hk₂
      have hlast := P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length)
      rw [getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 1 = P₂.verts.length - 1), hlast] at h
      exact G.symm h
    have hw_eq := hsep v hv u (P₁.verts[k₁]'(by omega)) (P₂.verts[k₂]'(by omega))
      hu (hV2_1 k₁ (Nat.le_refl k₁)) (hV2_2 k₂ (Nat.le_refl k₂)) hadj1 hadj2 ⟨Q₁⟩ ⟨Q₂⟩
    let Q₂' : IncPath (G.induced (fun x => inV2 x = true)) φ₂ u (P₁.verts[k₁]'(by omega)) :=
      { verts := Q₂.verts
        head_eq := Q₂.head_eq
        last_eq := by rw [hw_eq]; exact Q₂.last_eq
        nodup := Q₂.nodup
        adjChain := Q₂.adjChain
        incChain := Q₂.incChain }
    have hpref : P₁.verts.take (k₁ + 1) = P₂.verts.take (k₂ + 1) := by
      have hq : Q₁.verts = Q₂'.verts := congrArg IncPath.verts (hgood₂ u _ Q₁ Q₂')
      dsimp [Q₁, Q₂', Q₂, IncPath.toInducedShift, IncPath.toInduced, IncPath.mapOrder,
        R₁, R₂, IncPath.takePrefix] at hq
      exact hq
    obtain ⟨L₁, hL₁⟩ := exists_init_last P₁.last_eq
    obtain ⟨L₂, hL₂⟩ := exists_init_last P₂.last_eq
    have hlen_L1 : L₁.length = k₁ + 1 := by
      have : P₁.verts.length = L₁.length + 1 := by rw [hL₁]; simp
      omega
    have hlen_L2 : L₂.length = k₂ + 1 := by
      have : P₂.verts.length = L₂.length + 1 := by rw [hL₂]; simp
      omega
    have htake1 : P₁.verts.take (k₁ + 1) = L₁ := by
      rw [← hlen_L1, hL₁, List.take_left]
    have htake2 : P₂.verts.take (k₂ + 1) = L₂ := by
      rw [← hlen_L2, hL₂, List.take_left]
    rw [hL₁, hL₂, ← htake1, ← htake2, hpref]
  · -- Case `u ∈ V₂`, `v ∈ V₂`
    have hs1 := split_from_V2 P₁ hu
    have hs2 := split_from_V2 P₂ hu
    rcases hs1 with hall1 | ⟨k₁, hk₁, hV2_1, hkf1⟩ <;>
      rcases hs2 with hall2 | ⟨k₂, hk₂, hV2_2, hkf2⟩
    · let Q₁ := IncPath.toInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) P₁ hall1
      let Q₂ := IncPath.toInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) P₂ hall2
      have hv_eq : Q₁.verts = Q₂.verts := congrArg IncPath.verts (hgood₂ u v Q₁ Q₂)
      exact hv_eq
    · exfalso
      have hcs2 := cut_structure_from_V2 P₂ k₂ hk₂ (hV2_2 k₂ (Nat.le_refl k₂)) hkf2
      rcases hcs2 with hlen2 | ⟨hk2', h3, _⟩
      · have hp2_pos := P₂.length_pos
        have hlast := P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length)
        have heqv := (getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 1 = P₂.verts.length - 1)).trans hlast
        rw [heqv, hv] at hkf2; contradiction
      · let Q₁ := IncPath.toInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
          (fun hx hy hadj => hV2_val _ _ hx hy hadj) P₁ hall1
        let R₂ := P₂.takePrefix k₂ (by omega)
        have hR2_V2 : ∀ i (hi : i < R₂.verts.length), inV2 (R₂.verts[i]'hi) = true := by
          intro i hi
          have hlen : R₂.verts.length = k₂ + 1 := P₂.takePrefix_length k₂ (by omega)
          rw [P₂.takePrefix_getElem k₂ (by omega) i hi]
          exact hV2_2 i (by omega)
        let Q₂ := IncPath.toInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
          (fun hx hy hadj => hV2_val _ _ hx hy hadj) R₂ hR2_V2
        have hadj_a_v : G.adj (P₂.verts[k₂ + 1]'hk₂) v := by
          have h := isAdjChain_get P₂.adjChain (k₂ + 1) hk2'
          have hlast := P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length)
          rw [getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 1 + 1 = P₂.verts.length - 1), hlast] at h
          exact h
        have hadj_a_w : G.adj (P₂.verts[k₂ + 1]'hk₂) (P₂.verts[k₂]'(by omega)) :=
          G.symm (isAdjChain_get P₂.adjChain k₂ hk₂)
        have hwv := hsep (P₂.verts[k₂ + 1]'hk₂) hkf2 u v (P₂.verts[k₂]'(by omega))
          hu hv (hV2_2 k₂ (Nat.le_refl k₂)) hadj_a_v hadj_a_w ⟨Q₁⟩ ⟨Q₂⟩
        have hlast := P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length)
        have hv_idx : P₂.verts[k₂ + 2]'hk2' = v := (getElem_congr_idx (by omega) (by omega) (by omega)).trans hlast
        have heq_idx : P₂.verts[k₂ + 2]'hk2' = P₂.verts[k₂]'(by omega) := hv_idx.trans hwv
        exact absurd (nodup_getElem_inj P₂.nodup (by omega) (by omega) heq_idx) (by omega)
    · exfalso
      have hcs1 := cut_structure_from_V2 P₁ k₁ hk₁ (hV2_1 k₁ (Nat.le_refl k₁)) hkf1
      rcases hcs1 with hlen1 | ⟨hk1', h3, _⟩
      · have hp1_pos := P₁.length_pos
        have hlast := P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length)
        have heqv := (getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 1 = P₁.verts.length - 1)).trans hlast
        rw [heqv, hv] at hkf1; contradiction
      · let Q₂ := IncPath.toInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
          (fun hx hy hadj => hV2_val _ _ hx hy hadj) P₂ hall2
        let R₁ := P₁.takePrefix k₁ (by omega)
        have hR1_V2 : ∀ i (hi : i < R₁.verts.length), inV2 (R₁.verts[i]'hi) = true := by
          intro i hi
          have hlen : R₁.verts.length = k₁ + 1 := P₁.takePrefix_length k₁ (by omega)
          rw [P₁.takePrefix_getElem k₁ (by omega) i hi]
          exact hV2_1 i (by omega)
        let Q₁ := IncPath.toInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
          (fun hx hy hadj => hV2_val _ _ hx hy hadj) R₁ hR1_V2
        have hadj_a_v : G.adj (P₁.verts[k₁ + 1]'hk₁) v := by
          have h := isAdjChain_get P₁.adjChain (k₁ + 1) hk1'
          have hlast := P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length)
          rw [getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 1 + 1 = P₁.verts.length - 1), hlast] at h
          exact h
        have hadj_a_w : G.adj (P₁.verts[k₁ + 1]'hk₁) (P₁.verts[k₁]'(by omega)) :=
          G.symm (isAdjChain_get P₁.adjChain k₁ hk₁)
        have hwv := hsep (P₁.verts[k₁ + 1]'hk₁) hkf1 u v (P₁.verts[k₁]'(by omega))
          hu hv (hV2_1 k₁ (Nat.le_refl k₁)) hadj_a_v hadj_a_w ⟨Q₂⟩ ⟨Q₁⟩
        have hlast := P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length)
        have hv_idx : P₁.verts[k₁ + 2]'hk1' = v := (getElem_congr_idx (by omega) (by omega) (by omega)).trans hlast
        have heq_idx : P₁.verts[k₁ + 2]'hk1' = P₁.verts[k₁]'(by omega) := hv_idx.trans hwv
        exact absurd (nodup_getElem_inj P₁.nodup (by omega) (by omega) heq_idx) (by omega)
    · have hp1_pos := P₁.length_pos
      have hp2_pos := P₂.length_pos
      have hcs1 := cut_structure_from_V2 P₁ k₁ hk₁ (hV2_1 k₁ (Nat.le_refl k₁)) hkf1
      have hcs2 := cut_structure_from_V2 P₂ k₂ hk₂ (hV2_2 k₂ (Nat.le_refl k₂)) hkf2
      obtain ⟨hk1', hlen1, _⟩ := hcs1.resolve_left (by
        intro hlen1
        have hlast := P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length)
        have heqv := (getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 1 = P₁.verts.length - 1)).trans hlast
        rw [heqv, hv] at hkf1; contradiction)
      obtain ⟨hk2', hlen2, _⟩ := hcs2.resolve_left (by
        intro hlen2
        have hlast := P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length)
        have heqv := (getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 1 = P₂.verts.length - 1)).trans hlast
        rw [heqv, hv] at hkf2; contradiction)
      have hadj_v_a1 : G.adj v (P₁.verts[k₁ + 1]'hk₁) := by
        have h := isAdjChain_get P₁.adjChain (k₁ + 1) hk1'
        have hlast := P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length)
        rw [getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 1 + 1 = P₁.verts.length - 1), hlast] at h
        exact G.symm h
      have hadj_v_a2 : G.adj v (P₂.verts[k₂ + 1]'hk₂) := by
        have h := isAdjChain_get P₂.adjChain (k₂ + 1) hk2'
        have hlast := P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length)
        rw [getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 1 + 1 = P₂.verts.length - 1), hlast] at h
        exact G.symm h
      have ha_eq : P₁.verts[k₁ + 1]'hk₁ = P₂.verts[k₂ + 1]'hk₂ :=
        h_one v hv _ _ hkf1 hkf2 hadj_v_a1 hadj_v_a2
      let R₁ := P₁.takePrefix k₁ (by omega)
      let R₂ := P₂.takePrefix k₂ (by omega)
      have hR1_V2 : ∀ i (hi : i < R₁.verts.length), inV2 (R₁.verts[i]'hi) = true := by
        intro i hi
        have hlen : R₁.verts.length = k₁ + 1 := P₁.takePrefix_length k₁ (by omega)
        rw [P₁.takePrefix_getElem k₁ (by omega) i hi]
        exact hV2_1 i (by omega)
      have hR2_V2 : ∀ i (hi : i < R₂.verts.length), inV2 (R₂.verts[i]'hi) = true := by
        intro i hi
        have hlen : R₂.verts.length = k₂ + 1 := P₂.takePrefix_length k₂ (by omega)
        rw [P₂.takePrefix_getElem k₂ (by omega) i hi]
        exact hV2_2 i (by omega)
      let Q₁ := IncPath.toInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) R₁ hR1_V2
      let Q₂ := IncPath.toInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) R₂ hR2_V2
      have hadj_a1_w1 : G.adj (P₁.verts[k₁ + 1]'hk₁) (P₁.verts[k₁]'(by omega)) :=
        G.symm (isAdjChain_get P₁.adjChain k₁ hk₁)
      have hadj_a1_w2 : G.adj (P₁.verts[k₁ + 1]'hk₁) (P₂.verts[k₂]'(by omega)) := by
        rw [ha_eq]
        exact G.symm (isAdjChain_get P₂.adjChain k₂ hk₂)
      have hw_eq := hsep (P₁.verts[k₁ + 1]'hk₁) hkf1 u
        (P₁.verts[k₁]'(by omega)) (P₂.verts[k₂]'(by omega))
        hu (hV2_1 k₁ (Nat.le_refl k₁)) (hV2_2 k₂ (Nat.le_refl k₂))
        hadj_a1_w1 hadj_a1_w2 ⟨Q₁⟩ ⟨Q₂⟩
      let Q₂' : IncPath (G.induced (fun x => inV2 x = true)) φ₂ u (P₁.verts[k₁]'(by omega)) :=
        { verts := Q₂.verts
          head_eq := Q₂.head_eq
          last_eq := by rw [hw_eq]; exact Q₂.last_eq
          nodup := Q₂.nodup
          adjChain := Q₂.adjChain
          incChain := Q₂.incChain }
      have hpref : P₁.verts.take (k₁ + 1) = P₂.verts.take (k₂ + 1) := by
        have hq : Q₁.verts = Q₂'.verts := congrArg IncPath.verts (hgood₂ u _ Q₁ Q₂')
        dsimp [Q₁, Q₂', Q₂, IncPath.toInducedShift, IncPath.toInduced, IncPath.mapOrder,
          R₁, R₂, IncPath.takePrefix] at hq
        exact hq
      have hsuf1 : P₁.verts.drop (k₁ + 1) = [P₁.verts[k₁ + 1]'hk₁, v] := by
        have hne : P₁.verts.drop (k₁ + 1) ≠ [] := by
          intro h0
          have hl : (P₁.verts.drop (k₁ + 1)).length = P₁.verts.length - (k₁ + 1) := List.length_drop
          rw [h0] at hl; simp at hl; omega
        have hl : (P₁.verts.drop (k₁ + 1)).length = 2 := by rw [List.length_drop]; omega
        cases hd : P₁.verts.drop (k₁ + 1) with
        | nil => exact absurd hd hne
        | cons x xs =>
          cases xs with
          | nil => rw [hd] at hl; simp at hl
          | cons y ys =>
            cases ys with
            | cons z zs => rw [hd] at hl; simp at hl
            | nil =>
              have hx : x = P₁.verts[k₁ + 1]'hk₁ := by
                have h0 : (P₁.verts.drop (k₁ + 1))[0]'(by rw [hd]; simp) = x := by simp [hd]
                rw [List.getElem_drop] at h0
                exact h0.symm.trans (getElem_congr_idx _ _ (Nat.add_zero _))
              have hy : y = v := by
                have h1 : (P₁.verts.drop (k₁ + 1))[1]'(by rw [hd]; simp) = y := by simp [hd]
                rw [List.getElem_drop] at h1
                have hlast := P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length)
                exact h1.symm.trans ((getElem_congr_idx _ _ (by omega)).trans hlast)
              rw [hx, hy]
      have hsuf2 : P₂.verts.drop (k₂ + 1) = [P₁.verts[k₁ + 1]'hk₁, v] := by
        have hne : P₂.verts.drop (k₂ + 1) ≠ [] := by
          intro h0
          have hl : (P₂.verts.drop (k₂ + 1)).length = P₂.verts.length - (k₂ + 1) := List.length_drop
          rw [h0] at hl; simp at hl; omega
        have hl : (P₂.verts.drop (k₂ + 1)).length = 2 := by rw [List.length_drop]; omega
        cases hd : P₂.verts.drop (k₂ + 1) with
        | nil => exact absurd hd hne
        | cons x xs =>
          cases xs with
          | nil => rw [hd] at hl; simp at hl
          | cons y ys =>
            cases ys with
            | cons z zs => rw [hd] at hl; simp at hl
            | nil =>
              have hx : x = P₁.verts[k₁ + 1]'hk₁ := by
                have h0 : (P₂.verts.drop (k₂ + 1))[0]'(by rw [hd]; simp) = x := by simp [hd]
                rw [List.getElem_drop] at h0
                exact (h0.symm.trans (getElem_congr_idx _ _ (Nat.add_zero _))).trans ha_eq.symm
              have hy : y = v := by
                have h1 : (P₂.verts.drop (k₂ + 1))[1]'(by rw [hd]; simp) = y := by simp [hd]
                rw [List.getElem_drop] at h1
                have hlast := P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length)
                exact h1.symm.trans ((getElem_congr_idx _ _ (by omega)).trans hlast)
              rw [hx, hy]
      rw [← List.take_append_drop (k₁ + 1) P₁.verts, ← List.take_append_drop (k₂ + 1) P₂.verts,
          hpref, hsuf1, hsuf2]

/-! ## Leaf-Boundary Island Lemma -/

section LeafBoundary

open Classical

/-- Auxiliary labeling on `G[V₂]` placing all `IsBoundaryV2`-incident edges at negative values
    `-1 - edgeCode n x y` and all `V₂ \ W` edges in `[1, M₂]` using normalized `φ₂`. -/
private noncomputable def leafBoundaryV2Labeling {n : Nat} (G : SimpleGraph n) (inV2 : Fin n → Bool)
    (φ₂ : EdgeLabeling (G.induced (fun v => inV2 v = true))) :
    EdgeLabeling (G.induced (fun v => inV2 v = true)) :=
  { val := fun x y =>
      if IsBoundaryV2 G inV2 x ∨ IsBoundaryV2 G inV2 y then -1 - edgeCode n x y
      else φ₂.normalize.val x y
    symm := fun x y => by
      by_cases hxy : IsBoundaryV2 G inV2 x ∨ IsBoundaryV2 G inV2 y
      · have hyx : IsBoundaryV2 G inV2 y ∨ IsBoundaryV2 G inV2 x := hxy.symm
        simp only [hxy, hyx, ↓reduceIte, edgeCode_symm]
      · have hyx : ¬(IsBoundaryV2 G inV2 y ∨ IsBoundaryV2 G inV2 x) := fun h => hxy h.symm
        simp only [hxy, hyx, ↓reduceIte, φ₂.normalize.symm]
    adj_inj := fun {u v x y} huv hxy heq => by
      have b_uv := φ₂.normalize_bounds u v
      have b_xy := φ₂.normalize_bounds x y
      have ec_uv := edgeCode_nonneg n u v
      have ec_xy := edgeCode_nonneg n x y
      by_cases h1 : IsBoundaryV2 G inV2 u ∨ IsBoundaryV2 G inV2 v <;>
        by_cases h2 : IsBoundaryV2 G inV2 x ∨ IsBoundaryV2 G inV2 y
      · simp only [h1, h2, ↓reduceIte] at heq
        exact edgeCode_inj n (by omega)
      · simp only [h1, h2, ↓reduceIte] at heq; omega
      · simp only [h1, h2, ↓reduceIte] at heq; omega
      · simp only [h1, h2, ↓reduceIte] at heq
        exact φ₂.normalize.adj_inj huv hxy heq }

/-- Lift an `IncPath` avoiding `IsBoundaryV2` vertices from `leafBoundaryV2Labeling` back to `φ₂`. -/
private noncomputable def toOrigV2Path {n : Nat} (G : SimpleGraph n) (inV2 : Fin n → Bool)
    (φ₂ : EdgeLabeling (G.induced (fun v => inV2 v = true)))
    {a b : Fin n} (R : IncPath (G.induced (fun v => inV2 v = true)) (leafBoundaryV2Labeling G inV2 φ₂) a b)
    (hnW : ∀ i (hi : i < R.verts.length), ¬ IsBoundaryV2 G inV2 (R.verts[i]'hi)) :
    IncPath (G.induced (fun v => inV2 v = true)) φ₂ a b :=
  let R' : IncPath (G.induced (fun v => inV2 v = true)) (φ₂.shift (boundAbs φ₂ + 1)) a b :=
    { verts := R.verts
      head_eq := R.head_eq
      last_eq := R.last_eq
      nodup := R.nodup
      adjChain := R.adjChain
      incChain := by
        have hne : R.verts ≠ [] := by
          intro h0; have := R.head_eq; rw [h0] at this; simp at this
        apply isIncChain_of_get hne
        intro j hj
        have hinc := isIncChain_get R.incChain j hj
        have hval : ∀ x y, ¬IsBoundaryV2 G inV2 x → ¬IsBoundaryV2 G inV2 y →
            (leafBoundaryV2Labeling G inV2 φ₂).val x y = φ₂.val x y + (boundAbs φ₂ + 1) := by
          intro x y hx hy
          have hno : ¬(IsBoundaryV2 G inV2 x ∨ IsBoundaryV2 G inV2 y) := fun h => h.elim hx hy
          show (if IsBoundaryV2 G inV2 x ∨ IsBoundaryV2 G inV2 y then _ else φ₂.normalize.val x y) = _
          simp only [hno, ↓reduceIte]
          rfl
        rw [hval _ _ (hnW j (by omega)) (hnW (j + 1) (by omega)),
            hval _ _ (hnW (j + 1) (by omega)) (hnW (j + 2) hj)] at hinc
        exact hinc }
  R'.mapOrder (fun _ _ hlt => by simp [EdgeLabeling.shift] at hlt; omega)

/-- **Leaf-Boundary Island Lemma**:
    Suppose `G` has girth ≥ 5 (`GirthGe5 G`), `V₁ ⊔ V₂` is a 1-island, every boundary vertex
    `w ∈ V₂` (having a neighbor in `V₁`) is a leaf in `G[V₂]` (`deg_{G[V₂]}(w) ≤ 1`),
    and both `G[V₁]` and `G[V₂]` have good edge-labelings. Then `G` has a good edge-labeling.
    (Note: `GirthGe5 G`, specifically no `C₃` and no `C₄`, is strictly necessary here to rule out
    4-cycles `a - w₁ - u - w₂ - a` and triangles `a - w₁ - w₂ - a` across the boundary.) -/
theorem leaf_boundary_island_lemma {n : Nat} (G : SimpleGraph n) (hgirth : GirthGe5 G)
    (inV2 : Fin n → Bool) (h_one : IsOneIsland G inV2)
    (h_leaf : ∀ w : Fin n, IsBoundaryV2 G inV2 w → ∀ u₁ u₂ : Fin n,
      inV2 u₁ = true → inV2 u₂ = true → G.adj w u₁ → G.adj w u₂ → u₁ = u₂)
    (hg1 : HasGoodLabeling (G.induced (fun v => inV2 v = false)))
    (hg2 : HasGoodLabeling (G.induced (fun v => inV2 v = true))) :
    HasGoodLabeling G := by
  obtain ⟨φ₁, hgood₁⟩ := hg1
  obtain ⟨φ₂, hgood₂⟩ := hg2
  let G₂ := G.induced (fun v => inV2 v = true)
  let φ₂' := leafBoundaryV2Labeling G inV2 φ₂
  have hneg : ∀ x y, (IsBoundaryV2 G inV2 x ∨ IsBoundaryV2 G inV2 y) → φ₂'.val x y ≤ -1 := by
    intro x y hxy
    have ec := edgeCode_nonneg n x y
    show (if IsBoundaryV2 G inV2 x ∨ IsBoundaryV2 G inV2 y then -1 - edgeCode n x y else _) ≤ -1
    simp only [hxy, ↓reduceIte]
    omega
  have hpos : ∀ x y, ¬IsBoundaryV2 G inV2 x → ¬IsBoundaryV2 G inV2 y → 1 ≤ φ₂'.val x y := by
    intro x y hx hy
    have bn := φ₂.normalize_bounds x y
    show 1 ≤ if IsBoundaryV2 G inV2 x ∨ IsBoundaryV2 G inV2 y then _ else φ₂.normalize.val x y
    have hno : ¬(IsBoundaryV2 G inV2 x ∨ IsBoundaryV2 G inV2 y) := fun h => h.elim hx hy
    simp only [hno, ↓reduceIte]
    exact bn.1
  -- Key property: NO strictly interior vertex of any `IncPath G₂ φ₂' p q` can be in `W`!
  have no_internal_W : ∀ {p q} (P : IncPath G₂ φ₂' p q),
      ∀ i (hi : i < P.verts.length), 0 < i → i + 1 < P.verts.length →
      ¬ IsBoundaryV2 G inV2 (P.verts[i]'hi) := by
    intro p q P i hi hi0 hi1 hW
    have hadj1 := isAdjChain_get P.adjChain (i - 1) (by omega)
    have hadj2 := isAdjChain_get P.adjChain i (by omega)
    have hadj1' : G₂.adj (P.verts[i - 1]'(by omega)) (P.verts[i]'hi) := by
      rw [getElem_congr_idx _ _ (by omega : i = i - 1 + 1)]
      exact hadj1
    have hleft : G₂.adj (P.verts[i]'hi) (P.verts[i - 1]'(by omega)) := G₂.symm hadj1'
    have heqv := h_leaf (P.verts[i]'hi) hW (P.verts[i - 1]'(by omega)) (P.verts[i + 1]'hi1)
      hleft.2.1 hadj2.2.1 hleft.2.2 hadj2.2.2
    exact absurd (nodup_getElem_inj P.nodup (by omega) (by omega) heqv) (by omega)
  -- Corollary 1: any `IncPath G₂ φ₂' p w` ending at `w ∈ W` has length ≤ 3
  -- (and if length = 3 then `p ∈ W` and `verts[1] ∉ W`).
  have path_to_W_struct : ∀ {p w} (P : IncPath G₂ φ₂' p w), IsBoundaryV2 G inV2 w →
      P.verts = [w] ∨
      P.verts = [p, w] ∨
      (P.verts.length = 3 ∧ IsBoundaryV2 G inV2 p ∧
        ∀ (h1 : 1 < P.verts.length), ¬IsBoundaryV2 G inV2 (P.verts[1]'h1)) := by
    intro p w P hWw
    cases hP : P with
    | mk verts head_eq last_eq nodup adjChain incChain =>
      cases verts with
      | nil => simp at head_eq
      | cons v0 rest =>
        cases rest with
        | nil =>
          simp at last_eq; subst last_eq; exact Or.inl rfl
        | cons v1 rest2 =>
          cases rest2 with
          | nil =>
            simp at head_eq last_eq; subst head_eq; subst last_eq
            exact Or.inr (Or.inl rfl)
          | cons v2 rest3 =>
            cases rest3 with
            | nil =>
              have hlen : ([v0, v1, v2] : List (Fin n)).length = 3 := rfl
              let Q : IncPath G₂ φ₂' p w := ⟨[v0, v1, v2], head_eq, last_eq, nodup, adjChain, incChain⟩
              simp at head_eq last_eq
              have hnv1 : ¬ IsBoundaryV2 G inV2 v1 :=
                no_internal_W Q 1 (by simp [Q]) (by omega) (by simp [Q])
              have hv0_W : IsBoundaryV2 G inV2 p := by
                refine Classical.byContradiction fun hnp => ?_
                have hinc := incChain
                dsimp [IsIncChain] at hinc
                rw [head_eq, last_eq] at hinc
                have hpos0 := hpos p v1 hnp hnv1
                have hneg1 := hneg v1 w (Or.inr hWw)
                omega
              refine Or.inr (Or.inr ⟨hlen, hv0_W, fun _ => hnv1⟩)
            | cons v3 rest4 =>
              exfalso
              let Q : IncPath G₂ φ₂' p w :=
                ⟨v0 :: v1 :: v2 :: v3 :: rest4, head_eq, last_eq, nodup, adjChain, incChain⟩
              have hlen : 4 ≤ Q.verts.length := by simp [Q]
              have hnv1 := no_internal_W Q 1 (by omega) (by omega) (by omega)
              have hnv2 := no_internal_W Q 2 (by omega) (by omega) (by omega)
              have hpos1 := hpos (Q.verts[1]'(by omega)) (Q.verts[2]'(by omega)) hnv1 hnv2
              have hlast_W : IsBoundaryV2 G inV2 (Q.verts[Q.verts.length - 1]'(by omega)) := by
                rw [Q.get_last (by omega)]; exact hWw
              have hneg_last := hneg (Q.verts[Q.verts.length - 2]'(by omega))
                (Q.verts[Q.verts.length - 1]'(by omega)) (Or.inr hlast_W)
              have hlt := no_low_edge_after Q 1 (k := 1) (by omega) hpos1 (j := Q.verts.length - 2)
                (by omega) (by omega)
              have heqv_idx : Q.verts[Q.verts.length - 2 + 1]'(by omega) = Q.verts[Q.verts.length - 1]'(by omega) :=
                getElem_congr_idx (by omega) (by omega) (by omega)
              rw [heqv_idx] at hlt
              omega
  -- Verify `IsGood G₂ φ₂'`
  have hgood₂' : IsGood G₂ φ₂' := by
    intro p q P₁ P₂
    apply IncPath.ext
    by_cases hpq : p = q
    · subst hpq; exact P₁.eq_refl_verts.trans P₂.eq_refl_verts.symm
    by_cases hWq : IsBoundaryV2 G inV2 q
    · have s1 := path_to_W_struct P₁ hWq
      have s2 := path_to_W_struct P₂ hWq
      rcases s1 with h1 | h1 | ⟨hlen1, hpW, _⟩
      · have hh := P₁.head_eq; rw [h1] at hh; simp at hh; exact absurd hh.symm hpq
      · rcases s2 with h2 | h2 | ⟨hlen2, hpW, _⟩
        · have hh := P₂.head_eq; rw [h2] at hh; simp at hh; exact absurd hh.symm hpq
        · exact h1.trans h2.symm
        · -- `P₁ = [p, q]`, `P₂` has length 3 starting at `p ∈ W` -> impossible by `h_leaf` + `Nodup`!
          exfalso
          have h01_1 : G₂.adj p q := by
            have := isAdjChain_get P₁.adjChain 0 (by rw [h1]; simp)
            simpa [h1] using this
          have h01_2 : G₂.adj p (P₂.verts[1]'(by omega)) := by
            have := isAdjChain_get P₂.adjChain 0 (by omega)
            rw [P₂.get_zero (by omega)] at this
            exact this
          have heqv := h_leaf p hpW q (P₂.verts[1]'(by omega)) h01_1.2.1 h01_2.2.1 h01_1.2.2 h01_2.2.2
          have hlast2 : P₂.verts[2]'(by omega) = q := by
            have hl := P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length)
            exact (getElem_congr_idx _ _ (by omega : 2 = P₂.verts.length - 1)).trans hl
          have heq_idx : P₂.verts[2]'(by omega) = P₂.verts[1]'(by omega) := hlast2.trans heqv
          exact absurd (nodup_getElem_inj P₂.nodup (by omega) (by omega) heq_idx) (by omega)
      · rcases s2 with h2 | h2 | ⟨hlen2, _, _⟩
        · have hh := P₂.head_eq; rw [h2] at hh; simp at hh; exact absurd hh.symm hpq
        · exfalso
          have h01_2 : G₂.adj p q := by
            have := isAdjChain_get P₂.adjChain 0 (by rw [h2]; simp)
            simpa [h2] using this
          have h01_1 : G₂.adj p (P₁.verts[1]'(by omega)) := by
            have := isAdjChain_get P₁.adjChain 0 (by omega)
            rw [P₁.get_zero (by omega)] at this
            exact this
          have heqv := h_leaf p hpW q (P₁.verts[1]'(by omega)) h01_2.2.1 h01_1.2.1 h01_2.2.2 h01_1.2.2
          have hlast1 : P₁.verts[2]'(by omega) = q := by
            have hl := P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length)
            exact (getElem_congr_idx _ _ (by omega : 2 = P₁.verts.length - 1)).trans hl
          have heq_idx : P₁.verts[2]'(by omega) = P₁.verts[1]'(by omega) := hlast1.trans heqv
          exact absurd (nodup_getElem_inj P₁.nodup (by omega) (by omega) heq_idx) (by omega)
        · -- Both length 3: `[p, v₁, q]` and `[p, v₁', q]` with `p ∈ W`, so `v₁ = v₁'` by `h_leaf`!
          have h01_1 : G₂.adj p (P₁.verts[1]'(by omega)) := by
            have := isAdjChain_get P₁.adjChain 0 (by omega)
            rw [P₁.get_zero (by omega)] at this; exact this
          have h01_2 : G₂.adj p (P₂.verts[1]'(by omega)) := by
            have := isAdjChain_get P₂.adjChain 0 (by omega)
            rw [P₂.get_zero (by omega)] at this; exact this
          have hv1_eq := h_leaf p hpW _ _ h01_1.2.1 h01_2.2.1 h01_1.2.2 h01_2.2.2
          cases hp1 : P₁.verts with
          | nil => rw [hp1] at hlen1; simp at hlen1
          | cons a1 r1 =>
            cases r1 with
            | nil => rw [hp1] at hlen1; simp at hlen1
            | cons b1 r1' =>
              cases r1' with
              | nil => rw [hp1] at hlen1; simp at hlen1
              | cons c1 r1'' =>
                cases r1'' with
                | cons _ _ => rw [hp1] at hlen1; simp at hlen1
                | nil =>
                  cases hp2 : P₂.verts with
                  | nil => rw [hp2] at hlen2; simp at hlen2
                  | cons a2 r2 =>
                    cases r2 with
                    | nil => rw [hp2] at hlen2; simp at hlen2
                    | cons b2 r2' =>
                      cases r2' with
                      | nil => rw [hp2] at hlen2; simp at hlen2
                      | cons c2 r2'' =>
                        cases r2'' with
                        | cons _ _ => rw [hp2] at hlen2; simp at hlen2
                        | nil =>
                          have ha1 : a1 = p := head?_eq_some_of_cons (hp1 ▸ P₁.head_eq)
                          have ha2 : a2 = p := head?_eq_some_of_cons (hp2 ▸ P₂.head_eq)
                          have hc1 : c1 = q := by
                            have hl := P₁.last_eq; rw [hp1] at hl; simp at hl; exact hl
                          have hc2 : c2 = q := by
                            have hl := P₂.last_eq; rw [hp2] at hl; simp at hl; exact hl
                          have hb12 : b1 = b2 := by
                            have h1' : P₁.verts[1]'(by omega) = b1 := by simp [hp1]
                            have h2' : P₂.verts[1]'(by omega) = b2 := by simp [hp2]
                            rw [← h1', ← h2']; exact hv1_eq
                          subst ha1; subst ha2; subst hc1; subst hc2; rw [hb12]
    · -- `¬ IsBoundaryV2 q`
      by_cases hWp : IsBoundaryV2 G inV2 p
      · -- `p ∈ W`, `q ∉ W`: both start `[p, x, ...]` with unique `x` and `x → q` uses only `¬W` vertices
        have hlen1 := P₁.length_ge_two hpq
        have hlen2 := P₂.length_ge_two hpq
        have h01_1 : G₂.adj p (P₁.verts[1]'(by omega)) := by
          have := isAdjChain_get P₁.adjChain 0 (by omega)
          rw [P₁.get_zero (by omega)] at this; exact this
        have h01_2 : G₂.adj p (P₂.verts[1]'(by omega)) := by
          have := isAdjChain_get P₂.adjChain 0 (by omega)
          rw [P₂.get_zero (by omega)] at this; exact this
        have hx_eq := h_leaf p hWp _ _ h01_1.2.1 h01_2.2.1 h01_1.2.2 h01_2.2.2
        let D₁ := P₁.dropSuffix 1 (by omega)
        let D₂ := P₂.dropSuffix 1 (by omega)
        have hdrop1_nW : ∀ i (hi : i < D₁.verts.length),
            ¬ IsBoundaryV2 G inV2 (D₁.verts[i]'hi) := by
          intro i hi
          have hlen_d : D₁.verts.length = P₁.verts.length - 1 := P₁.dropSuffix_length 1 (by omega)
          rw [P₁.dropSuffix_getElem 1 (by omega) i hi]
          by_cases hlast : 1 + i = P₁.verts.length - 1
          · rw [getElem_congr_idx (by omega) (by omega) hlast, P₁.get_last (by omega)]; exact hWq
          · exact no_internal_W P₁ (1 + i) (by omega) (by omega) (by omega)
        have hdrop2_nW : ∀ i (hi : i < D₂.verts.length),
            ¬ IsBoundaryV2 G inV2 (D₂.verts[i]'hi) := by
          intro i hi
          have hlen_d : D₂.verts.length = P₂.verts.length - 1 := P₂.dropSuffix_length 1 (by omega)
          rw [P₂.dropSuffix_getElem 1 (by omega) i hi]
          by_cases hlast : 1 + i = P₂.verts.length - 1
          · rw [getElem_congr_idx (by omega) (by omega) hlast, P₂.get_last (by omega)]; exact hWq
          · exact no_internal_W P₂ (1 + i) (by omega) (by omega) (by omega)
        let Q₁ := toOrigV2Path G inV2 φ₂ D₁ hdrop1_nW
        let Q₂ := toOrigV2Path G inV2 φ₂ D₂ hdrop2_nW
        let Q₂' : IncPath G₂ φ₂ (P₁.verts[1]'(by omega)) q :=
          { verts := Q₂.verts
            head_eq := by rw [hx_eq]; exact Q₂.head_eq
            last_eq := Q₂.last_eq
            nodup := Q₂.nodup
            adjChain := Q₂.adjChain
            incChain := Q₂.incChain }
        have hdrop : P₁.verts.drop 1 = P₂.verts.drop 1 := congrArg IncPath.verts (hgood₂ _ _ Q₁ Q₂')
        have htake1 : P₁.verts.take 1 = [p] := by
          cases hp1 : P₁.verts with
          | nil => rw [hp1] at hlen1; simp at hlen1
          | cons a r => have ha := head?_eq_some_of_cons (hp1 ▸ P₁.head_eq); simp [ha]
        have htake2 : P₂.verts.take 1 = [p] := by
          cases hp2 : P₂.verts with
          | nil => rw [hp2] at hlen2; simp at hlen2
          | cons a r => have ha := head?_eq_some_of_cons (hp2 ▸ P₂.head_eq); simp [ha]
        exact incPath_verts_of_drop_eq P₁.verts P₂.verts 1 (htake1.trans htake2.symm) hdrop
      · -- `¬ W p`, `¬ W q`: ALL vertices of `P₁` and `P₂` satisfy `¬ W`, so both are `IncPath G₂ φ₂ p q`!
        have hnW_all : ∀ (P : IncPath G₂ φ₂' p q),
            ∀ i (hi : i < P.verts.length), ¬ IsBoundaryV2 G inV2 (P.verts[i]'hi) := by
          intro P i hi
          have hpos_len := P.length_pos
          by_cases hi0 : i = 0
          · subst hi0; rw [P.get_zero hi]; exact hWp
          · by_cases hil : i = P.verts.length - 1
            · rw [getElem_congr_idx (by omega) (by omega) hil, P.get_last (by omega)]; exact hWq
            · exact no_internal_W P i hi (by omega) (by omega)
        have hq : (toOrigV2Path G inV2 φ₂ P₁ (hnW_all P₁)).verts =
            (toOrigV2Path G inV2 φ₂ P₂ (hnW_all P₂)).verts := congrArg IncPath.verts
          (hgood₂ p q (toOrigV2Path G inV2 φ₂ P₁ (hnW_all P₁)) (toOrigV2Path G inV2 φ₂ P₂ (hnW_all P₂)))
        exact hq
  -- Now verify `IsStarSeparated G inV2 φ₂'`
  have hsep' : IsStarSeparated G inV2 φ₂' := by
    intro a ha p w₁ w₂ hp hw1 hw2 haw1 haw2 ⟨P₁⟩ ⟨P₂⟩
    have hWw1 : IsBoundaryV2 G inV2 w₁ := ⟨hw1, a, ha, G.symm haw1⟩
    have hWw2 : IsBoundaryV2 G inV2 w₂ := ⟨hw2, a, ha, G.symm haw2⟩
    rcases path_to_W_struct P₁ hWw1 with h1 | h1 | ⟨hlen1, hpW1, _⟩ <;>
      rcases path_to_W_struct P₂ hWw2 with h2 | h2 | ⟨hlen2, hpW2, _⟩
    · -- `p = w₁`, `p = w₂`
      have hh1 := P₁.head_eq; rw [h1] at hh1; simp at hh1
      have hh2 := P₂.head_eq; rw [h2] at hh2; simp at hh2
      exact hh1.trans hh2.symm
    · -- `p = w₁`, `P₂ = [p, w₂]` -> triangle `a - w₁ - w₂ - a`!
      have hh1 := P₁.head_eq; rw [h1] at hh1; simp at hh1
      exfalso
      have hadj : G.adj w₁ w₂ := by
        have h := isAdjChain_get P₂.adjChain 0 (by rw [h2]; simp)
        simp only [h2, List.getElem_cons_zero, List.getElem_cons_succ] at h
        rw [← hh1] at h
        exact h.2.2
      exact hgirth.no_c3 a w₁ w₂ haw1 hadj (G.symm haw2)
    · -- `p = w₁`, `P₂ = [w₁, u, w₂]` -> `C₄` `a - w₁ - u - w₂ - a`!
      by_cases hw12 : w₁ = w₂
      · exact hw12
      · exfalso
        have hh1 := P₁.head_eq; rw [h1] at hh1; simp at hh1
        have h01 : G₂.adj w₁ (P₂.verts[1]'(by omega)) := by
          have h := isAdjChain_get P₂.adjChain 0 (by omega)
          have h0_eq : P₂.verts[0]'(by omega) = w₁ := (P₂.get_zero (by omega)).trans hh1.symm
          have h1_eq : P₂.verts[0 + 1]'(by omega) = P₂.verts[1]'(by omega) := getElem_congr_idx _ _ (by omega)
          rw [h0_eq, h1_eq] at h
          exact h
        have h12 : G₂.adj (P₂.verts[1]'(by omega)) w₂ := by
          have h := isAdjChain_get P₂.adjChain 1 (by omega)
          have hlast := P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length)
          have h2_eq : P₂.verts[1 + 1]'(by omega) = w₂ := (getElem_congr_idx _ _ (by omega)).trans hlast
          rw [h2_eq] at h
          exact h
        have hne_au : a ≠ P₂.verts[1]'(by omega) := by
          intro heq; have h2t := h01.2.1; rw [← heq, ha] at h2t; contradiction
        exact hgirth.no_c4 a w₁ (P₂.verts[1]'(by omega)) w₂ hne_au hw12
          haw1 h01.2.2 h12.2.2 (G.symm haw2)
    · -- `P₁ = [p, w₁]`, `p = w₂` -> triangle `a - w₂ - w₁ - a`!
      have hh2 := P₂.head_eq; rw [h2] at hh2; simp at hh2
      exfalso
      have hadj : G.adj w₂ w₁ := by
        have h := isAdjChain_get P₁.adjChain 0 (by rw [h1]; simp)
        simp only [h1, List.getElem_cons_zero, List.getElem_cons_succ] at h
        rw [← hh2] at h
        exact h.2.2
      exact hgirth.no_c3 a w₂ w₁ haw2 hadj (G.symm haw1)
    · -- `P₁ = [p, w₁]`, `P₂ = [p, w₂]` -> if `w₁ ≠ w₂`, `C₄` `a - w₁ - p - w₂ - a`!
      by_cases hw12 : w₁ = w₂
      · exact hw12
      · exfalso
        have hpw1 : G₂.adj p w₁ := by
          have h := isAdjChain_get P₁.adjChain 0 (by rw [h1]; simp); simpa [h1] using h
        have hpw2 : G₂.adj p w₂ := by
          have h := isAdjChain_get P₂.adjChain 0 (by rw [h2]; simp); simpa [h2] using h
        have hne_ap : a ≠ p := by intro heq; rw [← heq, ha] at hp; contradiction
        exact hgirth.no_c4 a w₁ p w₂ hne_ap hw12
          haw1 (G.symm hpw1.2.2) hpw2.2.2 (G.symm haw2)
    · -- `P₁ = [p, w₁]`, `P₂` length 3 (`hpW2`): `w₁` is `p`'s unique neighbor = `P₂.verts[1]`, then `[w₁, w₂]` edge -> triangle!
      exfalso
      have h01_1 : G₂.adj p w₁ := by
        have := isAdjChain_get P₁.adjChain 0 (by rw [h1]; simp); simpa [h1] using this
      have h01_2 : G₂.adj p (P₂.verts[1]'(by omega)) := by
        have h := isAdjChain_get P₂.adjChain 0 (by omega)
        have h0_eq : P₂.verts[0]'(by omega) = p := P₂.get_zero (by omega)
        have h1_eq : P₂.verts[0 + 1]'(by omega) = P₂.verts[1]'(by omega) := getElem_congr_idx _ _ (by omega)
        rw [h0_eq, h1_eq] at h; exact h
      have heqv := h_leaf p hpW2 w₁ (P₂.verts[1]'(by omega)) h01_1.2.1 h01_2.2.1 h01_1.2.2 h01_2.2.2
      have h12 : G₂.adj (P₂.verts[1]'(by omega)) w₂ := by
        have h := isAdjChain_get P₂.adjChain 1 (by omega)
        have hlast := P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length)
        have h2_eq : P₂.verts[1 + 1]'(by omega) = w₂ := (getElem_congr_idx _ _ (by omega)).trans hlast
        rw [h2_eq] at h; exact h
      rw [← heqv] at h12
      exact hgirth.no_c3 a w₁ w₂ haw1 h12.2.2 (G.symm haw2)
    · -- Symmetric: `P₁` length 3, `p = w₂`
      by_cases hw12 : w₁ = w₂
      · exact hw12
      · exfalso
        have hh2 := P₂.head_eq; rw [h2] at hh2; simp at hh2
        have h01 : G₂.adj w₂ (P₁.verts[1]'(by omega)) := by
          have h := isAdjChain_get P₁.adjChain 0 (by omega)
          have h0_eq : P₁.verts[0]'(by omega) = w₂ := (P₁.get_zero (by omega)).trans hh2.symm
          have h1_eq : P₁.verts[0 + 1]'(by omega) = P₁.verts[1]'(by omega) := getElem_congr_idx _ _ (by omega)
          rw [h0_eq, h1_eq] at h; exact h
        have h12 : G₂.adj (P₁.verts[1]'(by omega)) w₁ := by
          have h := isAdjChain_get P₁.adjChain 1 (by omega)
          have hlast := P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length)
          have h2_eq : P₁.verts[1 + 1]'(by omega) = w₁ := (getElem_congr_idx _ _ (by omega)).trans hlast
          rw [h2_eq] at h; exact h
        have hne_au : a ≠ P₁.verts[1]'(by omega) := by
          intro heq; have h2t := h01.2.1; rw [← heq, ha] at h2t; contradiction
        exact hgirth.no_c4 a w₂ (P₁.verts[1]'(by omega)) w₁ hne_au (Ne.symm hw12)
          haw2 h01.2.2 h12.2.2 (G.symm haw1)
    · -- `P₁` length 3, `P₂ = [p, w₂]` -> triangle!
      exfalso
      have h01_2 : G₂.adj p w₂ := by
        have := isAdjChain_get P₂.adjChain 0 (by rw [h2]; simp); simpa [h2] using this
      have h01_1 : G₂.adj p (P₁.verts[1]'(by omega)) := by
        have h := isAdjChain_get P₁.adjChain 0 (by omega)
        have h0_eq : P₁.verts[0]'(by omega) = p := P₁.get_zero (by omega)
        have h1_eq : P₁.verts[0 + 1]'(by omega) = P₁.verts[1]'(by omega) := getElem_congr_idx _ _ (by omega)
        rw [h0_eq, h1_eq] at h; exact h
      have heqv := h_leaf p hpW1 w₂ (P₁.verts[1]'(by omega)) h01_2.2.1 h01_1.2.1 h01_2.2.2 h01_1.2.2
      have h12 : G₂.adj (P₁.verts[1]'(by omega)) w₁ := by
        have h := isAdjChain_get P₁.adjChain 1 (by omega)
        have hlast := P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length)
        have h2_eq : P₁.verts[1 + 1]'(by omega) = w₁ := (getElem_congr_idx _ _ (by omega)).trans hlast
        rw [h2_eq] at h; exact h
      rw [← heqv] at h12
      exact hgirth.no_c3 a w₂ w₁ haw2 h12.2.2 (G.symm haw1)
    · -- Both length 3: `P₁ = [p, u, w₁]` and `P₂ = [p, u, w₂]` -> `C₄` `a - w₁ - u - w₂ - a`!
      by_cases hw12 : w₁ = w₂
      · exact hw12
      · exfalso
        have h01_1 : G₂.adj p (P₁.verts[1]'(by omega)) := by
          have h := isAdjChain_get P₁.adjChain 0 (by omega)
          have h0_eq : P₁.verts[0]'(by omega) = p := P₁.get_zero (by omega)
          have h1_eq : P₁.verts[0 + 1]'(by omega) = P₁.verts[1]'(by omega) := getElem_congr_idx _ _ (by omega)
          rw [h0_eq, h1_eq] at h; exact h
        have h01_2 : G₂.adj p (P₂.verts[1]'(by omega)) := by
          have h := isAdjChain_get P₂.adjChain 0 (by omega)
          have h0_eq : P₂.verts[0]'(by omega) = p := P₂.get_zero (by omega)
          have h1_eq : P₂.verts[0 + 1]'(by omega) = P₂.verts[1]'(by omega) := getElem_congr_idx _ _ (by omega)
          rw [h0_eq, h1_eq] at h; exact h
        have hu_eq := h_leaf p hpW1 _ _ h01_1.2.1 h01_2.2.1 h01_1.2.2 h01_2.2.2
        have h12_1 : G₂.adj (P₁.verts[1]'(by omega)) w₁ := by
          have h := isAdjChain_get P₁.adjChain 1 (by omega)
          have hlast := P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length)
          have h2_eq : P₁.verts[1 + 1]'(by omega) = w₁ := (getElem_congr_idx _ _ (by omega)).trans hlast
          rw [h2_eq] at h; exact h
        have h12_2 : G₂.adj (P₁.verts[1]'(by omega)) w₂ := by
          rw [hu_eq]
          have h := isAdjChain_get P₂.adjChain 1 (by omega)
          have hlast := P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length)
          have h2_eq : P₂.verts[1 + 1]'(by omega) = w₂ := (getElem_congr_idx _ _ (by omega)).trans hlast
          rw [h2_eq] at h; exact h
        have hne_au : a ≠ P₁.verts[1]'(by omega) := by
          intro heq; have h2t := h12_1.1; rw [← heq, ha] at h2t; contradiction
        exact hgirth.no_c4 a w₁ (P₁.verts[1]'(by omega)) w₂ hne_au hw12
          haw1 (G.symm h12_1.2.2) h12_2.2.2 (G.symm haw2)
  exact lemma3_star_separated_cut G inV2 h_one φ₁ hgood₁ φ₂' hgood₂' hsep'

end LeafBoundary

end Problem14
