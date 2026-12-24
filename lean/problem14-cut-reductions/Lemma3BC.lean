/-
Lemma3BC.lean
Formalization of Theorem A (Edge-Split Lemma 3B) and Theorem B (Lemma 3C — Post-F+ Escape Cut)
(using Lean 4.36.0 core, no Mathlib).
-/

import GoodLabeling
import Lemma3

namespace Problem14

/-! ## Edge Code Upper Bound & Lexicographic Helper -/

/-- Upper bound on `edgeCode n u v`: strictly below `↑(n * n + 1)`. -/
theorem edgeCode_lt_bound (n : Nat) (u v : Fin n) : edgeCode n u v < ↑(n * n + 1) := by
  unfold edgeCode
  have hu := u.isLt; have hv := v.isLt
  have hmax : max u.val v.val < n := Nat.max_lt.mpr ⟨hu, hv⟩
  have hmin : min u.val v.val < n := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hu
  have hle : min u.val v.val * n + max u.val v.val < (min u.val v.val + 1) * n := by
    rw [Nat.succ_mul]; omega
  have hmul : (min u.val v.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hmin
  have hnat : min u.val v.val * n + max u.val v.val < n * n + 1 := by omega
  exact Int.ofNat_lt.mpr hnat

/-- Lexicographic strict order on `(r, c)` with `0 ≤ c₁, c₂ < B`: `r₁ < r₂ → r₁ * B + c₁ < r₂ * B + c₂`. -/
theorem lex_int_lt {r₁ r₂ c₁ c₂ B : Int} (hB : 0 < B) (hc1 : c₁ < B) (hc2 : 0 ≤ c₂)
    (hr : r₁ < r₂) : r₁ * B + c₁ < r₂ * B + c₂ := by
  have h1 : r₁ * B + c₁ < (r₁ + 1) * B := by rw [Int.add_mul, Int.one_mul]; omega
  have h2 : (r₁ + 1) * B ≤ r₂ * B := Int.mul_le_mul_of_nonneg_right hr (by omega)
  omega

/-- Lexicographic equality on `(r, c)` with `0 ≤ c₁, c₂ < B`: `r₁ * B + c₁ = r₂ * B + c₂ → r₁ = r₂ ∧ c₁ = c₂`. -/
theorem lex_int_eq {r₁ r₂ c₁ c₂ B : Int} (_hB : 0 < B)
    (hc1_lo : 0 ≤ c₁) (hc1_hi : c₁ < B) (hc2_lo : 0 ≤ c₂) (hc2_hi : c₂ < B)
    (heq : r₁ * B + c₁ = r₂ * B + c₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  have hlt1 : ¬(r₁ < r₂) := by
    intro hr
    have h1 : r₁ * B + c₁ < (r₁ + 1) * B := by rw [Int.add_mul, Int.one_mul]; omega
    have h2 : (r₁ + 1) * B ≤ r₂ * B := Int.mul_le_mul_of_nonneg_right hr (by omega)
    omega
  have hlt2 : ¬(r₂ < r₁) := by
    intro hr
    have h1 : r₂ * B + c₂ < (r₂ + 1) * B := by rw [Int.add_mul, Int.one_mul]; omega
    have h2 : (r₂ + 1) * B ≤ r₁ * B := Int.mul_le_mul_of_nonneg_right hr (by omega)
    omega
  have hr : r₁ = r₂ := by omega
  subst hr
  exact ⟨rfl, by omega⟩

/-! ## Shared Path Helpers for Subgraphs and Band Decompositions -/

/-- Lift an `IncPath` from `G.restrictEdges E hE` to `G` under the same `φ.restrict`. -/
def IncPath.ofRestrictEdges {n : Nat} {G : SimpleGraph n} {E : Fin n → Fin n → Prop}
    {hE : ∀ {u v}, E u v → E v u} (φ : EdgeLabeling G) {u v : Fin n}
    (P : IncPath (G.restrictEdges E hE) (φ.restrict (fun h => h.1)) u v) :
    IncPath G φ u v :=
  IncPath.mapSubgraph (fun {x y} (h : (G.restrictEdges E hE).adj x y) => h.1) (fun _ => rfl) P

/-- Cast endpoints of an `IncPath` along equalities without rewriting inside dependent terms. -/
def IncPath.castEnds {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G} {u u' v v' : Fin n}
    (P : IncPath G φ u v) (hu : u = u') (hv : v = v') : IncPath G φ u' v' where
  verts := P.verts
  head_eq := hu ▸ P.head_eq
  last_eq := hv ▸ P.last_eq
  nodup := P.nodup
  adjChain := P.adjChain
  incChain := P.incChain

theorem IncPath.adj_zero {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G} {u v : Fin n}
    (P : IncPath G φ u v) (h1 : 1 < P.verts.length) : G.adj u (P.verts[1]'h1) := by
  have h := isAdjChain_get P.adjChain 0 h1
  have h0 := P.get_zero (by omega)
  have heq0 : P.verts[0]'(by omega) = u := h0
  have heq1 : P.verts[0 + 1]'h1 = P.verts[1]'h1 := getElem_congr_idx (by omega) h1 (rfl : 0 + 1 = 1)
  rw [heq0, heq1] at h
  exact h

theorem IncPath.adj_at {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G} {u v : Fin n}
    (P : IncPath G φ u v) (k : Nat) (hk : k + 1 < P.verts.length) :
    G.adj (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) :=
  isAdjChain_get P.adjChain k hk

theorem list_head?_eq_some_get_zero {α : Type} {L : List α} (h : 0 < L.length) :
    L.head? = some (L[0]'h) := by
  cases L with
  | nil => simp at h
  | cons x xs => rfl

theorem list_take_two_eq {α : Type} {L : List α} (h2 : 1 < L.length) {a b : α}
    (h0 : L[0]'(by omega) = a) (h1 : L[1]'h2 = b) : L.take 2 = [a, b] := by
  cases L with
  | nil => simp at h2
  | cons x xs =>
    cases xs with
    | nil => simp at h2
    | cons y ys =>
      have hx : x = a := h0
      have hy : y = b := h1
      subst hx; subst hy; rfl

theorem list_take_one_eq {α : Type} {L : List α} (h1 : 0 < L.length) {a : α}
    (h0 : L[0]'h1 = a) : L.take 1 = [a] := by
  cases L with
  | nil => simp at h1
  | cons x xs =>
    have hx : x = a := h0
    subst hx; rfl

theorem list_drop_len2_eq {α : Type} {L : List α} {k : Nat} (hk : k + 2 = L.length)
    {a b : α} (h0 : L[k]'(by omega) = a) (h1 : L[k + 1]'(by omega) = b) :
    L.drop k = [a, b] := by
  have hl : (L.drop k).length = 2 := by rw [List.length_drop]; omega
  cases hd : L.drop k with
  | nil => rw [hd] at hl; simp at hl
  | cons x xs =>
    cases xs with
    | nil => rw [hd] at hl; simp at hl
    | cons y ys =>
      cases ys with
      | cons z zs => rw [hd] at hl; simp at hl
      | nil =>
        have hx : x = a := by
          have h0' : (L.drop k)[0]'(by rw [hd]; simp) = x := by simp [hd]
          rw [List.getElem_drop] at h0'
          exact h0'.symm.trans ((getElem_congr_idx (by omega) (by omega) (Nat.add_zero k)).trans h0)
        have hy : y = b := by
          have h1' : (L.drop k)[1]'(by rw [hd]; simp) = y := by simp [hd]
          rw [List.getElem_drop] at h1'
          exact h1'.symm.trans h1
        rw [hx, hy]

/-- Minimal-index search for a boolean predicate on vertices of an `IncPath`. -/
theorem exists_first_false_from {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    {u v : Fin n} (P : IncPath G φ u v) (pred : Fin n → Bool) (hu : pred u = true)
    (hnot : ¬ ∀ i (hi : i < P.verts.length), pred (P.verts[i]'hi) = true) :
    ∃ k, ∃ (hk : k + 1 < P.verts.length),
      (∀ i (hi : i ≤ k), pred (P.verts[i]'(by omega)) = true) ∧
      pred (P.verts[k + 1]'hk) = false := by
  have hex : ∃ m, ∃ (hm : m < P.verts.length), pred (P.verts[m]'hm) = false := by
    refine Classical.byContradiction fun hno => hnot fun i hi => ?_
    cases hc : pred (P.verts[i]'hi)
    · exact absurd ⟨i, hi, hc⟩ hno
    · rfl
  have hmin : ∀ N, (∃ m, ∃ (hm : m < P.verts.length), m ≤ N ∧ pred (P.verts[m]'hm) = false) →
      ∃ k, ∃ (hk : k + 1 < P.verts.length),
        (∀ i (hi : i ≤ k), pred (P.verts[i]'(by omega)) = true) ∧
        pred (P.verts[k + 1]'hk) = false := by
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
      by_cases hexN : ∃ m', ∃ (hm' : m' < P.verts.length), m' ≤ N ∧ pred (P.verts[m']'hm') = false
      · exact ih hexN
      · have hgt : N < m := Classical.byContradiction fun hle => hexN ⟨m, hm, by omega, hmf⟩
        have hm_eq : m = N + 1 := by omega
        subst hm_eq
        refine ⟨N, hm, ?_, hmf⟩
        intro i hi
        cases hc : pred (P.verts[i]'(by omega))
        · exact absurd ⟨i, by omega, hi, hc⟩ hexN
        · rfl
  obtain ⟨m, hm, hmf⟩ := hex
  exact hmin m ⟨m, hm, Nat.le_refl m, hmf⟩

/-- Rebuild equality of two lists from equality of `k`-prefix, `m`-middle (`take`/`drop`), or prefix+drop. -/
theorem eq_of_take_eq_last_eq {α : Type} {L₁ L₂ : List α} {v : α}
    (hl1 : L₁.getLast? = some v) (hl2 : L₂.getLast? = some v)
    (hpref : L₁.take (L₁.length - 1) = L₂.take (L₂.length - 1)) : L₁ = L₂ := by
  obtain ⟨A₁, hA₁⟩ := exists_init_last hl1
  obtain ⟨A₂, hA₂⟩ := exists_init_last hl2
  have hl_A1 : A₁.length = L₁.length - 1 := by
    have : L₁.length = A₁.length + 1 := by rw [hA₁]; simp
    omega
  have hl_A2 : A₂.length = L₂.length - 1 := by
    have : L₂.length = A₂.length + 1 := by rw [hA₂]; simp
    omega
  have ht1 : L₁.take (L₁.length - 1) = A₁ := by rw [← hl_A1, hA₁, List.take_left]
  have ht2 : L₂.take (L₂.length - 1) = A₂ := by rw [← hl_A2, hA₂, List.take_left]
  rw [hA₁, hA₂, ← ht1, ← ht2, hpref]

/-- Extract a contiguous slice `[s..t]` of an `IncPath G φ u v` as an `IncPath` in
    `G.induced S` under `φS` when `φ` equals `φS + c` on `S × S`. -/
def IncPath.sliceInducedShift {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    (S : Fin n → Prop) (φS : EdgeLabeling (G.induced S)) (c : Int)
    (heq : ∀ {x y : Fin n}, S x → S y → G.adj x y → φ.val x y = φS.val x y + c)
    {u v : Fin n} (P : IncPath G φ u v) (s t : Nat) (hs : s ≤ t) (ht : t < P.verts.length)
    (hall : ∀ i (hi : s ≤ i ∧ i ≤ t), S (P.verts[i]'(by omega))) :
    IncPath (G.induced S) φS (P.verts[s]'(by omega)) (P.verts[t]'ht) :=
  let D := P.dropSuffix s (by omega)
  have hD_len : D.verts.length = P.verts.length - s := P.dropSuffix_length s (by omega)
  have hts_lt : t - s < D.verts.length := by omega
  let T := D.takePrefix (t - s) hts_lt
  have hT_len : T.verts.length = (t - s) + 1 := D.takePrefix_length (t - s) hts_lt
  have hT_S : ∀ i (hi : i < T.verts.length), S (T.verts[i]'hi) := fun i hi => by
    have hi_d : i < D.verts.length := by omega
    have h1 : T.verts[i]'hi = D.verts[i]'hi_d := D.takePrefix_getElem (t - s) hts_lt i hi
    have h2 : D.verts[i]'hi_d = P.verts[s + i]'(by omega) := P.dropSuffix_getElem s (by omega) i hi_d
    rw [h1, h2]
    exact hall (s + i) ⟨by omega, by omega⟩
  let Q := IncPath.toInducedShift S φS c heq T hT_S
  have hstart : T.verts[0]'(by omega) = P.verts[s]'(by omega) := by
    have h0_d : 0 < D.verts.length := by omega
    have h1 : T.verts[0]'(by omega) = D.verts[0]'h0_d :=
      D.takePrefix_getElem (t - s) hts_lt 0 (by change 0 < T.verts.length; omega)
    have h2 : D.verts[0]'h0_d = P.verts[s + 0]'(by omega) := P.dropSuffix_getElem s (by omega) 0 h0_d
    exact (h1.trans h2).trans (getElem_congr_idx (by omega) (by omega) (Nat.add_zero s))
  have hend : T.verts[T.verts.length - 1]'(by omega) = P.verts[t]'ht := by
    have h1 : T.verts[T.verts.length - 1]'(by omega) = D.verts[t - s]'hts_lt := by
      have hsub := D.takePrefix_getElem (t - s) hts_lt (T.verts.length - 1)
        (by change T.verts.length - 1 < T.verts.length; omega)
      exact hsub.trans (getElem_congr_idx (by omega) hts_lt (by omega))
    have h2 : D.verts[t - s]'hts_lt = P.verts[s + (t - s)]'(by omega) :=
      P.dropSuffix_getElem s (by omega) (t - s) hts_lt
    exact (h1.trans h2).trans (getElem_congr_idx (by omega) ht (by omega))
  have hhead : Q.verts.head? = some (P.verts[s]'(by omega)) :=
    (list_head?_eq_some_get_zero (by omega : 0 < T.verts.length)).trans (congrArg some hstart)
  have hlast : Q.verts.getLast? = some (P.verts[t]'ht) := by
    have hne : T.verts ≠ [] := by intro h0; rw [h0] at hT_len; simp at hT_len
    have hTl : T.verts.getLast? = some (T.verts[T.verts.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    exact hTl.trans (congrArg some hend)
  { verts := Q.verts, head_eq := hhead, last_eq := hlast, nodup := Q.nodup,
    adjChain := Q.adjChain, incChain := Q.incChain }

theorem IncPath.sliceInducedShift_verts {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    (S : Fin n → Prop) (φS : EdgeLabeling (G.induced S)) (c : Int)
    (heq : ∀ {x y : Fin n}, S x → S y → G.adj x y → φ.val x y = φS.val x y + c)
    {u v : Fin n} (P : IncPath G φ u v) (s t : Nat) (hs : s ≤ t) (ht : t < P.verts.length)
    (hall : ∀ i (hi : s ≤ i ∧ i ≤ t), S (P.verts[i]'(by omega))) :
    (P.sliceInducedShift S φS c heq s t hs ht hall).verts = (P.verts.drop s).take (t - s + 1) := rfl

/-! ## Theorem A: Edge-Split Lemma 3B -/

/-- Condition `(C1)` of Edge-Split Lemma 3B: no boundary vertex in `W⁻` can reach any boundary
    vertex in `W⁺` in `G[V₂]` under `φ₂`. -/
def IsEdgeSplitC1 {n : Nat} (G : SimpleGraph n) (inV2 inWPlus : Fin n → Bool)
    (φ₂ : EdgeLabeling (G.induced (fun v => inV2 v = true))) : Prop :=
  ∀ w₁ w₂ : Fin n, IsBoundaryV2 G inV2 w₁ → inWPlus w₁ = false →
    IsBoundaryV2 G inV2 w₂ → inWPlus w₂ = true →
    ¬ Reachable (G.induced (fun v => inV2 v = true)) φ₂ w₁ w₂

/-- Condition `(C2')` of Edge-Split Lemma 3B: forward star-separation for `W⁻` in `G[V₂]`. -/
def IsEdgeSplitC2' {n : Nat} (G : SimpleGraph n) (inV2 inWPlus : Fin n → Bool)
    (φ₂ : EdgeLabeling (G.induced (fun v => inV2 v = true))) : Prop :=
  ∀ a : Fin n, inV2 a = false → ∀ p w₁ w₂ : Fin n,
    inV2 p = true → inV2 w₁ = true → inV2 w₂ = true →
    inWPlus w₁ = false → inWPlus w₂ = false →
    G.adj a w₁ → G.adj a w₂ →
    Reachable (G.induced (fun v => inV2 v = true)) φ₂ w₁ p →
    Reachable (G.induced (fun v => inV2 v = true)) φ₂ w₂ p →
    w₁ = w₂

/-- Condition `(C3')` of Edge-Split Lemma 3B: backward star-separation for `W⁺` in `G[V₂]`. -/
def IsEdgeSplitC3' {n : Nat} (G : SimpleGraph n) (inV2 inWPlus : Fin n → Bool)
    (φ₂ : EdgeLabeling (G.induced (fun v => inV2 v = true))) : Prop :=
  ∀ a : Fin n, inV2 a = false → ∀ p w₁ w₂ : Fin n,
    inV2 p = true → inV2 w₁ = true → inV2 w₂ = true →
    inWPlus w₁ = true → inWPlus w₂ = true →
    G.adj a w₁ → G.adj a w₂ →
    Reachable (G.induced (fun v => inV2 v = true)) φ₂ p w₁ →
    Reachable (G.induced (fun v => inV2 v = true)) φ₂ p w₂ →
    w₁ = w₂

/-- Whether a cut edge `(u, v)` belongs to `F⁺` (its `V₂`-endpoint has `inWPlus = true`). -/
private def cutInWPlus {n : Nat} (inV2 inWPlus : Fin n → Bool) (u v : Fin n) : Bool :=
  if inV2 u then inWPlus u else inWPlus v

private theorem cutInWPlus_symm {n : Nat} (inV2 inWPlus : Fin n → Bool) (u v : Fin n)
    (hne : inV2 u ≠ inV2 v) : cutInWPlus inV2 inWPlus u v = cutInWPlus inV2 inWPlus v u := by
  unfold cutInWPlus
  cases hu : inV2 u <;> cases hv : inV2 v
  · exact absurd (hu.trans hv.symm) hne
  · simp
  · simp
  · exact absurd (hu.trans hv.symm) hne

/-- Band-separated labeling `F⁻ < E₁, E₂ < F⁺` for Edge-Split Lemma 3B. -/
private noncomputable def edgeSplitLabeling {n : Nat} (G : SimpleGraph n)
    (inV2 inWPlus : Fin n → Bool)
    (φ₁ : EdgeLabeling (G.induced (fun v => inV2 v = false)))
    (φ₂ : EdgeLabeling (G.induced (fun v => inV2 v = true))) : EdgeLabeling G :=
  { val := fun u v =>
      if inV2 u = false ∧ inV2 v = false then φ₁.normalize.val u v
      else if inV2 u = true ∧ inV2 v = true then φ₂.normalize.val u v + (2 * boundAbs φ₁ + 1)
      else if cutInWPlus inV2 inWPlus u v then
        (2 * boundAbs φ₁ + 1) + (2 * boundAbs φ₂ + 1) + 1 + edgeCode n u v
      else -1 - edgeCode n u v
    symm := fun u v => by
      cases hu : inV2 u <;> cases hv : inV2 v
      · simp [φ₁.normalize.symm]
      · have hcp : cutInWPlus inV2 inWPlus u v = cutInWPlus inV2 inWPlus v u :=
          cutInWPlus_symm inV2 inWPlus u v (by rw [hu, hv]; decide)
        simp [hcp, edgeCode_symm]
      · have hcp : cutInWPlus inV2 inWPlus u v = cutInWPlus inV2 inWPlus v u :=
          cutInWPlus_symm inV2 inWPlus u v (by rw [hu, hv]; decide)
        simp [hcp, edgeCode_symm]
      · simp [φ₂.normalize.symm]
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
      · cases hp2 : cutInWPlus inV2 inWPlus x y <;> simp only [hp2, Bool.false_eq_true, ↓reduceIte] at heq <;> omega
      · cases hp2 : cutInWPlus inV2 inWPlus x y <;> simp only [hp2, Bool.false_eq_true, ↓reduceIte] at heq <;> omega
      · omega
      · cases hp1 : cutInWPlus inV2 inWPlus u v <;> simp only [hp1, Bool.false_eq_true, ↓reduceIte] at heq <;> omega
      · cases hp1 : cutInWPlus inV2 inWPlus u v <;> cases hp2 : cutInWPlus inV2 inWPlus x y <;>
          simp only [hp1, hp2, Bool.false_eq_true, ↓reduceIte] at heq
        · exact edgeCode_inj n (by omega)
        · omega
        · omega
        · exact edgeCode_inj n (by omega)
      · cases hp1 : cutInWPlus inV2 inWPlus u v <;> cases hp2 : cutInWPlus inV2 inWPlus x y <;>
          simp only [hp1, hp2, Bool.false_eq_true, ↓reduceIte] at heq
        · exact edgeCode_inj n (by omega)
        · omega
        · omega
        · exact edgeCode_inj n (by omega)
      · cases hp1 : cutInWPlus inV2 inWPlus u v <;> simp only [hp1, Bool.false_eq_true, ↓reduceIte] at heq <;> omega
      · cases hp1 : cutInWPlus inV2 inWPlus u v <;> simp only [hp1, Bool.false_eq_true, ↓reduceIte] at heq <;> omega
      · cases hp1 : cutInWPlus inV2 inWPlus u v <;> cases hp2 : cutInWPlus inV2 inWPlus x y <;>
          simp only [hp1, hp2, Bool.false_eq_true, ↓reduceIte] at heq
        · exact edgeCode_inj n (by omega)
        · omega
        · omega
        · exact edgeCode_inj n (by omega)
      · cases hp1 : cutInWPlus inV2 inWPlus u v <;> cases hp2 : cutInWPlus inV2 inWPlus x y <;>
          simp only [hp1, hp2, Bool.false_eq_true, ↓reduceIte] at heq
        · exact edgeCode_inj n (by omega)
        · omega
        · omega
        · exact edgeCode_inj n (by omega)
      · cases hp1 : cutInWPlus inV2 inWPlus u v <;> simp only [hp1, Bool.false_eq_true, ↓reduceIte] at heq <;> omega
      · omega
      · cases hp2 : cutInWPlus inV2 inWPlus x y <;> simp only [hp2, Bool.false_eq_true, ↓reduceIte] at heq <;> omega
      · cases hp2 : cutInWPlus inV2 inWPlus x y <;> simp only [hp2, Bool.false_eq_true, ↓reduceIte] at heq <;> omega
      · exact φ₂.normalize.adj_inj ⟨hu, hv, huv⟩ ⟨hx, hy, hxy⟩ (by omega) }

/-- **Theorem A (Edge-Split Lemma 3B)**:
    Under a 1-island `V₁ ⊔ V₂` with boundary split `W = W⁻ ⊔ W⁺` (`inWPlus`), if `φ₁` is good on
    `G[V₁]`, `φ₂` is good on `G[V₂]`, and `(C1)`, `(C2')`, `(C3')` hold, then `G` admits a good
    edge-labeling via `F⁻ < E₁, E₂ < F⁺`. -/
theorem lemma3B_edge_split {n : Nat} (G : SimpleGraph n) (inV2 inWPlus : Fin n → Bool)
    (h_one : IsOneIsland G inV2)
    (φ₁ : EdgeLabeling (G.induced (fun v => inV2 v = false))) (hgood₁ : IsGood _ φ₁)
    (φ₂ : EdgeLabeling (G.induced (fun v => inV2 v = true))) (hgood₂ : IsGood _ φ₂)
    (hC1 : IsEdgeSplitC1 G inV2 inWPlus φ₂)
    (hC2 : IsEdgeSplitC2' G inV2 inWPlus φ₂)
    (hC3 : IsEdgeSplitC3' G inV2 inWPlus φ₂) :
    HasGoodLabeling G := by
  let φ := edgeSplitLabeling G inV2 inWPlus φ₁ φ₂
  refine ⟨φ, ?_⟩
  let G₁ := G.induced (fun v => inV2 v = false)
  let G₂ := G.induced (fun v => inV2 v = true)
  let M₁ := 2 * boundAbs φ₁ + 1
  let M₂ := 2 * boundAbs φ₂ + 1
  have hM₁ : 0 ≤ boundAbs φ₁ := boundAbs_nonneg φ₁
  have hM₂ : 0 ≤ boundAbs φ₂ := boundAbs_nonneg φ₂
  -- Exact band bounds
  have hFminus_neg : ∀ x y, inV2 x ≠ inV2 y → cutInWPlus inV2 inWPlus x y = false →
      φ.val x y ≤ -1 := by
    intro x y hne hcp
    have ec := edgeCode_nonneg n x y
    dsimp only [φ, edgeSplitLabeling]
    cases hx : inV2 x <;> cases hy : inV2 y <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte]
    · exact absurd (hx.trans hy.symm) hne
    · simp only [hcp, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [hcp, Bool.false_eq_true, ↓reduceIte]; omega
    · exact absurd (hx.trans hy.symm) hne
  have hFplus_gt : ∀ x y, inV2 x ≠ inV2 y → cutInWPlus inV2 inWPlus x y = true →
      M₁ + M₂ + 1 ≤ φ.val x y := by
    intro x y hne hcp
    have ec := edgeCode_nonneg n x y
    dsimp only [φ, edgeSplitLabeling, M₁, M₂]
    cases hx : inV2 x <;> cases hy : inV2 y <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte]
    · exact absurd (hx.trans hy.symm) hne
    · simp only [hcp, ↓reduceIte]; omega
    · simp only [hcp, ↓reduceIte]; omega
    · exact absurd (hx.trans hy.symm) hne
  have hInt_bounds : ∀ x y, inV2 x = inV2 y → 1 ≤ φ.val x y ∧ φ.val x y ≤ M₁ + M₂ := by
    intro x y heq
    have b1 := φ₁.normalize_bounds x y
    have b2 := φ₂.normalize_bounds x y
    dsimp only [φ, edgeSplitLabeling, M₁, M₂]
    cases hx : inV2 x <;> cases hy : inV2 y <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte]
    · omega
    · rw [hx] at heq; rw [hy] at heq; contradiction
    · rw [hx] at heq; rw [hy] at heq; contradiction
    · omega
  have hV1_val : ∀ x y, inV2 x = false → inV2 y = false → G.adj x y →
      φ.val x y = φ₁.val x y + (boundAbs φ₁ + 1) := by
    intro x y hx hy _
    dsimp only [φ, edgeSplitLabeling]
    simp only [hx, hy, and_self, ↓reduceIte, EdgeLabeling.normalize, EdgeLabeling.shift]
  have hV2_val : ∀ x y, inV2 x = true → inV2 y = true → G.adj x y →
      φ.val x y = φ₂.val x y + (boundAbs φ₂ + 1 + M₁) := by
    intro x y hx hy _
    dsimp only [φ, edgeSplitLabeling, M₁]
    simp only [hx, hy, Bool.true_eq_false, and_self, ↓reduceIte,
      EdgeLabeling.normalize, EdgeLabeling.shift]
    omega
  -- Monotonicity consequences of `F⁻ < E₁, E₂ < F⁺`:
  -- (A) No `F⁻` edge can occur at or after index `k+1` if edge `k` is in `E₁ ∪ E₂ ∪ F⁺` (label ≥ 1):
  have no_Fminus_after_ge1 : ∀ {u v} (P : IncPath G φ u v) (k : Nat) (hk : k + 1 < P.verts.length),
      1 ≤ φ.val (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) →
      ∀ j (hj : j + 1 < P.verts.length), k < j →
      inV2 (P.verts[j]'(by omega)) = inV2 (P.verts[j + 1]'hj) ∨
      cutInWPlus inV2 inWPlus (P.verts[j]'(by omega)) (P.verts[j + 1]'hj) = true := by
    intro u v P k hk hge j hj hkj
    have hlt := no_low_edge_after P 1 hk hge hj hkj
    cases hne : Bool.decEq (inV2 (P.verts[j]'(by omega))) (inV2 (P.verts[j + 1]'hj)) with
    | isTrue heq => exact Or.inl heq
    | isFalse hne' =>
      right
      cases hcp : cutInWPlus inV2 inWPlus (P.verts[j]'(by omega)) (P.verts[j + 1]'hj)
      · exfalso; have := hFminus_neg _ _ hne' hcp; omega
      · rfl
  -- (B) After an `F⁺` edge at `k` (`> M₁ + M₂`), every edge `j > k` is ALSO in `F⁺`,
  -- AND by `IsOneIsland` + `Nodup`, `j` can only be `k + 1` with `P.verts[k] ∈ V₂, P.verts[k+1] ∈ V₁, P.verts[k+2] ∈ V₂` and `k + 3 = len`!
  have Fplus_end : ∀ {u v} (P : IncPath G φ u v) (k : Nat) (hk : k + 1 < P.verts.length),
      inV2 (P.verts[k]'(by omega)) ≠ inV2 (P.verts[k + 1]'hk) →
      cutInWPlus inV2 inWPlus (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) = true →
      k + 2 = P.verts.length ∨
      (inV2 (P.verts[k]'(by omega)) = true ∧ inV2 (P.verts[k + 1]'hk) = false ∧
        ∃ (hk2 : k + 2 < P.verts.length), k + 3 = P.verts.length ∧
          inV2 (P.verts[k + 2]'hk2) = true ∧ inWPlus (P.verts[k + 2]'hk2) = true) := by
    intro u v P k hk hne hcp
    by_cases h2 : k + 2 = P.verts.length
    · exact Or.inl h2
    · right
      have hk2 : k + 2 < P.verts.length := by omega
      have hge := hFplus_gt _ _ hne hcp
      have hinc1 := isIncChain_get P.incChain k hk2
      have hadj1 := isAdjChain_get P.adjChain k (by omega)
      have hadj2 := isAdjChain_get P.adjChain (k + 1) hk2
      have hdiff12 : inV2 (P.verts[k + 1]'hk) ≠ inV2 (P.verts[k + 2]'hk2) := by
        intro heq; have := (hInt_bounds _ _ heq).2; omega
      have hcp12 : cutInWPlus inV2 inWPlus (P.verts[k + 1]'hk) (P.verts[k + 2]'hk2) = true := by
        cases hc : cutInWPlus inV2 inWPlus (P.verts[k + 1]'hk) (P.verts[k + 2]'hk2)
        · exfalso; have := hFminus_neg _ _ hdiff12 hc; omega
        · rfl
      cases hk1t : inV2 (P.verts[k + 1]'hk)
      · have hkt : inV2 (P.verts[k]'(by omega)) = true := by
          cases hc : inV2 (P.verts[k]'(by omega))
          · exact absurd (hc.trans hk1t.symm) hne
          · rfl
        have hk2t : inV2 (P.verts[k + 2]'hk2) = true := by
          cases hc : inV2 (P.verts[k + 2]'hk2)
          · exact absurd (hk1t.trans hc.symm) hdiff12
          · rfl
        have hw2p : inWPlus (P.verts[k + 2]'hk2) = true := by
          dsimp [cutInWPlus] at hcp12
          simp only [hk1t, Bool.false_eq_true, ↓reduceIte] at hcp12
          exact hcp12
        refine ⟨hkt, rfl, hk2, ?_, hk2t, hw2p⟩
        by_cases h3 : k + 3 = P.verts.length
        · exact h3
        · exfalso
          have hk3 : k + 3 < P.verts.length := by omega
          have hinc2 := isIncChain_get P.incChain (k + 1) hk3
          rw [getElem_congr_idx (by omega) (by omega) (by omega : k + 1 + 1 = k + 2),
              getElem_congr_idx (by omega) (by omega) (by omega : k + 1 + 2 = k + 3)] at hinc2
          have hadj3 := isAdjChain_get P.adjChain (k + 2) hk3
          have hge12 := hFplus_gt _ _ hdiff12 hcp12
          cases hc3 : inV2 (P.verts[k + 3]'hk3)
          · have heqv := h_one (P.verts[k + 2]'hk2) hk2t (P.verts[k + 1]'hk) (P.verts[k + 3]'hk3)
              hk1t hc3 (G.symm hadj2) hadj3
            exact absurd (nodup_getElem_inj P.nodup (by omega) (by omega) heqv) (by omega)
          · have := (hInt_bounds (P.verts[k + 2]'hk2) (P.verts[k + 3]'hk3) (by rw [hk2t, hc3])).2
            omega
      · exfalso
        have hkf : inV2 (P.verts[k]'(by omega)) = false := by
          cases hc : inV2 (P.verts[k]'(by omega))
          · rfl
          · exact absurd (hc.trans hk1t.symm) hne
        have hk2f : inV2 (P.verts[k + 2]'hk2) = false := by
          cases hc : inV2 (P.verts[k + 2]'hk2)
          · rfl
          · exact absurd (hk1t.trans hc.symm) hdiff12
        have heqv := h_one (P.verts[k + 1]'hk) hk1t (P.verts[k]'(by omega)) (P.verts[k + 2]'hk2)
          hkf hk2f (G.symm hadj1) hadj2
        exact absurd (nodup_getElem_inj P.nodup (by omega) (by omega) heqv) (by omega)
  -- (C) Symmetric `F⁻` start: if edge `k` (`k > 0`? no, ANY edge `k`) is in `F⁻`, no `E₁/E₂/F⁺` edge could have preceded it!
  -- Specifically: every edge `j < k` must be in `F⁻`, AND by `IsOneIsland` + `Nodup`:
  -- Either `k = 0`, OR `k = 1` with `verts[0] ∈ V₂ (W⁻)`, `verts[1] ∈ V₁`, `verts[2] ∈ V₂ (W⁻)`!
  have Fminus_start : ∀ {u v} (P : IncPath G φ u v) (k : Nat) (hk : k + 1 < P.verts.length),
      inV2 (P.verts[k]'(by omega)) ≠ inV2 (P.verts[k + 1]'hk) →
      cutInWPlus inV2 inWPlus (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) = false →
      k = 0 ∨
      (k = 1 ∧ ∃ (h0 : 0 < P.verts.length) (h2 : 2 < P.verts.length),
        inV2 (P.verts[0]'h0) = true ∧ inWPlus (P.verts[0]'h0) = false ∧
        inV2 (P.verts[1]'(by omega)) = false ∧
        inV2 (P.verts[2]'h2) = true ∧ inWPlus (P.verts[2]'h2) = false) := by
    intro u v P k hk hne hcp
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      have hneg := hFminus_neg _ _ hne hcp
      have hinc_prev := isIncChain_get P.incChain (k - 1) (by omega)
      rw [getElem_congr_idx (by omega) (by omega) (by omega : k - 1 + 1 = k),
          getElem_congr_idx (by omega) (by omega) (by omega : k - 1 + 2 = k + 1)] at hinc_prev
      have hadj_prev := isAdjChain_get P.adjChain (k - 1) (by omega)
      rw [getElem_congr_idx (by omega) (by omega) (by omega : k - 1 + 1 = k)] at hadj_prev
      have hadj_curr := isAdjChain_get P.adjChain k hk
      have hdiff_prev : inV2 (P.verts[k - 1]'(by omega)) ≠ inV2 (P.verts[k]'(by omega)) := by
        intro heq; have := (hInt_bounds _ _ heq).1; omega
      have hcp_prev : cutInWPlus inV2 inWPlus (P.verts[k - 1]'(by omega)) (P.verts[k]'(by omega)) = false := by
        cases hc : cutInWPlus inV2 inWPlus (P.verts[k - 1]'(by omega)) (P.verts[k]'(by omega))
        · rfl
        · exfalso; have := hFplus_gt _ _ hdiff_prev hc; omega
      cases hkt : inV2 (P.verts[k]'(by omega))
      · -- `verts[k] ∈ V₁`, so `verts[k-1] ∈ V₂ (W⁻)` and `verts[k+1] ∈ V₂ (W⁻)`
        have hkm1_t : inV2 (P.verts[k - 1]'(by omega)) = true := by
          cases hc : inV2 (P.verts[k - 1]'(by omega))
          · exact absurd (hc.trans hkt.symm) hdiff_prev
          · rfl
        have hkp1_t : inV2 (P.verts[k + 1]'hk) = true := by
          cases hc : inV2 (P.verts[k + 1]'hk)
          · exact absurd (hkt.trans hc.symm) hne
          · rfl
        have hw_km1 : inWPlus (P.verts[k - 1]'(by omega)) = false := by
          dsimp [cutInWPlus] at hcp_prev; simp only [hkm1_t, ↓reduceIte] at hcp_prev; exact hcp_prev
        have hw_kp1 : inWPlus (P.verts[k + 1]'hk) = false := by
          dsimp [cutInWPlus] at hcp; simp only [hkt, Bool.false_eq_true, ↓reduceIte] at hcp; exact hcp
        have hk1 : k = 1 := by
          by_cases hk1' : k = 1
          · exact hk1'
          · exfalso
            have hge2 : 2 ≤ k := by omega
            have hinc_pp := isIncChain_get P.incChain (k - 2) (by omega)
            rw [getElem_congr_idx (by omega) (by omega) (by omega : k - 2 + 1 = k - 1),
                getElem_congr_idx (by omega) (by omega) (by omega : k - 2 + 2 = k)] at hinc_pp
            have hadj_pp := isAdjChain_get P.adjChain (k - 2) (by omega)
            rw [getElem_congr_idx (by omega) (by omega) (by omega : k - 2 + 1 = k - 1)] at hadj_pp
            have hneg_prev := hFminus_neg _ _ hdiff_prev hcp_prev
            cases hc_pp : inV2 (P.verts[k - 2]'(by omega))
            · have heqv := h_one (P.verts[k - 1]'(by omega)) hkm1_t
                (P.verts[k - 2]'(by omega)) (P.verts[k]'(by omega))
                hc_pp hkt (G.symm hadj_pp) hadj_prev
              exact absurd (nodup_getElem_inj P.nodup (by omega) (by omega) heqv) (by omega)
            · have := (hInt_bounds (P.verts[k - 2]'(by omega)) (P.verts[k - 1]'(by omega)) (by rw [hc_pp, hkm1_t])).1
              omega
        subst hk1
        exact ⟨rfl, by omega, hk, hkm1_t, hw_km1, hkt, hkp1_t, hw_kp1⟩
      · -- `verts[k] ∈ V₂`, so `verts[k-1] ∈ V₁` and `verts[k+1] ∈ V₁`: forbidden by `IsOneIsland`!
        exfalso
        have hkm1_f : inV2 (P.verts[k - 1]'(by omega)) = false := by
          cases hc : inV2 (P.verts[k - 1]'(by omega))
          · rfl
          · exact absurd (hc.trans hkt.symm) hdiff_prev
        have hkp1_f : inV2 (P.verts[k + 1]'hk) = false := by
          cases hc : inV2 (P.verts[k + 1]'hk)
          · rfl
          · exact absurd (hkt.trans hc.symm) hne
        have heqv := h_one (P.verts[k]'(by omega)) hkt (P.verts[k - 1]'(by omega)) (P.verts[k + 1]'hk)
          hkm1_f hkp1_f (G.symm hadj_prev) hadj_curr
        exact absurd (nodup_getElem_inj P.nodup (by omega) (by omega) heqv) (by omega)
  -- Structural lemma 1: any `P : IncPath G φ u v` starting in `V₁` (`inV2 u = false`) has one of 3 shapes:
  --  (1A) all vertices in `V₁`;
  --  (1B) `0..len-2` in `V₁`, `v = verts[len-1] ∈ W⁺`;
  --  (1C) `verts[0] = u ∈ V₁`, `verts[1] ∈ W⁻`, and `1..len-1` all in `V₂`.
  have struct_from_V1 : ∀ {u v} (P : IncPath G φ u v), inV2 u = false →
      (∀ i (hi : i < P.verts.length), inV2 (P.verts[i]'hi) = false) ∨
      (2 ≤ P.verts.length ∧ inV2 v = true ∧ inWPlus v = true ∧
        ∀ i (hi : i + 1 < P.verts.length), inV2 (P.verts[i]'(by omega)) = false) ∨
      (∃ (h1 : 1 < P.verts.length), inV2 (P.verts[1]'h1) = true ∧ inWPlus (P.verts[1]'h1) = false ∧
        ∀ i (hi : 1 ≤ i ∧ i < P.verts.length), inV2 (P.verts[i]'hi.2) = true) := by
    intro u v P hu
    by_cases hall : ∀ i (hi : i < P.verts.length), inV2 (P.verts[i]'hi) = false
    · exact Or.inl hall
    · have hnot' : ¬ ∀ i (hi : i < P.verts.length), (!inV2 (P.verts[i]'hi)) = true := by
        intro h; apply hall; intro i hi
        have := h i hi; cases hc : inV2 (P.verts[i]'hi) <;> simp_all
      obtain ⟨k, hk, hpre, hkt⟩ := exists_first_false_from P (fun x => !inV2 x)
        (by simp [hu]) hnot'
      have hkt_t : inV2 (P.verts[k + 1]'hk) = true := by
        cases hc : inV2 (P.verts[k + 1]'hk) <;> simp_all
      have hpre_f : ∀ i (hi : i ≤ k), inV2 (P.verts[i]'(by omega)) = false := by
        intro i hi; have := hpre i hi; cases hc : inV2 (P.verts[i]'(by omega)) <;> simp_all
      have hdiff : inV2 (P.verts[k]'(by omega)) ≠ inV2 (P.verts[k + 1]'hk) := by
        rw [hpre_f k (Nat.le_refl k), hkt_t]; decide
      cases hcp : cutInWPlus inV2 inWPlus (P.verts[k]'(by omega)) (P.verts[k + 1]'hk)
      · -- `F⁻` edge at `k -> k+1`: `Fminus_start` forces `k = 0`!
        have hfs := Fminus_start P k hk hdiff hcp
        have hk0 : k = 0 := by
          rcases hfs with h | ⟨h1, h0, h2, h0t, _, h1f, _, _⟩
          · exact h
          · exfalso
            have hk_ge0 : 0 ≤ k := Nat.zero_le k
            have h0f := hpre_f 0 hk_ge0
            have h0eq := getElem_congr_idx (by omega) h0 (rfl : 0 = 0)
            rw [h0eq] at h0f; rw [h0f] at h0t; contradiction
        subst hk0
        have hw1_f : inWPlus (P.verts[1]'hk) = false := by
          dsimp [cutInWPlus] at hcp
          have h0f := hpre_f 0 (Nat.le_refl 0)
          rw [getElem_congr_idx (by omega) (by omega) (rfl : 0 = 0)] at h0f
          simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hcp
          exact hcp
        right; right; refine ⟨hk, hkt_t, hw1_f, ?_⟩
        by_cases hall2 : ∀ i (hi : 1 ≤ i ∧ i < P.verts.length), inV2 (P.verts[i]'hi.2) = true
        · exact hall2
        · exfalso
          let D := P.dropSuffix 1 (by omega)
          have hD_len : D.verts.length = P.verts.length - 1 := P.dropSuffix_length 1 (by omega)
          have hnot2 : ¬ ∀ i (hi : i < D.verts.length), inV2 (D.verts[i]'hi) = true := by
            intro h; apply hall2; rintro i ⟨hi1, hi2⟩
            have hi_d : i - 1 < D.verts.length := by omega
            have hidx := h (i - 1) hi_d
            rw [P.dropSuffix_getElem 1 (by omega) (i - 1) hi_d] at hidx
            rw [getElem_congr_idx (by omega) hi2 (by omega : 1 + (i - 1) = i)] at hidx
            exact hidx
          obtain ⟨j, hj, hjpre, hjf⟩ := exists_first_false_from D inV2 hkt_t hnot2
          have hj_lt : 1 + j + 1 < P.verts.length := by omega
          have hall_slice : ∀ i (hi : 1 ≤ i ∧ i ≤ 1 + j), inV2 (P.verts[i]'(by omega)) = true := by
            intro i ⟨hi1, hi2⟩
            have hij : i - 1 ≤ j := by omega
            have hidx := hjpre (i - 1) hij
            have hid : i - 1 < D.verts.length := by omega
            have hsub := P.dropSuffix_getElem 1 (by omega) (i - 1) hid
            rw [getElem_congr_idx (by omega) (by omega) (by omega : 1 + (i - 1) = i)] at hsub
            rw [← hsub]
            exact hidx
          have hreach : Reachable G₂ φ₂ (P.verts[1]'hk) (P.verts[1 + j]'(by omega)) :=
            ⟨P.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
              (fun hx hy hadj => hV2_val _ _ hx hy hadj) 1 (1 + j) (by omega) (by omega) hall_slice⟩
          have hj_t : inV2 (P.verts[1 + j]'(by omega)) = true := hall_slice (1 + j) ⟨by omega, Nat.le_refl _⟩
          have hjp1_f : inV2 (P.verts[1 + j + 1]'hj_lt) = false := by
            have hsub := P.dropSuffix_getElem 1 (by omega) (j + 1) hj
            rw [getElem_congr_idx (by omega) hj_lt (by omega : 1 + (j + 1) = 1 + j + 1)] at hsub
            rw [← hsub]; exact hjf
          have hdiff_j : inV2 (P.verts[1 + j]'(by omega)) ≠ inV2 (P.verts[1 + j + 1]'hj_lt) := by
            rw [hj_t, hjp1_f]; decide
          have hcp_j : cutInWPlus inV2 inWPlus (P.verts[1 + j]'(by omega)) (P.verts[1 + j + 1]'hj_lt) = true := by
            cases hc : cutInWPlus inV2 inWPlus (P.verts[1 + j]'(by omega)) (P.verts[1 + j + 1]'hj_lt)
            · exfalso
              rcases Fminus_start P (1 + j) hj_lt hdiff_j hc with h0 | ⟨h1, _, _, _, _, h1f, _, _⟩
              · omega
              · have heq1 : P.verts[1 + j]'(by omega) = P.verts[1]'hk :=
                  getElem_congr_idx (by omega) hk (by omega)
                rw [heq1] at hj_t
                have heq1' : P.verts[1]'hk = P.verts[1]'(by omega) := rfl
                rw [hj_t] at h1f; contradiction
            · rfl
          have hwj_p : inWPlus (P.verts[1 + j]'(by omega)) = true := by
            dsimp [cutInWPlus] at hcp_j; simp only [hj_t, ↓reduceIte] at hcp_j; exact hcp_j
          have hbd1 : IsBoundaryV2 G inV2 (P.verts[1]'hk) := ⟨hkt_t, u, hu, G.symm (P.adj_zero hk)⟩
          have hbd2 : IsBoundaryV2 G inV2 (P.verts[1 + j]'(by omega)) :=
            ⟨hj_t, P.verts[1 + j + 1]'hj_lt, hjp1_f, P.adj_at (1 + j) hj_lt⟩
          exact hC1 _ _ hbd1 hw1_f hbd2 hwj_p hreach
      · -- `F⁺` edge at `k -> k+1`: `Fplus_end` forces `k + 2 = len`!
        have hfe := Fplus_end P k hk hdiff hcp
        have hlen_eq : k + 2 = P.verts.length := by
          rcases hfe with h | ⟨hkt', _, _⟩
          · exact h
          · rw [hpre_f k (Nat.le_refl k)] at hkt'; contradiction
        have hlast_eq : P.verts[k + 1]'hk = v :=
          (getElem_congr_idx (by omega) (by omega) (by omega)).trans (P.get_last (by omega))
        have hv_t : inV2 v = true := hlast_eq ▸ hkt_t
        have hv_p : inWPlus v = true := by
          dsimp [cutInWPlus] at hcp
          have hkf := hpre_f k (Nat.le_refl k)
          simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hcp
          exact hlast_eq ▸ hcp
        right; left; refine ⟨by omega, hv_t, hv_p, fun i hi => hpre_f i (by omega)⟩
  -- Structural lemma 2
  have struct_from_V2 : ∀ {u v} (P : IncPath G φ u v), inV2 u = true →
      (∀ i (hi : i < P.verts.length), inV2 (P.verts[i]'hi) = true) ∨
      (∃ k, ∃ (hk : k + 1 < P.verts.length),
        (∀ i (hi : i ≤ k), inV2 (P.verts[i]'(by omega)) = true) ∧
        inWPlus (P.verts[k]'(by omega)) = true ∧ inV2 (P.verts[k + 1]'hk) = false ∧
        (k + 2 = P.verts.length ∨ ∃ (hk2 : k + 2 < P.verts.length),
          k + 3 = P.verts.length ∧ inV2 (P.verts[k + 2]'hk2) = true ∧ inWPlus (P.verts[k + 2]'hk2) = true)) ∨
      (inWPlus u = false ∧ ∃ (h1 : 1 < P.verts.length), inV2 (P.verts[1]'h1) = false ∧
        ((∀ i (hi : 1 ≤ i ∧ i < P.verts.length), inV2 (P.verts[i]'hi.2) = false) ∨
         (3 ≤ P.verts.length ∧ inV2 v = true ∧ inWPlus v = true ∧
          ∀ i (hi : 1 ≤ i ∧ i + 1 < P.verts.length), inV2 (P.verts[i]'(by omega)) = false))) ∨
      (inWPlus u = false ∧ ∃ (h2 : 2 < P.verts.length), inV2 (P.verts[1]'(by omega)) = false ∧
        inV2 (P.verts[2]'h2) = true ∧ inWPlus (P.verts[2]'h2) = false ∧
        ∀ i (hi : 2 ≤ i ∧ i < P.verts.length), inV2 (P.verts[i]'hi.2) = true) := by
    intro u v P hu
    by_cases hall : ∀ i (hi : i < P.verts.length), inV2 (P.verts[i]'hi) = true
    · exact Or.inl hall
    · obtain ⟨k, hk, hpre, hkf⟩ := exists_first_false_from P inV2 hu hall
      have hkt : inV2 (P.verts[k]'(by omega)) = true := hpre k (Nat.le_refl k)
      have hdiff : inV2 (P.verts[k]'(by omega)) ≠ inV2 (P.verts[k + 1]'hk) := by
        rw [hkt, hkf]; decide
      cases hcp : cutInWPlus inV2 inWPlus (P.verts[k]'(by omega)) (P.verts[k + 1]'hk)
      · -- `F⁻` edge at `k -> k+1`: `Fminus_start` forces `k = 0`!
        have hk0 : k = 0 := by
          rcases Fminus_start P k hk hdiff hcp with h | ⟨h1, _, _, _, _, h1f, _, _⟩
          · exact h
          · exfalso
            have h1k : 1 ≤ k := by rw [h1]; omega
            have h1t := hpre 1 h1k
            rw [h1t] at h1f; contradiction
        subst hk0
        have hu_f : inWPlus u = false := by
          dsimp [cutInWPlus] at hcp
          have h0eq : P.verts[0]'(by omega) = u := P.get_zero (by omega)
          rw [h0eq] at hcp
          simp only [hu, ↓reduceIte] at hcp
          exact hcp
        have hv1_f : inV2 (P.verts[1]'hk) = false := hkf
        let D := P.dropSuffix 1 (by omega)
        have hD_len : D.verts.length = P.verts.length - 1 := P.dropSuffix_length 1 (by omega)
        rcases struct_from_V1 D hv1_f with hD_all | ⟨hD2, hv_t, hv_p, hD_pre⟩ | ⟨hD1, hD1_t, hD1_f, hD_tail⟩
        · -- `1..len-1` all in `V₁`
          right; right; left; refine ⟨hu_f, hk, hv1_f, Or.inl ?_⟩
          intro i ⟨hi1, hi2⟩
          have hid : i - 1 < D.verts.length := by omega
          have hsub := hD_all (i - 1) hid
          rw [P.dropSuffix_getElem 1 (by omega) (i - 1) hid,
              getElem_congr_idx (by omega) hi2 (by omega : 1 + (i - 1) = i)] at hsub
          exact hsub
        · -- `D` ends with `F⁺` at `v ∈ W⁺`
          right; right; left; refine ⟨hu_f, hk, hv1_f, Or.inr ⟨by omega, hv_t, hv_p, ?_⟩⟩
          intro i ⟨hi1, hi2⟩
          have hid : i - 1 + 1 < D.verts.length := by omega
          have hsub := hD_pre (i - 1) hid
          rw [P.dropSuffix_getElem 1 (by omega) (i - 1) (by omega : i - 1 < D.verts.length),
              getElem_congr_idx (by omega) (by omega : i < P.verts.length) (by omega : 1 + (i - 1) = i)] at hsub
          exact hsub
        · -- `D` jumps `verts[1] → verts[2] ∈ W⁻` and stays in `V₂`!
          have h2_lt : 2 < P.verts.length := by omega
          have h2_eq : D.verts[1]'hD1 = P.verts[2]'h2_lt :=
            (P.dropSuffix_getElem 1 (by omega) 1 hD1).trans (getElem_congr_idx (by omega) h2_lt (by omega))
          right; right; right
          refine ⟨hu_f, h2_lt, hv1_f, h2_eq ▸ hD1_t, h2_eq ▸ hD1_f, ?_⟩
          intro i ⟨hi2, hi_lt⟩
          have hid : 1 ≤ i - 1 ∧ i - 1 < D.verts.length := ⟨by omega, by omega⟩
          have hsub := hD_tail (i - 1) hid
          rw [P.dropSuffix_getElem 1 (by omega) (i - 1) hid.2,
              getElem_congr_idx (by omega) hi_lt (by omega : 1 + (i - 1) = i)] at hsub
          exact hsub
      · -- `F⁺` edge at `k -> k+1`
        have hwk_p : inWPlus (P.verts[k]'(by omega)) = true := by
          dsimp [cutInWPlus] at hcp; simp only [hkt, ↓reduceIte] at hcp; exact hcp
        have hfe := Fplus_end P k hk hdiff hcp
        rcases hfe with h2 | ⟨_, _, hk2, h3, hk2t, hk2p⟩
        · right; left; exact ⟨k, hk, hpre, hwk_p, hkf, Or.inl h2⟩
        · right; left; exact ⟨k, hk, hpre, hwk_p, hkf, Or.inr ⟨hk2, h3, hk2t, hk2p⟩⟩
  -- Main uniqueness proof for `lemma3B_edge_split`
  intro u v P₁ P₂
  apply IncPath.ext
  have hp1_pos := P₁.length_pos
  have hp2_pos := P₂.length_pos
  cases hu : inV2 u <;> cases hv : inV2 v
  · -- Case `u ∈ V₁`, `v ∈ V₁`: both must be (1A), unique by `hgood₁`
    have h1 : ∀ i (hi : i < P₁.verts.length), inV2 (P₁.verts[i]'hi) = false := by
      rcases struct_from_V1 P₁ hu with h | ⟨_, hv_t, _⟩ | ⟨h1, _, _, hall2⟩
      · exact h
      · rw [hv] at hv_t; contradiction
      · have := hall2 (P₁.verts.length - 1) ⟨by omega, by omega⟩
        rw [P₁.get_last (by omega), hv] at this; contradiction
    have h2 : ∀ i (hi : i < P₂.verts.length), inV2 (P₂.verts[i]'hi) = false := by
      rcases struct_from_V1 P₂ hu with h | ⟨_, hv_t, _⟩ | ⟨h1, _, _, hall2⟩
      · exact h
      · rw [hv] at hv_t; contradiction
      · have := hall2 (P₂.verts.length - 1) ⟨by omega, by omega⟩
        rw [P₂.get_last (by omega), hv] at this; contradiction
    let Q₁ := IncPath.toInducedShift (fun x => inV2 x = false) φ₁ (boundAbs φ₁ + 1)
      (fun hx hy hadj => hV1_val _ _ hx hy hadj) P₁ h1
    let Q₂ := IncPath.toInducedShift (fun x => inV2 x = false) φ₁ (boundAbs φ₁ + 1)
      (fun hx hy hadj => hV1_val _ _ hx hy hadj) P₂ h2
    have hv_eq : Q₁.verts = Q₂.verts := congrArg IncPath.verts (hgood₁ u v Q₁ Q₂)
    exact hv_eq
  · -- Case `u ∈ V₁`, `v ∈ V₂`: each is either (1B) or (1C), never mixed by `(C1)`!
    rcases struct_from_V1 P₁ hu with hall1 | ⟨hlen1, _, hvp1, hpre1⟩ | ⟨h1_1, hw1_t1, hw1_f1, hall2_1⟩ <;>
      rcases struct_from_V1 P₂ hu with hall2 | ⟨hlen2, _, hvp2, hpre2⟩ | ⟨h1_2, hw1_t2, hw1_f2, hall2_2⟩
    · have := hall1 (P₁.verts.length - 1) (by omega); rw [P₁.get_last (by omega), hv] at this; contradiction
    · have := hall1 (P₁.verts.length - 1) (by omega); rw [P₁.get_last (by omega), hv] at this; contradiction
    · have := hall1 (P₁.verts.length - 1) (by omega); rw [P₁.get_last (by omega), hv] at this; contradiction
    · have := hall2 (P₂.verts.length - 1) (by omega); rw [P₂.get_last (by omega), hv] at this; contradiction
    · -- Both (1B): `E₁`-path to `a = N_G(v) ∩ V₁` + `[v]`
      have hw1_f : inV2 (P₁.verts[P₁.verts.length - 2]'(by omega)) = false := hpre1 _ (by omega)
      have hw2_f : inV2 (P₂.verts[P₂.verts.length - 2]'(by omega)) = false := hpre2 _ (by omega)
      have hadj1 : G.adj v (P₁.verts[P₁.verts.length - 2]'(by omega)) := by
        have h := P₁.adj_at (P₁.verts.length - 2) (by omega)
        rw [getElem_congr_idx (by omega) (by omega) (by omega : P₁.verts.length - 2 + 1 = P₁.verts.length - 1),
            P₁.get_last (by omega)] at h
        exact G.symm h
      have hadj2 : G.adj v (P₂.verts[P₂.verts.length - 2]'(by omega)) := by
        have h := P₂.adj_at (P₂.verts.length - 2) (by omega)
        rw [getElem_congr_idx (by omega) (by omega) (by omega : P₂.verts.length - 2 + 1 = P₂.verts.length - 1),
            P₂.get_last (by omega)] at h
        exact G.symm h
      have ha_eq := h_one v hv _ _ hw1_f hw2_f hadj1 hadj2
      let Q₁ := P₁.sliceInducedShift (fun x => inV2 x = false) φ₁ (boundAbs φ₁ + 1)
        (fun hx hy hadj => hV1_val _ _ hx hy hadj) 0 (P₁.verts.length - 2) (by omega) (by omega)
        (fun i ⟨_, hi⟩ => hpre1 i (by omega))
      let Q₂ := P₂.sliceInducedShift (fun x => inV2 x = false) φ₁ (boundAbs φ₁ + 1)
        (fun hx hy hadj => hV1_val _ _ hx hy hadj) 0 (P₂.verts.length - 2) (by omega) (by omega)
        (fun i ⟨_, hi⟩ => hpre2 i (by omega))
      let Q₁' := Q₁.castEnds (P₁.get_zero (by omega)) rfl
      let Q₂' := Q₂.castEnds (P₂.get_zero (by omega)) ha_eq.symm
      have hq : Q₁'.verts = Q₂'.verts := congrArg IncPath.verts (hgood₁ u _ Q₁' Q₂')
      dsimp only [Q₁', Q₂', Q₁, Q₂, IncPath.castEnds, IncPath.sliceInducedShift_verts] at hq
      have h1 : P₁.verts.length - 2 + 1 = P₁.verts.length - 1 := by omega
      have h2 : P₂.verts.length - 2 + 1 = P₂.verts.length - 1 := by omega
      rw [Nat.sub_zero, Nat.sub_zero, List.drop_zero, List.drop_zero, h1, h2] at hq
      exact eq_of_take_eq_last_eq P₁.last_eq P₂.last_eq hq
    · -- (1B) vs (1C): `P₂` gives `w⁻ -> v` in `G₂`, `v ∈ W⁺`, contradicting `(C1)`!
      exfalso
      let Q₂ := P₂.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 1 (P₂.verts.length - 1) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hall2_2 i ⟨hi1, by omega⟩)
      have hreach : Reachable G₂ φ₂ (P₂.verts[1]'h1_2) v :=
        ⟨Q₂.castEnds rfl (P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length))⟩
      have hbd1 : IsBoundaryV2 G inV2 (P₂.verts[1]'h1_2) := ⟨hw1_t2, u, hu, G.symm (P₂.adj_zero h1_2)⟩
      have hadj_vp : G.adj (P₁.verts[P₁.verts.length - 2]'(by omega)) v := by
        have h := P₁.adj_at (P₁.verts.length - 2) (by omega)
        rw [getElem_congr_idx (by omega) (by omega) (by omega : P₁.verts.length - 2 + 1 = P₁.verts.length - 1),
            P₁.get_last (by omega)] at h
        exact h
      have hbd2 : IsBoundaryV2 G inV2 v := ⟨hv, P₁.verts[P₁.verts.length - 2]'(by omega), hpre1 _ (by omega), G.symm hadj_vp⟩
      exact hC1 _ _ hbd1 hw1_f2 hbd2 hvp1 hreach
    · have := hall2 (P₂.verts.length - 1) (by omega); rw [P₂.get_last (by omega), hv] at this; contradiction
    · -- Symmetric (1C) vs (1B)
      exfalso
      let Q₁ := P₁.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 1 (P₁.verts.length - 1) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hall2_1 i ⟨hi1, by omega⟩)
      have hreach : Reachable G₂ φ₂ (P₁.verts[1]'h1_1) v :=
        ⟨Q₁.castEnds rfl (P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length))⟩
      have hbd1 : IsBoundaryV2 G inV2 (P₁.verts[1]'h1_1) := ⟨hw1_t1, u, hu, G.symm (P₁.adj_zero h1_1)⟩
      have hadj_vp : G.adj (P₂.verts[P₂.verts.length - 2]'(by omega)) v := by
        have h := P₂.adj_at (P₂.verts.length - 2) (by omega)
        rw [getElem_congr_idx (by omega) (by omega) (by omega : P₂.verts.length - 2 + 1 = P₂.verts.length - 1),
            P₂.get_last (by omega)] at h
        exact h
      have hbd2 : IsBoundaryV2 G inV2 v := ⟨hv, P₂.verts[P₂.verts.length - 2]'(by omega), hpre2 _ (by omega), G.symm hadj_vp⟩
      exact hC1 _ _ hbd1 hw1_f1 hbd2 hvp2 hreach
    · -- Both (1C): `[u] ++ (G₂-path w⁻ -> v)`. Equal `w⁻` by `(C2')`!
      let Q₁ := P₁.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 1 (P₁.verts.length - 1) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hall2_1 i ⟨hi1, by omega⟩)
      let Q₂ := P₂.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 1 (P₂.verts.length - 1) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hall2_2 i ⟨hi1, by omega⟩)
      have hr1 : Reachable G₂ φ₂ (P₁.verts[1]'h1_1) v :=
        ⟨Q₁.castEnds rfl (P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length))⟩
      have hr2 : Reachable G₂ φ₂ (P₂.verts[1]'h1_2) v :=
        ⟨Q₂.castEnds rfl (P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length))⟩
      have hw_eq := hC2 u hu v (P₁.verts[1]'h1_1) (P₂.verts[1]'h1_2)
        hv hw1_t1 hw1_t2 hw1_f1 hw1_f2 (P₁.adj_zero h1_1) (P₂.adj_zero h1_2) hr1 hr2
      let Q₁' := Q₁.castEnds rfl (P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length))
      let Q₂' := Q₂.castEnds hw_eq.symm (P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length))
      have hq : Q₁'.verts = Q₂'.verts := congrArg IncPath.verts (hgood₂ _ v Q₁' Q₂')
      dsimp only [Q₁', Q₂', Q₁, Q₂, IncPath.castEnds, IncPath.sliceInducedShift_verts] at hq
      have htake1 : (P₁.verts.drop 1).take (P₁.verts.length - 1 - 1 + 1) = P₁.verts.drop 1 := by
        rw [List.take_of_length_le (by rw [List.length_drop]; omega)]
      have htake2 : (P₂.verts.drop 1).take (P₂.verts.length - 1 - 1 + 1) = P₂.verts.drop 1 := by
        rw [List.take_of_length_le (by rw [List.length_drop]; omega)]
      rw [htake1, htake2] at hq
      have ht1 : P₁.verts.take 1 = [u] := list_take_one_eq hp1_pos (P₁.get_zero hp1_pos)
      have ht2 : P₂.verts.take 1 = [u] := list_take_one_eq hp2_pos (P₂.get_zero hp2_pos)
      exact incPath_verts_of_drop_eq P₁.verts P₂.verts 1 (ht1.trans ht2.symm) hq
  · -- Case `u ∈ V₂`, `v ∈ V₁`: each is either (2B) or (2C), never mixed by `(C1)`!
    rcases struct_from_V2 P₁ hu with hall1 | ⟨k₁, hk₁, hpre1, hwp1, hk1f, htail1⟩ | ⟨hu_f1, h1_1, hv1f_1, hst1⟩ | ⟨_, h2_1, _, hv2t_1, _, hall2_1⟩ <;>
      rcases struct_from_V2 P₂ hu with hall2 | ⟨k₂, hk₂, hpre2, hwp2, hk2f, htail2⟩ | ⟨hu_f2, h1_2, hv1f_2, hst2⟩ | ⟨_, h2_2, _, hv2t_2, _, hall2_2⟩
    all_goals try (exfalso; have := hall1 (P₁.verts.length - 1) (by omega); rw [P₁.get_last (by omega), hv] at this; contradiction)
    all_goals try (exfalso; have := hall2 (P₂.verts.length - 1) (by omega); rw [P₂.get_last (by omega), hv] at this; contradiction)
    all_goals try (exfalso; have := hall2_1 (P₁.verts.length - 1) ⟨by omega, by omega⟩; rw [P₁.get_last (by omega), hv] at this; contradiction)
    all_goals try (exfalso; have := hall2_2 (P₂.verts.length - 1) ⟨by omega, by omega⟩; rw [P₂.get_last (by omega), hv] at this; contradiction)
    · -- Both (2B): `k₁ + 2 = len1` and `k₂ + 2 = len2`
      have hlen1 : k₁ + 2 = P₁.verts.length := by
        rcases htail1 with h | ⟨hk2', h3, hk2t, _⟩
        · exact h
        · exfalso
          have hlast := (getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 2 = P₁.verts.length - 1)).trans (P₁.get_last (by omega))
          rw [hlast, hv] at hk2t; contradiction
      have hlen2 : k₂ + 2 = P₂.verts.length := by
        rcases htail2 with h | ⟨hk2', h3, hk2t, _⟩
        · exact h
        · exfalso
          have hlast := (getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 2 = P₂.verts.length - 1)).trans (P₂.get_last (by omega))
          rw [hlast, hv] at hk2t; contradiction
      let Q₁ := P₁.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 0 k₁ (by omega) (by omega) (fun i ⟨_, hi⟩ => hpre1 i hi)
      let Q₂ := P₂.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 0 k₂ (by omega) (by omega) (fun i ⟨_, hi⟩ => hpre2 i hi)
      have hr1 : Reachable G₂ φ₂ u (P₁.verts[k₁]'(by omega)) := ⟨Q₁.castEnds (P₁.get_zero (by omega)) rfl⟩
      have hr2 : Reachable G₂ φ₂ u (P₂.verts[k₂]'(by omega)) := ⟨Q₂.castEnds (P₂.get_zero (by omega)) rfl⟩
      have hadj1 : G.adj v (P₁.verts[k₁]'(by omega)) := by
        have h := P₁.adj_at k₁ hk₁
        rw [getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 1 = P₁.verts.length - 1), P₁.get_last (by omega)] at h
        exact G.symm h
      have hadj2 : G.adj v (P₂.verts[k₂]'(by omega)) := by
        have h := P₂.adj_at k₂ hk₂
        rw [getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 1 = P₂.verts.length - 1), P₂.get_last (by omega)] at h
        exact G.symm h
      have hw_eq := hC3 v hv u (P₁.verts[k₁]'(by omega)) (P₂.verts[k₂]'(by omega))
        hu (hpre1 k₁ (Nat.le_refl k₁)) (hpre2 k₂ (Nat.le_refl k₂)) hwp1 hwp2 hadj1 hadj2 hr1 hr2
      let Q₁' := Q₁.castEnds (P₁.get_zero (by omega)) rfl
      let Q₂' := Q₂.castEnds (P₂.get_zero (by omega)) hw_eq.symm
      have hq : Q₁'.verts = Q₂'.verts := congrArg IncPath.verts (hgood₂ u _ Q₁' Q₂')
      dsimp only [Q₁', Q₂', Q₁, Q₂, IncPath.castEnds, IncPath.sliceInducedShift_verts] at hq
      have h1 : k₁ + 1 = P₁.verts.length - 1 := by omega
      have h2 : k₂ + 1 = P₂.verts.length - 1 := by omega
      rw [Nat.sub_zero, Nat.sub_zero, List.drop_zero, List.drop_zero, h1, h2] at hq
      exact eq_of_take_eq_last_eq P₁.last_eq P₂.last_eq hq
    · -- (2B) vs (2C): `P₁` reaches `verts[k₁] ∈ W⁺` from `u ∈ W⁻`, contradicting `(C1)`!
      exfalso
      let Q₁ := P₁.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 0 k₁ (by omega) (by omega) (fun i ⟨_, hi⟩ => hpre1 i hi)
      have hreach : Reachable G₂ φ₂ u (P₁.verts[k₁]'(by omega)) := ⟨Q₁.castEnds (P₁.get_zero (by omega)) rfl⟩
      have hbd1 : IsBoundaryV2 G inV2 u := ⟨hu, P₂.verts[1]'h1_2, hv1f_2, P₂.adj_zero h1_2⟩
      have hbd2 : IsBoundaryV2 G inV2 (P₁.verts[k₁]'(by omega)) :=
        ⟨hpre1 k₁ (Nat.le_refl k₁), P₁.verts[k₁ + 1]'hk₁, hk1f, P₁.adj_at k₁ hk₁⟩
      exact hC1 _ _ hbd1 hu_f2 hbd2 hwp1 hreach
    · -- Symmetric (2C) vs (2B)
      exfalso
      let Q₂ := P₂.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 0 k₂ (by omega) (by omega) (fun i ⟨_, hi⟩ => hpre2 i hi)
      have hreach : Reachable G₂ φ₂ u (P₂.verts[k₂]'(by omega)) := ⟨Q₂.castEnds (P₂.get_zero (by omega)) rfl⟩
      have hbd1 : IsBoundaryV2 G inV2 u := ⟨hu, P₁.verts[1]'h1_1, hv1f_1, P₁.adj_zero h1_1⟩
      have hbd2 : IsBoundaryV2 G inV2 (P₂.verts[k₂]'(by omega)) :=
        ⟨hpre2 k₂ (Nat.le_refl k₂), P₂.verts[k₂ + 1]'hk₂, hk2f, P₂.adj_at k₂ hk₂⟩
      exact hC1 _ _ hbd1 hu_f1 hbd2 hwp2 hreach
    · -- Both (2C): `1..len-1` in `V₁`, `verts[1] = a` fixed by `IsOneIsland` on `u`!
      have hall1_f : ∀ i (hi : 1 ≤ i ∧ i < P₁.verts.length), inV2 (P₁.verts[i]'hi.2) = false := by
        rcases hst1 with h | ⟨_, hv_t, _⟩
        · exact h
        · rw [hv] at hv_t; contradiction
      have hall2_f : ∀ i (hi : 1 ≤ i ∧ i < P₂.verts.length), inV2 (P₂.verts[i]'hi.2) = false := by
        rcases hst2 with h | ⟨_, hv_t, _⟩
        · exact h
        · rw [hv] at hv_t; contradiction
      have ha_eq := h_one u hu _ _ hv1f_1 hv1f_2 (P₁.adj_zero h1_1) (P₂.adj_zero h1_2)
      let Q₁ := P₁.sliceInducedShift (fun x => inV2 x = false) φ₁ (boundAbs φ₁ + 1)
        (fun hx hy hadj => hV1_val _ _ hx hy hadj) 1 (P₁.verts.length - 1) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hall1_f i ⟨hi1, by omega⟩)
      let Q₂ := P₂.sliceInducedShift (fun x => inV2 x = false) φ₁ (boundAbs φ₁ + 1)
        (fun hx hy hadj => hV1_val _ _ hx hy hadj) 1 (P₂.verts.length - 1) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hall2_f i ⟨hi1, by omega⟩)
      let Q₁' := Q₁.castEnds rfl (P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length))
      let Q₂' := Q₂.castEnds ha_eq.symm (P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length))
      have hq : Q₁'.verts = Q₂'.verts := congrArg IncPath.verts (hgood₁ _ v Q₁' Q₂')
      dsimp only [Q₁', Q₂', Q₁, Q₂, IncPath.castEnds, IncPath.sliceInducedShift_verts] at hq
      rw [List.take_of_length_le (by rw [List.length_drop]; omega),
          List.take_of_length_le (by rw [List.length_drop]; omega)] at hq
      have ht1 : P₁.verts.take 1 = [u] := list_take_one_eq hp1_pos (P₁.get_zero hp1_pos)
      have ht2 : P₂.verts.take 1 = [u] := list_take_one_eq hp2_pos (P₂.get_zero hp2_pos)
      exact incPath_verts_of_drop_eq P₁.verts P₂.verts 1 (ht1.trans ht2.symm) hq
  · -- Case `u ∈ V₂`, `v ∈ V₂`: 4x4 combinations of (2A, 2B, 2C, 2D)
    rcases struct_from_V2 P₁ hu with hall1 | ⟨k₁, hk₁, hpre1, hwp1, hk1f, htail1⟩ | ⟨hu_f1, h1_1, hv1f_1, hst1⟩ | ⟨hu_f1, h2_1, hv1f_1, hv2t_1, hw2f_1, hall2_1⟩ <;>
      rcases struct_from_V2 P₂ hu with hall2 | ⟨k₂, hk₂, hpre2, hwp2, hk2f, htail2⟩ | ⟨hu_f2, h1_2, hv1f_2, hst2⟩ | ⟨hu_f2, h2_2, hv1f_2, hv2t_2, hw2f_2, hall2_2⟩
    · -- (2A) vs (2A)
      let Q₁ := IncPath.toInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) P₁ hall1
      let Q₂ := IncPath.toInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) P₂ hall2
      have hv_eq : Q₁.verts = Q₂.verts := congrArg IncPath.verts (hgood₂ u v Q₁ Q₂)
      exact hv_eq
    · -- (2A) vs (2B): `P₁` reaches `v`, `P₂` reaches `verts[k₂] ∈ W⁺`, both adjacent to `a ∈ V₁`, `(C3')` gives `verts[k₂] = v` contradicting `Nodup`!
      exfalso
      rcases htail2 with h2 | ⟨hk2', h3, hk2t, hwk2p⟩
      · have hlast := (getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 1 = P₂.verts.length - 1)).trans (P₂.get_last (by omega))
        rw [hlast, hv] at hk2f; contradiction
      · let Q₁ := IncPath.toInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
          (fun hx hy hadj => hV2_val _ _ hx hy hadj) P₁ hall1
        let Q₂ := P₂.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
          (fun hx hy hadj => hV2_val _ _ hx hy hadj) 0 k₂ (by omega) (by omega) (fun i ⟨_, hi⟩ => hpre2 i hi)
        have hr1 : Reachable G₂ φ₂ u v := ⟨Q₁⟩
        have hr2 : Reachable G₂ φ₂ u (P₂.verts[k₂]'(by omega)) := ⟨Q₂.castEnds (P₂.get_zero (by omega)) rfl⟩
        have hadj_a_w : G.adj (P₂.verts[k₂ + 1]'hk₂) (P₂.verts[k₂]'(by omega)) := G.symm (P₂.adj_at k₂ hk₂)
        have hadj_a_v : G.adj (P₂.verts[k₂ + 1]'hk₂) v := by
          have h := P₂.adj_at (k₂ + 1) hk2'
          rw [getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 1 + 1 = P₂.verts.length - 1), P₂.get_last (by omega)] at h
          exact h
        have hvp : inWPlus v = true := by
          have hlast := (getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 2 = P₂.verts.length - 1)).trans (P₂.get_last (by omega))
          exact hlast ▸ hwk2p
        have hwv := hC3 (P₂.verts[k₂ + 1]'hk₂) hk2f u (P₂.verts[k₂]'(by omega)) v
          hu (hpre2 k₂ (Nat.le_refl k₂)) hv hwp2 hvp hadj_a_w hadj_a_v hr2 hr1
        have hlast := (getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 2 = P₂.verts.length - 1)).trans (P₂.get_last (by omega))
        exact absurd (nodup_getElem_inj P₂.nodup (by omega) hk2' (hwv.trans hlast.symm)) (by omega)
    · -- (2A) vs (2C): `P₂` ends in `W⁺` and starts in `W⁻`, `P₁` gives `u -> v` in `G₂`, contradicting `(C1)`!
      exfalso
      rcases hst2 with hall2_f | ⟨hlen2, _, hvp2, hpre2⟩
      · have := hall2_f (P₂.verts.length - 1) ⟨by omega, by omega⟩
        rw [P₂.get_last (by omega), hv] at this; contradiction
      · let Q₁ := IncPath.toInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
          (fun hx hy hadj => hV2_val _ _ hx hy hadj) P₁ hall1
        have hbd1 : IsBoundaryV2 G inV2 u := ⟨hu, P₂.verts[1]'h1_2, hv1f_2, P₂.adj_zero h1_2⟩
        have hbd2 : IsBoundaryV2 G inV2 v := by
          refine ⟨hv, P₂.verts[P₂.verts.length - 2]'(by omega), hpre2 _ ⟨by omega, by omega⟩, ?_⟩
          have h := P₂.adj_at (P₂.verts.length - 2) (by omega)
          rw [getElem_congr_idx (by omega) (by omega) (by omega : P₂.verts.length - 2 + 1 = P₂.verts.length - 1),
              P₂.get_last (by omega)] at h
          exact G.symm h
        exact hC1 _ _ hbd1 hu_f2 hbd2 hvp2 ⟨Q₁⟩
    · -- (2A) vs (2D): `P₁` gives `u -> v`, `P₂` gives `verts[2] -> v` (`u, verts[2] ∈ N(a) ∩ W⁻`), `(C2')` gives `u = verts[2]`, contradicting `Nodup`!
      exfalso
      let Q₁ := IncPath.toInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) P₁ hall1
      let Q₂ := P₂.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 2 (P₂.verts.length - 1) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hall2_2 i ⟨hi1, by omega⟩)
      have hr1 : Reachable G₂ φ₂ u v := ⟨Q₁⟩
      have hr2 : Reachable G₂ φ₂ (P₂.verts[2]'h2_2) v :=
        ⟨Q₂.castEnds rfl (P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length))⟩
      have hadj_a_u : G.adj (P₂.verts[1]'(by omega)) u := G.symm (P₂.adj_zero (by omega))
      have hadj_a_w : G.adj (P₂.verts[1]'(by omega)) (P₂.verts[2]'h2_2) := by
        have h := P₂.adj_at 1 h2_2
        exact (getElem_congr_idx (by omega) h2_2 (rfl : 1 + 1 = 2)) ▸ h
      have huw := hC2 (P₂.verts[1]'(by omega)) hv1f_2 v u (P₂.verts[2]'h2_2)
        hv hu hv2t_2 hu_f2 hw2f_2 hadj_a_u hadj_a_w hr1 hr2
      have h0eq : P₂.verts[0]'(by omega) = P₂.verts[2]'h2_2 := (P₂.get_zero (by omega)).trans huw
      exact absurd (nodup_getElem_inj P₂.nodup (by omega) h2_2 h0eq) (by omega)
    · -- (2B) vs (2A)
      exfalso
      rcases htail1 with h1 | ⟨hk1', h3, hk1t, hwk1p⟩
      · have hlast := (getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 1 = P₁.verts.length - 1)).trans (P₁.get_last (by omega))
        rw [hlast, hv] at hk1f; contradiction
      · let Q₂ := IncPath.toInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
          (fun hx hy hadj => hV2_val _ _ hx hy hadj) P₂ hall2
        let Q₁ := P₁.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
          (fun hx hy hadj => hV2_val _ _ hx hy hadj) 0 k₁ (by omega) (by omega) (fun i ⟨_, hi⟩ => hpre1 i hi)
        have hr2 : Reachable G₂ φ₂ u v := ⟨Q₂⟩
        have hr1 : Reachable G₂ φ₂ u (P₁.verts[k₁]'(by omega)) := ⟨Q₁.castEnds (P₁.get_zero (by omega)) rfl⟩
        have hadj_a_w : G.adj (P₁.verts[k₁ + 1]'hk₁) (P₁.verts[k₁]'(by omega)) := G.symm (P₁.adj_at k₁ hk₁)
        have hadj_a_v : G.adj (P₁.verts[k₁ + 1]'hk₁) v := by
          have h := P₁.adj_at (k₁ + 1) hk1'
          rw [getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 1 + 1 = P₁.verts.length - 1), P₁.get_last (by omega)] at h
          exact h
        have hvp : inWPlus v = true := by
          have hlast := (getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 2 = P₁.verts.length - 1)).trans (P₁.get_last (by omega))
          exact hlast ▸ hwk1p
        have hwv := hC3 (P₁.verts[k₁ + 1]'hk₁) hk1f u (P₁.verts[k₁]'(by omega)) v
          hu (hpre1 k₁ (Nat.le_refl k₁)) hv hwp1 hvp hadj_a_w hadj_a_v hr1 hr2
        have hlast := (getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 2 = P₁.verts.length - 1)).trans (P₁.get_last (by omega))
        exact absurd (nodup_getElem_inj P₁.nodup (by omega) hk1' (hwv.trans hlast.symm)) (by omega)
    · -- (2B) vs (2B)
      obtain ⟨hk1', h3_1, hk1t, _⟩ := htail1.resolve_left (fun h1 => by
        have hlast := (getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 1 = P₁.verts.length - 1)).trans (P₁.get_last (by omega))
        rw [hlast, hv] at hk1f; contradiction)
      obtain ⟨hk2', h3_2, hk2t, _⟩ := htail2.resolve_left (fun h2 => by
        have hlast := (getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 1 = P₂.verts.length - 1)).trans (P₂.get_last (by omega))
        rw [hlast, hv] at hk2f; contradiction)
      have hadj_v_a1 : G.adj v (P₁.verts[k₁ + 1]'hk₁) := by
        have h := P₁.adj_at (k₁ + 1) hk1'
        rw [getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 1 + 1 = P₁.verts.length - 1), P₁.get_last (by omega)] at h
        exact G.symm h
      have hadj_v_a2 : G.adj v (P₂.verts[k₂ + 1]'hk₂) := by
        have h := P₂.adj_at (k₂ + 1) hk2'
        rw [getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 1 + 1 = P₂.verts.length - 1), P₂.get_last (by omega)] at h
        exact G.symm h
      have ha_eq := h_one v hv _ _ hk1f hk2f hadj_v_a1 hadj_v_a2
      let Q₁ := P₁.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 0 k₁ (by omega) (by omega) (fun i ⟨_, hi⟩ => hpre1 i hi)
      let Q₂ := P₂.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 0 k₂ (by omega) (by omega) (fun i ⟨_, hi⟩ => hpre2 i hi)
      have hr1 : Reachable G₂ φ₂ u (P₁.verts[k₁]'(by omega)) := ⟨Q₁.castEnds (P₁.get_zero (by omega)) rfl⟩
      have hr2 : Reachable G₂ φ₂ u (P₂.verts[k₂]'(by omega)) := ⟨Q₂.castEnds (P₂.get_zero (by omega)) rfl⟩
      have hadj_a1_w1 := G.symm (P₁.adj_at k₁ hk₁)
      have hadj_a1_w2 : G.adj (P₁.verts[k₁ + 1]'hk₁) (P₂.verts[k₂]'(by omega)) := by
        rw [ha_eq]; exact G.symm (P₂.adj_at k₂ hk₂)
      have hw_eq := hC3 (P₁.verts[k₁ + 1]'hk₁) hk1f u (P₁.verts[k₁]'(by omega)) (P₂.verts[k₂]'(by omega))
        hu (hpre1 k₁ (Nat.le_refl k₁)) (hpre2 k₂ (Nat.le_refl k₂)) hwp1 hwp2 hadj_a1_w1 hadj_a1_w2 hr1 hr2
      let Q₁' := Q₁.castEnds (P₁.get_zero (by omega)) rfl
      let Q₂' := Q₂.castEnds (P₂.get_zero (by omega)) hw_eq.symm
      have hpref : P₁.verts.take (k₁ + 1) = P₂.verts.take (k₂ + 1) := by
        have hq : Q₁'.verts = Q₂'.verts := congrArg IncPath.verts (hgood₂ u _ Q₁' Q₂')
        dsimp only [Q₁', Q₂', Q₁, Q₂, IncPath.castEnds, IncPath.sliceInducedShift_verts] at hq
        rw [Nat.sub_zero, Nat.sub_zero, List.drop_zero, List.drop_zero] at hq
        exact hq
      have hsuf1 : P₁.verts.drop (k₁ + 1) = [P₁.verts[k₁ + 1]'hk₁, v] :=
        list_drop_len2_eq h3_1 rfl ((getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 1 + 1 = P₁.verts.length - 1)).trans (P₁.get_last (by omega)))
      have hsuf2 : P₂.verts.drop (k₂ + 1) = [P₁.verts[k₁ + 1]'hk₁, v] :=
        list_drop_len2_eq h3_2 ha_eq.symm ((getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 1 + 1 = P₂.verts.length - 1)).trans (P₂.get_last (by omega)))
      rw [← List.take_append_drop (k₁ + 1) P₁.verts, ← List.take_append_drop (k₂ + 1) P₂.verts,
          hpref, hsuf1, hsuf2]
    · -- (2B) vs (2C): `P₁` gives `u -> verts[k₁] ∈ W⁺`, `P₂` has `u ∈ W⁻`, contradicting `(C1)`!
      exfalso
      let Q₁ := P₁.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 0 k₁ (by omega) (by omega) (fun i ⟨_, hi⟩ => hpre1 i hi)
      have hr : Reachable G₂ φ₂ u (P₁.verts[k₁]'(by omega)) := ⟨Q₁.castEnds (P₁.get_zero (by omega)) rfl⟩
      have hbd1 : IsBoundaryV2 G inV2 u := ⟨hu, P₂.verts[1]'h1_2, hv1f_2, P₂.adj_zero h1_2⟩
      have hbd2 : IsBoundaryV2 G inV2 (P₁.verts[k₁]'(by omega)) :=
        ⟨hpre1 k₁ (Nat.le_refl k₁), P₁.verts[k₁ + 1]'hk₁, hk1f, P₁.adj_at k₁ hk₁⟩
      exact hC1 _ _ hbd1 hu_f2 hbd2 hwp1 hr
    · -- (2B) vs (2D): `P₂` gives `verts[2] ∈ W⁻ -> v`, `P₁` gives `v ∈ W⁺`, contradicting `(C1)`!
      exfalso
      obtain ⟨hk1', h3_1, _, hwk1p⟩ := htail1.resolve_left (fun h1 => by
        have hlast := (getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 1 = P₁.verts.length - 1)).trans (P₁.get_last (by omega))
        rw [hlast, hv] at hk1f; contradiction)
      let Q₂ := P₂.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 2 (P₂.verts.length - 1) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hall2_2 i ⟨hi1, by omega⟩)
      have hr : Reachable G₂ φ₂ (P₂.verts[2]'h2_2) v :=
        ⟨Q₂.castEnds rfl (P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length))⟩
      have hbd1 : IsBoundaryV2 G inV2 (P₂.verts[2]'h2_2) := by
        refine ⟨hv2t_2, P₂.verts[1]'(by omega), hv1f_2, ?_⟩
        have h := P₂.adj_at 1 h2_2
        exact G.symm ((getElem_congr_idx (by omega) h2_2 (rfl : 1 + 1 = 2)) ▸ h)
      have hbd2 : IsBoundaryV2 G inV2 v := by
        refine ⟨hv, P₁.verts[k₁ + 1]'hk₁, hk1f, ?_⟩
        have h := P₁.adj_at (k₁ + 1) hk1'
        rw [getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 1 + 1 = P₁.verts.length - 1), P₁.get_last (by omega)] at h
        exact G.symm h
      have hvp : inWPlus v = true := by
        have hlast := (getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 2 = P₁.verts.length - 1)).trans (P₁.get_last (by omega))
        exact hlast ▸ hwk1p
      exact hC1 _ _ hbd1 hw2f_2 hbd2 hvp hr
    · -- (2C) vs (2A)
      exfalso
      rcases hst1 with hall1_f | ⟨hlen1, _, hvp1, hpre1⟩
      · have := hall1_f (P₁.verts.length - 1) ⟨by omega, by omega⟩
        rw [P₁.get_last (by omega), hv] at this; contradiction
      · let Q₂ := IncPath.toInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
          (fun hx hy hadj => hV2_val _ _ hx hy hadj) P₂ hall2
        have hbd1 : IsBoundaryV2 G inV2 u := ⟨hu, P₁.verts[1]'h1_1, hv1f_1, P₁.adj_zero h1_1⟩
        have hbd2 : IsBoundaryV2 G inV2 v := by
          refine ⟨hv, P₁.verts[P₁.verts.length - 2]'(by omega), hpre1 _ ⟨by omega, by omega⟩, ?_⟩
          have h := P₁.adj_at (P₁.verts.length - 2) (by omega)
          rw [getElem_congr_idx (by omega) (by omega) (by omega : P₁.verts.length - 2 + 1 = P₁.verts.length - 1),
              P₁.get_last (by omega)] at h
          exact G.symm h
        exact hC1 _ _ hbd1 hu_f1 hbd2 hvp1 ⟨Q₂⟩
    · -- (2C) vs (2B)
      exfalso
      let Q₂ := P₂.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 0 k₂ (by omega) (by omega) (fun i ⟨_, hi⟩ => hpre2 i hi)
      have hr : Reachable G₂ φ₂ u (P₂.verts[k₂]'(by omega)) := ⟨Q₂.castEnds (P₂.get_zero (by omega)) rfl⟩
      have hbd1 : IsBoundaryV2 G inV2 u := ⟨hu, P₁.verts[1]'h1_1, hv1f_1, P₁.adj_zero h1_1⟩
      have hbd2 : IsBoundaryV2 G inV2 (P₂.verts[k₂]'(by omega)) :=
        ⟨hpre2 k₂ (Nat.le_refl k₂), P₂.verts[k₂ + 1]'hk₂, hk2f, P₂.adj_at k₂ hk₂⟩
      exact hC1 _ _ hbd1 hu_f1 hbd2 hwp2 hr
    · -- (2C) vs (2C): `[u] ++ (E₁-path a -> a') ++ [v]`
      obtain ⟨hlen1, _, _, hpre1⟩ := hst1.resolve_left (fun h => by
        have := h (P₁.verts.length - 1) ⟨by omega, by omega⟩
        rw [P₁.get_last (by omega), hv] at this; contradiction)
      obtain ⟨hlen2, _, _, hpre2⟩ := hst2.resolve_left (fun h => by
        have := h (P₂.verts.length - 1) ⟨by omega, by omega⟩
        rw [P₂.get_last (by omega), hv] at this; contradiction)
      have ha_eq := h_one u hu _ _ hv1f_1 hv1f_2 (P₁.adj_zero h1_1) (P₂.adj_zero h1_2)
      have ha1'_f : inV2 (P₁.verts[P₁.verts.length - 2]'(by omega)) = false := hpre1 _ ⟨by omega, by omega⟩
      have ha2'_f : inV2 (P₂.verts[P₂.verts.length - 2]'(by omega)) = false := hpre2 _ ⟨by omega, by omega⟩
      have hadj_v_a1' : G.adj v (P₁.verts[P₁.verts.length - 2]'(by omega)) := by
        have h := P₁.adj_at (P₁.verts.length - 2) (by omega)
        rw [getElem_congr_idx (by omega) (by omega) (by omega : P₁.verts.length - 2 + 1 = P₁.verts.length - 1),
            P₁.get_last (by omega)] at h
        exact G.symm h
      have hadj_v_a2' : G.adj v (P₂.verts[P₂.verts.length - 2]'(by omega)) := by
        have h := P₂.adj_at (P₂.verts.length - 2) (by omega)
        rw [getElem_congr_idx (by omega) (by omega) (by omega : P₂.verts.length - 2 + 1 = P₂.verts.length - 1),
            P₂.get_last (by omega)] at h
        exact G.symm h
      have ha'_eq := h_one v hv _ _ ha1'_f ha2'_f hadj_v_a1' hadj_v_a2'
      let Q₁ := P₁.sliceInducedShift (fun x => inV2 x = false) φ₁ (boundAbs φ₁ + 1)
        (fun hx hy hadj => hV1_val _ _ hx hy hadj) 1 (P₁.verts.length - 2) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hpre1 i ⟨hi1, by omega⟩)
      let Q₂ := P₂.sliceInducedShift (fun x => inV2 x = false) φ₁ (boundAbs φ₁ + 1)
        (fun hx hy hadj => hV1_val _ _ hx hy hadj) 1 (P₂.verts.length - 2) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hpre2 i ⟨hi1, by omega⟩)
      let Q₁' := Q₁.castEnds rfl rfl
      let Q₂' := Q₂.castEnds ha_eq.symm ha'_eq.symm
      have hmid : (P₁.verts.drop 1).take (P₁.verts.length - 2) =
          (P₂.verts.drop 1).take (P₂.verts.length - 2) := by
        have hq : Q₁'.verts = Q₂'.verts := congrArg IncPath.verts (hgood₁ _ _ Q₁' Q₂')
        dsimp only [Q₁', Q₂', Q₁, Q₂, IncPath.castEnds, IncPath.sliceInducedShift_verts] at hq
        have h1 : P₁.verts.length - 2 - 1 + 1 = P₁.verts.length - 2 := by omega
        have h2 : P₂.verts.length - 2 - 1 + 1 = P₂.verts.length - 2 := by omega
        rw [h1, h2] at hq
        exact hq
      -- Reassemble `[u] ++ mid ++ [v]`
      have hdrop1 : P₁.verts.drop 1 = (P₁.verts.drop 1).take (P₁.verts.length - 2) ++ [v] := by
        obtain ⟨A₁, hA₁⟩ := exists_init_last P₁.last_eq
        cases hA1c : A₁ with
        | nil => rw [hA₁, hA1c] at hlen1; simp at hlen1
        | cons x xs =>
          have hlen_xs : xs.length = P₁.verts.length - 2 := by
            have : P₁.verts.length = xs.length + 2 := by rw [hA₁, hA1c]; simp
            omega
          have hdrop_eq : P₁.verts.drop 1 = xs ++ [v] := by rw [hA₁, hA1c]; simp
          rw [hdrop_eq, ← hlen_xs, List.take_left]
      have hdrop2 : P₂.verts.drop 1 = (P₂.verts.drop 1).take (P₂.verts.length - 2) ++ [v] := by
        obtain ⟨A₂, hA₂⟩ := exists_init_last P₂.last_eq
        cases hA2c : A₂ with
        | nil => rw [hA₂, hA2c] at hlen2; simp at hlen2
        | cons x xs =>
          have hlen_xs : xs.length = P₂.verts.length - 2 := by
            have : P₂.verts.length = xs.length + 2 := by rw [hA₂, hA2c]; simp
            omega
          have hdrop_eq : P₂.verts.drop 1 = xs ++ [v] := by rw [hA₂, hA2c]; simp
          rw [hdrop_eq, ← hlen_xs, List.take_left]
      have hdrop_eq : P₁.verts.drop 1 = P₂.verts.drop 1 := by rw [hdrop1, hdrop2, hmid]
      have ht1 : P₁.verts.take 1 = [u] := list_take_one_eq hp1_pos (P₁.get_zero hp1_pos)
      have ht2 : P₂.verts.take 1 = [u] := list_take_one_eq hp2_pos (P₂.get_zero hp2_pos)
      exact incPath_verts_of_drop_eq P₁.verts P₂.verts 1 (ht1.trans ht2.symm) hdrop_eq
    · -- (2C) vs (2D): `P₂` gives `verts[2] ∈ W⁻ -> v`, `P₁` gives `v ∈ W⁺`, contradicting `(C1)`!
      exfalso
      obtain ⟨hlen1, _, hvp1, hpre1⟩ := hst1.resolve_left (fun h => by
        have := h (P₁.verts.length - 1) ⟨by omega, by omega⟩
        rw [P₁.get_last (by omega), hv] at this; contradiction)
      let Q₂ := P₂.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 2 (P₂.verts.length - 1) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hall2_2 i ⟨hi1, by omega⟩)
      have hr : Reachable G₂ φ₂ (P₂.verts[2]'h2_2) v :=
        ⟨Q₂.castEnds rfl (P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length))⟩
      have hbd1 : IsBoundaryV2 G inV2 (P₂.verts[2]'h2_2) := by
        refine ⟨hv2t_2, P₂.verts[1]'(by omega), hv1f_2, ?_⟩
        have h := P₂.adj_at 1 h2_2
        exact G.symm ((getElem_congr_idx (by omega) h2_2 (rfl : 1 + 1 = 2)) ▸ h)
      have hbd2 : IsBoundaryV2 G inV2 v := by
        refine ⟨hv, P₁.verts[P₁.verts.length - 2]'(by omega), hpre1 _ ⟨by omega, by omega⟩, ?_⟩
        have h := P₁.adj_at (P₁.verts.length - 2) (by omega)
        rw [getElem_congr_idx (by omega) (by omega) (by omega : P₁.verts.length - 2 + 1 = P₁.verts.length - 1),
            P₁.get_last (by omega)] at h
        exact G.symm h
      exact hC1 _ _ hbd1 hw2f_2 hbd2 hvp1 hr
    · -- (2D) vs (2A)
      exfalso
      let Q₂ := IncPath.toInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) P₂ hall2
      let Q₁ := P₁.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 2 (P₁.verts.length - 1) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hall2_1 i ⟨hi1, by omega⟩)
      have hr2 : Reachable G₂ φ₂ u v := ⟨Q₂⟩
      have hr1 : Reachable G₂ φ₂ (P₁.verts[2]'h2_1) v :=
        ⟨Q₁.castEnds rfl (P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length))⟩
      have hadj_a_u : G.adj (P₁.verts[1]'(by omega)) u := G.symm (P₁.adj_zero (by omega))
      have hadj_a_w : G.adj (P₁.verts[1]'(by omega)) (P₁.verts[2]'h2_1) := by
        have h := P₁.adj_at 1 h2_1
        exact (getElem_congr_idx (by omega) h2_1 (rfl : 1 + 1 = 2)) ▸ h
      have huw := hC2 (P₁.verts[1]'(by omega)) hv1f_1 v u (P₁.verts[2]'h2_1)
        hv hu hv2t_1 hu_f1 hw2f_1 hadj_a_u hadj_a_w hr2 hr1
      have h0eq : P₁.verts[0]'(by omega) = P₁.verts[2]'h2_1 := (P₁.get_zero (by omega)).trans huw
      exact absurd (nodup_getElem_inj P₁.nodup (by omega) h2_1 h0eq) (by omega)
    · -- (2D) vs (2B)
      exfalso
      obtain ⟨hk2', h3_2, _, hwk2p⟩ := htail2.resolve_left (fun h2 => by
        have hlast := (getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 1 = P₂.verts.length - 1)).trans (P₂.get_last (by omega))
        rw [hlast, hv] at hk2f; contradiction)
      let Q₁ := P₁.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 2 (P₁.verts.length - 1) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hall2_1 i ⟨hi1, by omega⟩)
      have hr : Reachable G₂ φ₂ (P₁.verts[2]'h2_1) v :=
        ⟨Q₁.castEnds rfl (P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length))⟩
      have hbd1 : IsBoundaryV2 G inV2 (P₁.verts[2]'h2_1) := by
        refine ⟨hv2t_1, P₁.verts[1]'(by omega), hv1f_1, ?_⟩
        have h := P₁.adj_at 1 h2_1
        exact G.symm ((getElem_congr_idx (by omega) h2_1 (rfl : 1 + 1 = 2)) ▸ h)
      have hbd2 : IsBoundaryV2 G inV2 v := by
        refine ⟨hv, P₂.verts[k₂ + 1]'hk₂, hk2f, ?_⟩
        have h := P₂.adj_at (k₂ + 1) hk2'
        rw [getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 1 + 1 = P₂.verts.length - 1), P₂.get_last (by omega)] at h
        exact G.symm h
      have hvp : inWPlus v = true := by
        have hlast := (getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 2 = P₂.verts.length - 1)).trans (P₂.get_last (by omega))
        exact hlast ▸ hwk2p
      exact hC1 _ _ hbd1 hw2f_1 hbd2 hvp hr
    · -- (2D) vs (2C)
      exfalso
      obtain ⟨hlen2, _, hvp2, hpre2⟩ := hst2.resolve_left (fun h => by
        have := h (P₂.verts.length - 1) ⟨by omega, by omega⟩
        rw [P₂.get_last (by omega), hv] at this; contradiction)
      let Q₁ := P₁.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 2 (P₁.verts.length - 1) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hall2_1 i ⟨hi1, by omega⟩)
      have hr : Reachable G₂ φ₂ (P₁.verts[2]'h2_1) v :=
        ⟨Q₁.castEnds rfl (P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length))⟩
      have hbd1 : IsBoundaryV2 G inV2 (P₁.verts[2]'h2_1) := by
        refine ⟨hv2t_1, P₁.verts[1]'(by omega), hv1f_1, ?_⟩
        have h := P₁.adj_at 1 h2_1
        exact G.symm ((getElem_congr_idx (by omega) h2_1 (rfl : 1 + 1 = 2)) ▸ h)
      have hbd2 : IsBoundaryV2 G inV2 v := by
        refine ⟨hv, P₂.verts[P₂.verts.length - 2]'(by omega), hpre2 _ ⟨by omega, by omega⟩, ?_⟩
        have h := P₂.adj_at (P₂.verts.length - 2) (by omega)
        rw [getElem_congr_idx (by omega) (by omega) (by omega : P₂.verts.length - 2 + 1 = P₂.verts.length - 1),
            P₂.get_last (by omega)] at h
        exact G.symm h
      exact hC1 _ _ hbd1 hw2f_1 hbd2 hvp2 hr
    · -- (2D) vs (2D): `[u, a] ++ (G₂-path w⁻ -> v)`
      have ha_eq := h_one u hu _ _ hv1f_1 hv1f_2 (P₁.adj_zero (by omega)) (P₂.adj_zero (by omega))
      let Q₁ := P₁.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 2 (P₁.verts.length - 1) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hall2_1 i ⟨hi1, by omega⟩)
      let Q₂ := P₂.sliceInducedShift (fun x => inV2 x = true) φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj => hV2_val _ _ hx hy hadj) 2 (P₂.verts.length - 1) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hall2_2 i ⟨hi1, by omega⟩)
      have hr1 : Reachable G₂ φ₂ (P₁.verts[2]'h2_1) v :=
        ⟨Q₁.castEnds rfl (P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length))⟩
      have hr2 : Reachable G₂ φ₂ (P₂.verts[2]'h2_2) v :=
        ⟨Q₂.castEnds rfl (P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length))⟩
      have hadj_a1_w1 : G.adj (P₁.verts[1]'(by omega)) (P₁.verts[2]'h2_1) := by
        have h := P₁.adj_at 1 h2_1; exact (getElem_congr_idx (by omega) h2_1 (rfl : 1 + 1 = 2)) ▸ h
      have hadj_a1_w2 : G.adj (P₁.verts[1]'(by omega)) (P₂.verts[2]'h2_2) := by
        rw [ha_eq]; have h := P₂.adj_at 1 h2_2; exact (getElem_congr_idx (by omega) h2_2 (rfl : 1 + 1 = 2)) ▸ h
      have hw_eq := hC2 (P₁.verts[1]'(by omega)) hv1f_1 v (P₁.verts[2]'h2_1) (P₂.verts[2]'h2_2)
        hv hv2t_1 hv2t_2 hw2f_1 hw2f_2 hadj_a1_w1 hadj_a1_w2 hr1 hr2
      let Q₁' := Q₁.castEnds rfl (P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length))
      let Q₂' := Q₂.castEnds hw_eq.symm (P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length))
      have hdrop2 : P₁.verts.drop 2 = P₂.verts.drop 2 := by
        have hq : Q₁'.verts = Q₂'.verts := congrArg IncPath.verts (hgood₂ _ v Q₁' Q₂')
        dsimp only [Q₁', Q₂', Q₁, Q₂, IncPath.castEnds, IncPath.sliceInducedShift_verts] at hq
        rw [List.take_of_length_le (by rw [List.length_drop]; omega),
            List.take_of_length_le (by rw [List.length_drop]; omega)] at hq
        exact hq
      have htake2_1 : P₁.verts.take 2 = [u, P₁.verts[1]'(by omega)] :=
        list_take_two_eq (by omega : 1 < P₁.verts.length) (P₁.get_zero (by omega)) rfl
      have htake2_2 : P₂.verts.take 2 = [u, P₁.verts[1]'(by omega)] :=
        list_take_two_eq (by omega : 1 < P₂.verts.length) (P₂.get_zero (by omega)) ha_eq.symm
      exact incPath_verts_of_drop_eq P₁.verts P₂.verts 2 (htake2_1.trans htake2_2.symm) hdrop2

/-! ## Theorem B: Lemma 3C (Post-$F^+$ Escape Cut) -/

/-- `(E1)` for Lemma 3C: every `v ∈ V₂` is reachable in `E₂⁺⁺` from at most one boundary
    vertex `w ∈ W = {w ∈ V₂ | ∃ a ∈ V₁, G.adj a w}`. -/
def IsLemma3C_E1 {n : Nat} (G : SimpleGraph n) (inV2 : Fin n → Bool)
    (inE2pp : Fin n → Fin n → Bool)
    (hE2pp_symm : ∀ u v, inE2pp u v = inE2pp v u)
    (φ₂ : EdgeLabeling (G.induced (fun v => inV2 v = true))) : Prop :=
  let G₂ := G.induced (fun v => inV2 v = true)
  let E2pp := fun u v => G₂.adj u v ∧ inE2pp u v = true
  let hsymm : ∀ {u v}, E2pp u v → E2pp v u := fun h =>
    ⟨G₂.symm h.1, by rw [hE2pp_symm]; exact h.2⟩
  let G₂pp := G₂.restrictEdges E2pp hsymm
  let φ₂pp : EdgeLabeling G₂pp := φ₂.restrict (fun h => h.1)
  ∀ v w₁ w₂, inV2 v = true → IsBoundaryV2 G inV2 w₁ → IsBoundaryV2 G inV2 w₂ →
    Reachable G₂pp φ₂pp w₁ v → Reachable G₂pp φ₂pp w₂ v → w₁ = w₂

/-- `(E2)` for Lemma 3C: for every `a ∈ V₁` and `u ∈ V₂`, `u` reaches at most one
    vertex of `B_a = N_G(a) ∩ V₂` in `E₂⁰`. -/
def IsLemma3C_E2 {n : Nat} (G : SimpleGraph n) (inV2 : Fin n → Bool)
    (inE2pp : Fin n → Fin n → Bool)
    (hE2pp_symm : ∀ u v, inE2pp u v = inE2pp v u)
    (φ₂ : EdgeLabeling (G.induced (fun v => inV2 v = true))) : Prop :=
  let G₂ := G.induced (fun v => inV2 v = true)
  let E20 := fun u v => G₂.adj u v ∧ inE2pp u v = false
  let hsymm : ∀ {u v}, E20 u v → E20 v u := fun h =>
    ⟨G₂.symm h.1, by rw [hE2pp_symm]; exact h.2⟩
  let G20 := G₂.restrictEdges E20 hsymm
  let φ20 : EdgeLabeling G20 := φ₂.restrict (fun h => h.1)
  ∀ a, inV2 a = false → ∀ u w₁ w₂,
    inV2 u = true → inV2 w₁ = true → inV2 w₂ = true →
    G.adj a w₁ → G.adj a w₂ →
    Reachable G20 φ20 u w₁ → Reachable G20 φ20 u w₂ → w₁ = w₂

/-- `(E3)` for Lemma 3C: for every `a ∈ V₁`, distinct `w₁, w₂ ∈ B_a` with `rankF w₁ < rankF w₂`,
    and `u, v ∈ V₂`, there is no `G₂`-increasing path `u → v` colliding with
    `u -(E₂⁰)-> w₁ -(F)-> a -(F)-> w₂ -(E₂⁺⁺)-> v`. -/
def IsLemma3C_E3 {n : Nat} (G : SimpleGraph n) (inV2 : Fin n → Bool)
    (inE2pp : Fin n → Fin n → Bool)
    (hE2pp_symm : ∀ u v, inE2pp u v = inE2pp v u)
    (φ₂ : EdgeLabeling (G.induced (fun v => inV2 v = true)))
    (rankF : Fin n → Int) : Prop :=
  let G₂ := G.induced (fun v => inV2 v = true)
  let E20 := fun u v => G₂.adj u v ∧ inE2pp u v = false
  let hsymm0 : ∀ {u v}, E20 u v → E20 v u := fun h =>
    ⟨G₂.symm h.1, by rw [hE2pp_symm]; exact h.2⟩
  let G20 := G₂.restrictEdges E20 hsymm0
  let φ20 : EdgeLabeling G20 := φ₂.restrict (fun h => h.1)
  let E2pp := fun u v => G₂.adj u v ∧ inE2pp u v = true
  let hsymmpp : ∀ {u v}, E2pp u v → E2pp v u := fun h =>
    ⟨G₂.symm h.1, by rw [hE2pp_symm]; exact h.2⟩
  let G2pp := G₂.restrictEdges E2pp hsymmpp
  let φ2pp : EdgeLabeling G2pp := φ₂.restrict (fun h => h.1)
  ∀ a, inV2 a = false → ∀ w₁ w₂,
    inV2 w₁ = true → inV2 w₂ = true → G.adj a w₁ → G.adj a w₂ →
    w₁ ≠ w₂ → rankF w₁ < rankF w₂ →
    ∀ u v, inV2 u = true → inV2 v = true →
      Reachable G20 φ20 u w₁ → Reachable G2pp φ2pp w₂ v → ¬ Reachable G₂ φ₂ u v

/-- Intra-block linear order assumption for `rankF`: distinct neighbors of `a ∈ V₁` in `V₂`
    have distinct `rankF` values. -/
def RankFBlockDistinct {n : Nat} (G : SimpleGraph n) (inV2 : Fin n → Bool) (rankF : Fin n → Int) : Prop :=
  ∀ a, inV2 a = false → ∀ w₁ w₂,
    inV2 w₁ = true → inV2 w₂ = true → G.adj a w₁ → G.adj a w₂ → w₁ ≠ w₂ → rankF w₁ ≠ rankF w₂

/-- The 4-band edge-labeling for Lemma 3C:
    `E₁ ⊂ [1, M₁]`, `E₂⁰ ⊂ [M₁ + 1, M₁ + M₂]`, `F ⊂ [M₁ + M₂ + 1, F_HI - 1]`,
    `E₂⁺⁺ ⊂ [F_HI + 1, F_HI + M₂]`. -/
def lemma3CLabeling {n : Nat} (G : SimpleGraph n) (inV2 : Fin n → Bool)
    (inE2pp : Fin n → Fin n → Bool)
    (hE2pp_symm : ∀ u v, inE2pp u v = inE2pp v u)
    (φ₁ : EdgeLabeling (G.induced (fun v => inV2 v = false)))
    (φ₂ : EdgeLabeling (G.induced (fun v => inV2 v = true)))
    (rankF : Fin n → Int) : EdgeLabeling G :=
  let M₁ := 2 * boundAbs φ₁ + 1
  let M₂ := 2 * boundAbs φ₂ + 1
  let rankShift := finMax (fun z => -rankF z)
  let rankMax := finMax (fun z => rankF z + rankShift)
  let F_base := M₁ + M₂ + 1
  let F_HI := F_base + (rankMax + 1) * ↑(n * n + 1)
  let wOf : Fin n → Fin n → Fin n := fun x y => if inV2 x then x else y
  { val := fun u v =>
      if inV2 u = false ∧ inV2 v = false then φ₁.normalize.val u v
      else if inV2 u = true ∧ inV2 v = true then
        if inE2pp u v = false then φ₂.normalize.val u v + M₁
        else φ₂.normalize.val u v + F_HI
      else F_base + (rankF (wOf u v) + rankShift) * ↑(n * n + 1) + edgeCode n u v
    symm := fun u v => by
      cases hu : inV2 u <;> cases hv : inV2 v
      · simp [φ₁.normalize.symm]
      · simp [wOf, hu, hv, edgeCode_symm]
      · simp [wOf, hu, hv, edgeCode_symm]
      · cases hep : inE2pp u v
        · have hep' : inE2pp v u = false := (hE2pp_symm u v).symm.trans hep
          simp [hep', φ₂.normalize.symm]
        · have hep' : inE2pp v u = true := (hE2pp_symm u v).symm.trans hep
          simp [hep', φ₂.normalize.symm]
    adj_inj := fun {u v x y} huv hxy heq => by
      have hM₁ : 0 ≤ boundAbs φ₁ := boundAbs_nonneg φ₁
      have hM₂ : 0 ≤ boundAbs φ₂ := boundAbs_nonneg φ₂
      have b1_uv := φ₁.normalize_bounds u v
      have b1_xy := φ₁.normalize_bounds x y
      have b2_uv := φ₂.normalize_bounds u v
      have b2_xy := φ₂.normalize_bounds x y
      have ec_uv_0 := edgeCode_nonneg n u v
      have ec_xy_0 := edgeCode_nonneg n x y
      have ec_uv_b := edgeCode_lt_bound n u v
      have ec_xy_b := edgeCode_lt_bound n x y
      have h_rs : ∀ z, 0 ≤ rankF z + rankShift := fun z => by
        have h := le_finMax (fun t => -rankF t) z
        change -rankF z ≤ rankShift at h; omega
      have h_rm : ∀ z, rankF z + rankShift ≤ rankMax := fun z =>
        le_finMax (fun t => rankF t + rankShift) z
      have h_rm_nn : 0 ≤ rankMax := by
        rcases Fin.pos_iff_nonempty.mp (Fin.pos u) with ⟨z⟩
        exact Int.le_trans (h_rs z) (h_rm z)
      have hB_pos : (0 : Int) < ↑(n * n + 1) := by omega
      have h_f_bounds : ∀ a b, F_base ≤ F_base + (rankF (wOf a b) + rankShift) * ↑(n * n + 1) + edgeCode n a b ∧
          F_base + (rankF (wOf a b) + rankShift) * ↑(n * n + 1) + edgeCode n a b < F_HI := fun a b => by
        have h1 : 0 ≤ (rankF (wOf a b) + rankShift) * ↑(n * n + 1) :=
          Int.mul_nonneg (h_rs _) (Int.le_of_lt hB_pos)
        have h2 : (rankF (wOf a b) + rankShift) * ↑(n * n + 1) ≤ rankMax * ↑(n * n + 1) :=
          Int.mul_le_mul_of_nonneg_right (h_rm _) (Int.le_of_lt hB_pos)
        have h3 := edgeCode_nonneg n a b
        have h4 := edgeCode_lt_bound n a b
        have h5 : (rankMax + 1) * ↑(n * n + 1) = rankMax * ↑(n * n + 1) + ↑(n * n + 1) := by
          rw [Int.add_mul, Int.one_mul]
        refine ⟨by omega, by dsimp only [F_HI]; omega⟩
      cases hu : inV2 u <;> cases hv : inV2 v <;> cases hx : inV2 x <;> cases hy : inV2 y
      all_goals simp only [hu, hv, hx, hy, Bool.false_eq_true, Bool.true_eq_false,
        and_self, and_true, and_false, ↓reduceIte] at heq
      · exact φ₁.normalize.adj_inj ⟨hu, hv, huv⟩ ⟨hx, hy, hxy⟩ heq
      · have := h_f_bounds x y; omega
      · have := h_f_bounds x y; omega
      · cases hep_xy : inE2pp x y <;> simp only [hep_xy, Bool.true_eq_false, ↓reduceIte] at heq <;>
          (have : 0 ≤ rankMax * ↑(n * n + 1) := Int.mul_nonneg h_rm_nn (Int.le_of_lt hB_pos);
           have : (rankMax + 1) * ↑(n * n + 1) = rankMax * ↑(n * n + 1) + ↑(n * n + 1) := by rw [Int.add_mul, Int.one_mul];
           dsimp only [F_HI, F_base, M₁, M₂] at heq; omega)
      · have := h_f_bounds u v; omega
      · have heq' : (rankF (wOf u v) + rankShift) * ↑(n * n + 1) + edgeCode n u v =
            (rankF (wOf x y) + rankShift) * ↑(n * n + 1) + edgeCode n x y := by omega
        have hec := (lex_int_eq hB_pos ec_uv_0 ec_uv_b ec_xy_0 ec_xy_b heq').2
        exact edgeCode_inj n hec
      · have heq' : (rankF (wOf u v) + rankShift) * ↑(n * n + 1) + edgeCode n u v =
            (rankF (wOf x y) + rankShift) * ↑(n * n + 1) + edgeCode n x y := by omega
        have hec := (lex_int_eq hB_pos ec_uv_0 ec_uv_b ec_xy_0 ec_xy_b heq').2
        exact edgeCode_inj n hec
      · have fb := h_f_bounds u v
        cases hep_xy : inE2pp x y <;> simp only [hep_xy, Bool.true_eq_false, ↓reduceIte] at heq <;> omega
      · have := h_f_bounds u v; omega
      · have heq' : (rankF (wOf u v) + rankShift) * ↑(n * n + 1) + edgeCode n u v =
            (rankF (wOf x y) + rankShift) * ↑(n * n + 1) + edgeCode n x y := by omega
        have hec := (lex_int_eq hB_pos ec_uv_0 ec_uv_b ec_xy_0 ec_xy_b heq').2
        exact edgeCode_inj n hec
      · have heq' : (rankF (wOf u v) + rankShift) * ↑(n * n + 1) + edgeCode n u v =
            (rankF (wOf x y) + rankShift) * ↑(n * n + 1) + edgeCode n x y := by omega
        have hec := (lex_int_eq hB_pos ec_uv_0 ec_uv_b ec_xy_0 ec_xy_b heq').2
        exact edgeCode_inj n hec
      · have fb := h_f_bounds u v
        cases hep_xy : inE2pp x y <;> simp only [hep_xy, Bool.true_eq_false, ↓reduceIte] at heq <;> omega
      · cases hep_uv : inE2pp u v <;> simp only [hep_uv, Bool.true_eq_false, ↓reduceIte] at heq <;>
          (have : 0 ≤ rankMax * ↑(n * n + 1) := Int.mul_nonneg h_rm_nn (Int.le_of_lt hB_pos);
           have : (rankMax + 1) * ↑(n * n + 1) = rankMax * ↑(n * n + 1) + ↑(n * n + 1) := by rw [Int.add_mul, Int.one_mul];
           dsimp only [F_HI, F_base, M₁, M₂] at heq; omega)
      · have fb := h_f_bounds x y
        cases hep_uv : inE2pp u v <;> simp only [hep_uv, Bool.true_eq_false, ↓reduceIte] at heq <;> omega
      · have fb := h_f_bounds x y
        cases hep_uv : inE2pp u v <;> simp only [hep_uv, Bool.true_eq_false, ↓reduceIte] at heq <;> omega
      · cases hep_uv : inE2pp u v <;> cases hep_xy : inE2pp x y <;>
          simp only [hep_uv, hep_xy, Bool.true_eq_false, ↓reduceIte] at heq
        · exact φ₂.normalize.adj_inj ⟨hu, hv, huv⟩ ⟨hx, hy, hxy⟩ (by omega)
        · have : 0 ≤ rankMax * ↑(n * n + 1) := Int.mul_nonneg h_rm_nn (Int.le_of_lt hB_pos)
          have : (rankMax + 1) * ↑(n * n + 1) = rankMax * ↑(n * n + 1) + ↑(n * n + 1) := by rw [Int.add_mul, Int.one_mul]
          dsimp only [F_HI, F_base, M₁, M₂] at heq; omega
        · have : 0 ≤ rankMax * ↑(n * n + 1) := Int.mul_nonneg h_rm_nn (Int.le_of_lt hB_pos)
          have : (rankMax + 1) * ↑(n * n + 1) = rankMax * ↑(n * n + 1) + ↑(n * n + 1) := by rw [Int.add_mul, Int.one_mul]
          dsimp only [F_HI, F_base, M₁, M₂] at heq; omega
        · exact φ₂.normalize.adj_inj ⟨hu, hv, huv⟩ ⟨hx, hy, hxy⟩ (by omega) }

/-- Strictly increasing chains satisfy transitivity for all earlier vs later edges. -/
theorem isIncChain_lt {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G} {L : List (Fin n)}
    (hi : IsIncChain φ L) (i j : Nat) (hj : j + 1 < L.length) (hij : i < j) :
    φ.val (L[i]'(by omega)) (L[i + 1]'(by omega)) < φ.val (L[j]'(by omega)) (L[j + 1]'hj) := by
  induction j generalizing i with
  | zero => omega
  | succ j' ih =>
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    · exact isIncChain_get hi i (by omega)
    · have h1 := ih i (by omega) hlt
      have h2 := isIncChain_get hi j' (by omega)
      exact Int.lt_trans h1 h2

/-- Helper for `List.drop` peeling one element at an in-bounds index. -/
theorem list_drop_cons_getElem {α : Type} {L : List α} {k : Nat} (hk : k < L.length) :
    L.drop k = L[k]'hk :: L.drop (k + 1) := by
  induction L generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih (by simp only [List.length_cons] at hk; omega)

/-- Any increasing path under `lemma3CLabeling` whose vertices all lie in `V₂` restricts
    to an increasing path in `(G[V₂], φ₂)`. -/
def IncPath.toInduced_L3C {n : Nat} {G : SimpleGraph n} (inV2 : Fin n → Bool)
    (inE2pp : Fin n → Fin n → Bool) (hE2pp_symm : ∀ u v, inE2pp u v = inE2pp v u)
    (φ₁ : EdgeLabeling (G.induced (fun v => inV2 v = false)))
    (φ₂ : EdgeLabeling (G.induced (fun v => inV2 v = true)))
    (rankF : Fin n → Int)
    (hE2pp_gt : ∀ u v, inV2 u = true → inV2 v = true → G.adj u v →
      inE2pp u v = false → ∀ x y, inV2 x = true → inV2 y = true → G.adj x y →
      inE2pp x y = true → φ₂.val u v < φ₂.val x y)
    {u v : Fin n} (P : IncPath G (lemma3CLabeling G inV2 inE2pp hE2pp_symm φ₁ φ₂ rankF) u v)
    (hall : ∀ i (hi : i < P.verts.length), inV2 (P.verts[i]'hi) = true) :
    IncPath (G.induced (fun x => inV2 x = true)) φ₂ u v where
  verts := P.verts
  head_eq := P.head_eq
  last_eq := P.last_eq
  nodup := P.nodup
  adjChain := isAdjChain_of_get (by intro h0; have := P.length_pos; rw [h0] at this; simp at this)
    fun j hj => ⟨hall j (by omega), hall (j + 1) hj, P.adj_at j hj⟩
  incChain := isIncChain_of_get (by intro h0; have := P.length_pos; rw [h0] at this; simp at this)
    fun k hk => by
      have hk1 : k + 1 < P.verts.length := by omega
      have hlt := isIncChain_get P.incChain k hk
      have ha := hall k (by omega)
      have hb := hall (k + 1) hk1
      have hc := hall (k + 2) hk
      have hadj1 := P.adj_at k hk1
      have hadj2 := P.adj_at (k + 1) hk
      have h_lval : ∀ a b, inV2 a = true → inV2 b = true →
          (lemma3CLabeling G inV2 inE2pp hE2pp_symm φ₁ φ₂ rankF).val a b =
            if inE2pp a b = false then φ₂.val a b + (boundAbs φ₂ + 1 + (2 * boundAbs φ₁ + 1))
            else φ₂.val a b + (boundAbs φ₂ + 1 +
              ((2 * boundAbs φ₁ + 1) + (2 * boundAbs φ₂ + 1) + 1 +
                (finMax (fun z => rankF z + finMax (fun t => -rankF t)) + 1) * ↑(n * n + 1))) := by
        intro a b ha' hb'
        dsimp only [lemma3CLabeling, EdgeLabeling.normalize, EdgeLabeling.shift]
        simp [ha', hb']
        cases hep : inE2pp a b <;> simp <;> omega
      rw [h_lval _ _ ha hb, h_lval _ _ hb hc] at hlt
      have h_rs : ∀ z, 0 ≤ rankF z + finMax (fun t => -rankF t) := fun z => by
        have h := le_finMax (fun t => -rankF t) z; omega
      have h_rm_nn : 0 ≤ finMax (fun z => rankF z + finMax (fun t => -rankF t)) := by
        rcases Fin.pos_iff_nonempty.mp (Fin.pos u) with ⟨z⟩
        exact Int.le_trans (h_rs z) (le_finMax (fun z => rankF z + finMax (fun t => -rankF t)) z)
      have b1 := boundAbs_nonneg φ₁
      have b2 := boundAbs_nonneg φ₂
      have b2_e1 := φ₂.normalize_bounds (P.verts[k]'(by omega)) (P.verts[k + 1]'hk1)
      have b2_e2 := φ₂.normalize_bounds (P.verts[k + 1]'hk1) (P.verts[k + 2]'hk)
      dsimp only [EdgeLabeling.normalize] at b2_e1 b2_e2
      have hm := Int.mul_nonneg (by omega : 0 ≤ finMax (fun z => rankF z + finMax (fun t => -rankF t)) + 1)
        (by omega : (0 : Int) ≤ ↑(n * n + 1))
      cases h1 : inE2pp (P.verts[k]'(by omega)) (P.verts[k + 1]'hk1) <;>
        cases h2 : inE2pp (P.verts[k + 1]'hk1) (P.verts[k + 2]'hk)
      · simp only [h1, h2, ↓reduceIte] at hlt; omega
      · exact hE2pp_gt _ _ ha hb hadj1 h1 _ _ hb hc hadj2 h2
      · simp only [h1, h2, Bool.true_eq_false, ↓reduceIte] at hlt; omega
      · simp only [h1, h2, Bool.true_eq_false, ↓reduceIte] at hlt; omega

theorem IncPath.toInduced_L3C_verts {n : Nat} {G : SimpleGraph n} (inV2 : Fin n → Bool)
    (inE2pp : Fin n → Fin n → Bool) (hE2pp_symm : ∀ u v, inE2pp u v = inE2pp v u)
    (φ₁ : EdgeLabeling (G.induced (fun v => inV2 v = false)))
    (φ₂ : EdgeLabeling (G.induced (fun v => inV2 v = true)))
    (rankF : Fin n → Int)
    (hE2pp_gt : ∀ u v, inV2 u = true → inV2 v = true → G.adj u v →
      inE2pp u v = false → ∀ x y, inV2 x = true → inV2 y = true → G.adj x y →
      inE2pp x y = true → φ₂.val u v < φ₂.val x y)
    {u v : Fin n} (P : IncPath G (lemma3CLabeling G inV2 inE2pp hE2pp_symm φ₁ φ₂ rankF) u v)
    (hall : ∀ i (hi : i < P.verts.length), inV2 (P.verts[i]'hi) = true) :
    (IncPath.toInduced_L3C inV2 inE2pp hE2pp_symm φ₁ φ₂ rankF hE2pp_gt P hall).verts = P.verts := rfl

/-- Lift an `IncPath` from `G₂⁰` (or `G₂⁺⁺`) inside `[s..t]` of `P` under `lemma3CLabeling`. -/
def IncPath.sliceRestrict_L3C {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    (S : Fin n → Prop) (E : Fin n → Fin n → Prop)
    (hEsymm : ∀ {x y}, E x y → E y x)
    (φS : EdgeLabeling (G.induced S))
    (c : Int)
    (heq : ∀ {x y : Fin n}, S x → S y → G.adj x y → E x y → φ.val x y = φS.val x y + c)
    {u v : Fin n} (P : IncPath G φ u v) (s t : Nat) (hs : s ≤ t) (ht : t < P.verts.length)
    (hallS : ∀ i (hi : s ≤ i ∧ i ≤ t), S (P.verts[i]'(by omega)))
    (hallE : ∀ i (hi : s ≤ i ∧ i < t), E (P.verts[i]'(by omega)) (P.verts[i + 1]'(by omega))) :
    IncPath ((G.induced S).restrictEdges E hEsymm) (φS.restrict (fun h => h.1))
      (P.verts[s]'(by omega)) (P.verts[t]'ht) :=
  let D := P.dropSuffix s (by omega)
  have hD_len : D.verts.length = P.verts.length - s := P.dropSuffix_length s (by omega)
  have hts_lt : t - s < D.verts.length := by omega
  let T := D.takePrefix (t - s) hts_lt
  have hT_len : T.verts.length = (t - s) + 1 := D.takePrefix_length (t - s) hts_lt
  have hT_ne : T.verts ≠ [] := by intro h0; rw [h0] at hT_len; simp at hT_len
  have hT_S : ∀ i (hi : i < T.verts.length), S (T.verts[i]'hi) := fun i hi => by
    have hi_d : i < D.verts.length := by omega
    have h1 : T.verts[i]'hi = D.verts[i]'hi_d := D.takePrefix_getElem (t - s) hts_lt i hi
    have h2 : D.verts[i]'hi_d = P.verts[s + i]'(by omega) := P.dropSuffix_getElem s (by omega) i hi_d
    rw [h1, h2]; exact hallS (s + i) ⟨by omega, by omega⟩
  have hT_E : ∀ k (hk : k + 1 < T.verts.length), E (T.verts[k]'(by omega)) (T.verts[k + 1]'hk) := fun k hk => by
    have hk_d : k < D.verts.length := by omega
    have hk1_d : k + 1 < D.verts.length := by omega
    have h1 : T.verts[k]'(by omega) = D.verts[k]'hk_d :=
      D.takePrefix_getElem (t - s) hts_lt k (by change k < T.verts.length; omega)
    have h2 : T.verts[k + 1]'hk = D.verts[k + 1]'hk1_d :=
      D.takePrefix_getElem (t - s) hts_lt (k + 1) (by change k + 1 < T.verts.length; omega)
    have h3 : D.verts[k]'hk_d = P.verts[s + k]'(by omega) := P.dropSuffix_getElem s (by omega) k hk_d
    have h4 : D.verts[k + 1]'hk1_d = P.verts[s + (k + 1)]'(by omega) :=
      P.dropSuffix_getElem s (by omega) (k + 1) hk1_d
    rw [h1, h2, h3, h4, getElem_congr_idx (by omega) (by omega : s + k + 1 < P.verts.length)
      (by omega : s + (k + 1) = s + k + 1)]
    exact hallE (s + k) ⟨by omega, by omega⟩
  have hT_adj_S : IsAdjChain (G.induced S) T.verts :=
    isAdjChain_of_get hT_ne fun k hk =>
      ⟨hT_S k (by omega), hT_S (k + 1) hk, isAdjChain_get T.adjChain k hk⟩
  have hT_adj_R : IsAdjChain ((G.induced S).restrictEdges E hEsymm) T.verts :=
    isAdjChain_of_get hT_ne fun k hk =>
      ⟨isAdjChain_get hT_adj_S k hk, hT_E k hk⟩
  have hT_inc : IsIncChain
      (φS.restrict (fun {x y} (h : ((G.induced S).restrictEdges E hEsymm).adj x y) => h.1)) T.verts :=
    isIncChain_of_get hT_ne fun k hk => by
      have hk1 : k + 1 < T.verts.length := by omega
      have hlt := isIncChain_get T.incChain k hk
      have ha1 := (isAdjChain_get hT_adj_S k hk1).2.2
      have ha2 := (isAdjChain_get hT_adj_S (k + 1) hk).2.2
      have h_val1 : φ.val (T.verts[k]'(by omega)) (T.verts[k + 1]'hk1) =
          φS.val (T.verts[k]'(by omega)) (T.verts[k + 1]'hk1) + c :=
        heq (hT_S k (by omega)) (hT_S (k + 1) hk1) ha1 (hT_E k hk1)
      have h_val2 : φ.val (T.verts[k + 1]'hk1) (T.verts[k + 2]'hk) =
          φS.val (T.verts[k + 1]'hk1) (T.verts[k + 2]'hk) + c :=
        heq (hT_S (k + 1) hk1) (hT_S (k + 2) hk) ha2 (hT_E (k + 1) hk)
      dsimp only [EdgeLabeling.restrict]
      omega
  have hstart : T.verts[0]'(by omega) = P.verts[s]'(by omega) := by
    have h0_d : 0 < D.verts.length := by omega
    have h1 : T.verts[0]'(by omega) = D.verts[0]'h0_d :=
      D.takePrefix_getElem (t - s) hts_lt 0 (by change 0 < T.verts.length; omega)
    have h2 : D.verts[0]'h0_d = P.verts[s + 0]'(by omega) := P.dropSuffix_getElem s (by omega) 0 h0_d
    exact (h1.trans h2).trans (getElem_congr_idx (by omega) (by omega) (Nat.add_zero s))
  have hend : T.verts[T.verts.length - 1]'(by omega) = P.verts[t]'ht := by
    have h1 : T.verts[T.verts.length - 1]'(by omega) = D.verts[t - s]'hts_lt := by
      have hsub := D.takePrefix_getElem (t - s) hts_lt (T.verts.length - 1)
        (by change T.verts.length - 1 < T.verts.length; omega)
      exact hsub.trans (getElem_congr_idx (by omega) hts_lt (by omega))
    have h2 : D.verts[t - s]'hts_lt = P.verts[s + (t - s)]'(by omega) :=
      P.dropSuffix_getElem s (by omega) (t - s) hts_lt
    exact (h1.trans h2).trans (getElem_congr_idx (by omega) ht (by omega))
  have hhead : T.verts.head? = some (P.verts[s]'(by omega)) :=
    (list_head?_eq_some_get_zero (by omega : 0 < T.verts.length)).trans (congrArg some hstart)
  have hlast : T.verts.getLast? = some (P.verts[t]'ht) := by
    have hne : T.verts ≠ [] := by intro h0; rw [h0] at hT_len; simp at hT_len
    have hTl : T.verts.getLast? = some (T.verts[T.verts.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    exact hTl.trans (congrArg some hend)
  { verts := T.verts, head_eq := hhead, last_eq := hlast, nodup := T.nodup,
    adjChain := hT_adj_R, incChain := hT_inc }

@[simp] theorem IncPath.sliceRestrict_L3C_verts {n : Nat} {G : SimpleGraph n} {φ : EdgeLabeling G}
    (S : Fin n → Prop) (E : Fin n → Fin n → Prop)
    (hEsymm : ∀ {x y}, E x y → E y x)
    (φS : EdgeLabeling (G.induced S))
    (c : Int)
    (heq : ∀ {x y : Fin n}, S x → S y → G.adj x y → E x y → φ.val x y = φS.val x y + c)
    {u v : Fin n} (P : IncPath G φ u v) (s t : Nat) (hs : s ≤ t) (ht : t < P.verts.length)
    (hallS : ∀ i (hi : s ≤ i ∧ i ≤ t), S (P.verts[i]'(by omega)))
    (hallE : ∀ i (hi : s ≤ i ∧ i < t), E (P.verts[i]'(by omega)) (P.verts[i + 1]'(by omega))) :
    (P.sliceRestrict_L3C S E hEsymm φS c heq s t hs ht hallS hallE).verts =
      (P.verts.drop s).take (t - s + 1) := rfl

/-- **Theorem B — Lemma 3C (Post-$F^+$ Escape Cut)**:
    If `inV2` is a 1-island, `(G₁, φ₁)` and `(G₂, φ₂)` are good with `E₂⁰ < E₂⁺⁺` under `φ₂`,
    and `(E1)`, `(E2)`, `(E3)` hold with block-distinct `rankF`, then the 4-band labeling
    `E₁ < E₂⁰ < F < E₂⁺⁺` (`lemma3CLabeling`) is a good edge-labeling of `G`. -/
theorem lemma3C_post_F_escape {n : Nat} (G : SimpleGraph n) (inV2 : Fin n → Bool)
    (h_one : IsOneIsland G inV2)
    (inE2pp : Fin n → Fin n → Bool)
    (hE2pp_symm : ∀ u v, inE2pp u v = inE2pp v u)
    (φ₁ : EdgeLabeling (G.induced (fun v => inV2 v = false)))
    (hgood₁ : IsGood (G.induced (fun v => inV2 v = false)) φ₁)
    (φ₂ : EdgeLabeling (G.induced (fun v => inV2 v = true)))
    (hgood₂ : IsGood (G.induced (fun v => inV2 v = true)) φ₂)
    (hE2pp_gt : ∀ u v, inV2 u = true → inV2 v = true → G.adj u v →
      inE2pp u v = false → ∀ x y, inV2 x = true → inV2 y = true → G.adj x y →
      inE2pp x y = true → φ₂.val u v < φ₂.val x y)
    (rankF : Fin n → Int)
    (hrank : RankFBlockDistinct G inV2 rankF)
    (hE1 : IsLemma3C_E1 G inV2 inE2pp hE2pp_symm φ₂)
    (hE2 : IsLemma3C_E2 G inV2 inE2pp hE2pp_symm φ₂)
    (hE3 : IsLemma3C_E3 G inV2 inE2pp hE2pp_symm φ₂ rankF) :
    HasGoodLabeling G := by
  let φ := lemma3CLabeling G inV2 inE2pp hE2pp_symm φ₁ φ₂ rankF
  refine ⟨φ, ?_⟩
  let G₁ := G.induced (fun v => inV2 v = false)
  let G₂ := G.induced (fun v => inV2 v = true)
  let E20 := fun u v => G₂.adj u v ∧ inE2pp u v = false
  let hsymm0 : ∀ {u v}, E20 u v → E20 v u := fun h => ⟨G₂.symm h.1, by rw [hE2pp_symm]; exact h.2⟩
  let G20 := G₂.restrictEdges E20 hsymm0
  let φ20 : EdgeLabeling G20 := φ₂.restrict (fun h => h.1)
  let E2pp := fun u v => G₂.adj u v ∧ inE2pp u v = true
  let hsymmpp : ∀ {u v}, E2pp u v → E2pp v u := fun h => ⟨G₂.symm h.1, by rw [hE2pp_symm]; exact h.2⟩
  let G2pp := G₂.restrictEdges E2pp hsymmpp
  let φ2pp : EdgeLabeling G2pp := φ₂.restrict (fun h => h.1)
  let M₁ := 2 * boundAbs φ₁ + 1
  let M₂ := 2 * boundAbs φ₂ + 1
  let rankShift := finMax (fun z => -rankF z)
  let rankMax := finMax (fun z => rankF z + rankShift)
  let F_base := M₁ + M₂ + 1
  let F_HI := F_base + (rankMax + 1) * ↑(n * n + 1)
  have hM₁ : 0 ≤ boundAbs φ₁ := boundAbs_nonneg φ₁
  have hM₂ : 0 ≤ boundAbs φ₂ := boundAbs_nonneg φ₂
  have h_rs : ∀ z, 0 ≤ rankF z + rankShift := fun z => by
    have h := le_finMax (fun t => -rankF t) z; change -rankF z ≤ rankShift at h; omega
  have h_rm : ∀ z, rankF z + rankShift ≤ rankMax := fun z =>
    le_finMax (fun t => rankF t + rankShift) z
  have hB_pos : (0 : Int) < ↑(n * n + 1) := by omega
  have h_rm_nn : ∀ {z : Fin n}, 0 ≤ rankMax := fun {z} => Int.le_trans (h_rs z) (h_rm z)
  -- Band value lemmas
  have hV1_bounds : ∀ x y, inV2 x = false → inV2 y = false → 1 ≤ φ.val x y ∧ φ.val x y ≤ M₁ := fun x y hx hy => by
    have b1 := φ₁.normalize_bounds x y
    dsimp only [φ, lemma3CLabeling, M₁]; simp [hx, hy]; omega
  have hE20_bounds : ∀ x y, inV2 x = true → inV2 y = true → inE2pp x y = false →
      M₁ + 1 ≤ φ.val x y ∧ φ.val x y ≤ M₁ + M₂ := fun x y hx hy hep => by
    have b2 := φ₂.normalize_bounds x y
    dsimp only [φ, lemma3CLabeling, M₁, M₂]; simp [hx, hy, hep]; omega
  have hF_bounds : ∀ x y, inV2 x ≠ inV2 y → F_base ≤ φ.val x y ∧ φ.val x y < F_HI := fun x y hne => by
    dsimp only [φ, lemma3CLabeling, F_HI, F_base, M₁, M₂, rankMax, rankShift]
    have hcases : ∀ {a b : Bool}, a = true ∨ a = false := fun {a} => by cases a <;> simp
    cases hxt : inV2 x <;> cases hyt : inV2 y
    · exact absurd (hxt.trans hyt.symm) hne
    · simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, ↓reduceIte]
      have h1 : 0 ≤ (rankF y + finMax (fun z => -rankF z)) * ↑(n * n + 1) :=
        Int.mul_nonneg (h_rs _) (Int.le_of_lt hB_pos)
      have h2 : (rankF y + finMax (fun z => -rankF z)) * ↑(n * n + 1) ≤
          finMax (fun z => rankF z + finMax (fun z => -rankF z)) * ↑(n * n + 1) :=
        Int.mul_le_mul_of_nonneg_right (h_rm _) (Int.le_of_lt hB_pos)
      have h3 := edgeCode_nonneg n x y; have h4 := edgeCode_lt_bound n x y
      have h5 : (finMax (fun z => rankF z + finMax (fun z => -rankF z)) + 1) * ↑(n * n + 1) =
          finMax (fun z => rankF z + finMax (fun z => -rankF z)) * ↑(n * n + 1) + ↑(n * n + 1) := by
        rw [Int.add_mul, Int.one_mul]
      refine ⟨by omega, by omega⟩
    · simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, ↓reduceIte]
      have h1 : 0 ≤ (rankF x + finMax (fun z => -rankF z)) * ↑(n * n + 1) :=
        Int.mul_nonneg (h_rs _) (Int.le_of_lt hB_pos)
      have h2 : (rankF x + finMax (fun z => -rankF z)) * ↑(n * n + 1) ≤
          finMax (fun z => rankF z + finMax (fun z => -rankF z)) * ↑(n * n + 1) :=
        Int.mul_le_mul_of_nonneg_right (h_rm _) (Int.le_of_lt hB_pos)
      have h3 := edgeCode_nonneg n x y; have h4 := edgeCode_lt_bound n x y
      have h5 : (finMax (fun z => rankF z + finMax (fun z => -rankF z)) + 1) * ↑(n * n + 1) =
          finMax (fun z => rankF z + finMax (fun z => -rankF z)) * ↑(n * n + 1) + ↑(n * n + 1) := by
        rw [Int.add_mul, Int.one_mul]
      refine ⟨by omega, by omega⟩
    · exact absurd (hxt.trans hyt.symm) hne
  have hE2pp_bounds : ∀ x y, inV2 x = true → inV2 y = true → inE2pp x y = true →
      F_HI + 1 ≤ φ.val x y := fun x y hx hy hep => by
    have b2 := φ₂.normalize_bounds x y
    dsimp only [φ, lemma3CLabeling, F_HI, F_base, M₁, M₂, rankMax, rankShift]
    simp [hx, hy, hep]; omega
  have hV1_val : ∀ x y, inV2 x = false → inV2 y = false → G.adj x y →
      φ.val x y = φ₁.val x y + (boundAbs φ₁ + 1) := fun x y hx hy _ => by
    dsimp only [φ, lemma3CLabeling, EdgeLabeling.normalize, EdgeLabeling.shift]; simp [hx, hy]
  have hE20_val : ∀ x y, inV2 x = true → inV2 y = true → G.adj x y → E20 x y →
      φ.val x y = φ₂.val x y + (boundAbs φ₂ + 1 + M₁) := fun x y hx hy _ he => by
    dsimp only [φ, lemma3CLabeling, EdgeLabeling.normalize, EdgeLabeling.shift]
    simp [hx, hy, he.2]; omega
  have hE2pp_val : ∀ x y, inV2 x = true → inV2 y = true → G.adj x y → E2pp x y →
      φ.val x y = φ₂.val x y + (boundAbs φ₂ + 1 + F_HI) := fun x y hx hy _ he => by
    dsimp only [φ, lemma3CLabeling, EdgeLabeling.normalize, EdgeLabeling.shift,
      F_HI, F_base, M₁, M₂, rankMax, rankShift]
    simp [hx, hy, he.2]; omega
  -- Helper: once on E₂⁺⁺, all subsequent edges are E₂⁺⁺
  have E2pp_forever : ∀ {u v : Fin n} (P : IncPath G φ u v) (k : Nat) (hk : k + 1 < P.verts.length),
      inV2 (P.verts[k]'(by omega)) = true → inV2 (P.verts[k + 1]'hk) = true →
      inE2pp (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) = true →
      ∀ j (hj : j + 1 < P.verts.length), k ≤ j →
        inV2 (P.verts[j]'(by omega)) = true ∧ inV2 (P.verts[j + 1]'hj) = true ∧
        inE2pp (P.verts[j]'(by omega)) (P.verts[j + 1]'hj) = true := by
    intro u v P k hk hkt hk1t hep j hj hkj
    have hval_k := hE2pp_bounds (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) hkt hk1t hep
    have hlt : φ.val (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) ≤
        φ.val (P.verts[j]'(by omega)) (P.verts[j + 1]'hj) := by
      rcases Nat.eq_or_lt_of_le hkj with rfl | hlt_kj
      · exact Int.le_refl _
      · exact Int.le_of_lt (isIncChain_lt P.incChain k j hj hlt_kj)
    cases hjt : inV2 (P.verts[j]'(by omega)) <;> cases hj1t : inV2 (P.verts[j + 1]'hj)
    · exfalso; have := (hV1_bounds (P.verts[j]'(by omega)) (P.verts[j + 1]'hj) hjt hj1t).2
      have := h_rm_nn (z := u)
      have h_mul := Int.mul_nonneg (by omega : 0 ≤ rankMax + 1) (Int.le_of_lt hB_pos)
      dsimp only [F_HI, F_base, M₁, M₂] at hlt hval_k; omega
    · exfalso
      have := (hF_bounds (P.verts[j]'(by omega)) (P.verts[j + 1]'hj) (by rw [hjt, hj1t]; decide)).2
      omega
    · exfalso
      have := (hF_bounds (P.verts[j]'(by omega)) (P.verts[j + 1]'hj) (by rw [hjt, hj1t]; decide)).2
      omega
    · cases hej : inE2pp (P.verts[j]'(by omega)) (P.verts[j + 1]'hj)
      · exfalso
        have := (hE20_bounds (P.verts[j]'(by omega)) (P.verts[j + 1]'hj) hjt hj1t hej).2
        have := h_rm_nn (z := u)
        have h_mul := Int.mul_nonneg (by omega : 0 ≤ rankMax + 1) (Int.le_of_lt hB_pos)
        dsimp only [F_HI, F_base, M₁, M₂] at hlt hval_k; omega
      · exact ⟨rfl, rfl, rfl⟩
  -- Helper: from any F-edge into V₂ (`verts[k] ∈ V₁`, `verts[k+1] ∈ V₂`),
  -- every subsequent edge must stay in V₂ and lie in E₂⁺⁺!
  have no_V1_after_V1_to_V2 : ∀ {u v : Fin n} (P : IncPath G φ u v) (k : Nat) (hk : k + 1 < P.verts.length),
      inV2 (P.verts[k]'(by omega)) = false → inV2 (P.verts[k + 1]'hk) = true →
      ∀ j (hj : j + 1 < P.verts.length), k < j →
        inV2 (P.verts[j]'(by omega)) = true ∧ inV2 (P.verts[j + 1]'hj) = true ∧
        inE2pp (P.verts[j]'(by omega)) (P.verts[j + 1]'hj) = true := by
    intro u v P k hk hkf hk1t j hj hkj
    have hk2_lt : k + 2 < P.verts.length := by omega
    have h_step1 : inV2 (P.verts[k + 2]'hk2_lt) = true ∧
        inE2pp (P.verts[k + 1]'hk) (P.verts[k + 2]'hk2_lt) = true := by
      have hinc := isIncChain_get P.incChain k hk2_lt
      cases hk2 : inV2 (P.verts[k + 2]'hk2_lt)
      · exfalso
        have ha_eq := h_one _ hk1t _ _ hkf hk2 (G.symm (P.adj_at k hk)) (P.adj_at (k + 1) hk2_lt)
        exact absurd (nodup_getElem_inj P.nodup (by omega) hk2_lt ha_eq) (by omega)
      · cases hep : inE2pp (P.verts[k + 1]'hk) (P.verts[k + 2]'hk2_lt)
        · exfalso
          have h1 := (hF_bounds (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) (by rw [hkf, hk1t]; decide)).1
          have h2 := (hE20_bounds (P.verts[k + 1]'hk) (P.verts[k + 2]'hk2_lt) hk1t hk2 hep).2
          dsimp only [F_base] at h1; omega
        · exact ⟨rfl, rfl⟩
    exact E2pp_forever P (k + 1) hk2_lt hk1t h_step1.1 h_step1.2 j hj (by omega)
  have struct_V1 : ∀ {u v : Fin n} (P : IncPath G φ u v), inV2 u = false →
      (∀ i (hi : i < P.verts.length), inV2 (P.verts[i]'hi) = false) ∨
      (∃ k, ∃ (hk : k + 1 < P.verts.length),
        (∀ i (hi : i ≤ k), inV2 (P.verts[i]'(by omega)) = false) ∧
        inV2 (P.verts[k + 1]'hk) = true ∧
        (∀ i (hi : k + 1 ≤ i ∧ i < P.verts.length), inV2 (P.verts[i]'hi.2) = true) ∧
        (∀ i (hi : k + 1 ≤ i ∧ i + 1 < P.verts.length),
          inE2pp (P.verts[i]'(by omega)) (P.verts[i + 1]'hi.2) = true)) := by
    intro u v P hu
    by_cases hall : ∀ i (hi : i < P.verts.length), inV2 (P.verts[i]'hi) = false
    · exact Or.inl hall
    · obtain ⟨k, hk, hpre, hkf⟩ := exists_first_false_from P (fun x => !inV2 x)
        (by simp [hu]) (by intro h; apply hall; intro i hi; have := h i hi; simp at this; exact this)
      have hpre' : ∀ i (hi : i ≤ k), inV2 (P.verts[i]'(by omega)) = false := fun i hi => by
        have := hpre i hi; simp at this; exact this
      have hk1_t : inV2 (P.verts[k + 1]'hk) = true := by simp at hkf; exact hkf
      right; refine ⟨k, hk, hpre', hk1_t, ?_, ?_⟩
      · intro i ⟨hi1, hi2⟩
        rcases Nat.eq_or_lt_of_le hi1 with rfl | hlt
        · exact hk1_t
        · have hprev := no_V1_after_V1_to_V2 P k hk (hpre' k (Nat.le_refl k)) hk1_t (i - 1) (by omega) (by omega)
          exact getElem_congr_idx (by omega) hi2 (by omega : i - 1 + 1 = i) ▸ hprev.2.1
      · intro i ⟨hi1, hi2⟩
        exact (no_V1_after_V1_to_V2 P k hk (hpre' k (Nat.le_refl k)) hk1_t i hi2 hi1).2.2
  have struct_V2 : ∀ {u v : Fin n} (P : IncPath G φ u v), inV2 u = true →
      (∀ i (hi : i < P.verts.length), inV2 (P.verts[i]'hi) = true) ∨
      (∃ k, ∃ (hk : k + 1 < P.verts.length),
        (∀ i (hi : i ≤ k), inV2 (P.verts[i]'(by omega)) = true) ∧
        (∀ i (hi : i < k), inE2pp (P.verts[i]'(by omega)) (P.verts[i + 1]'(by omega)) = false) ∧
        inV2 (P.verts[k + 1]'hk) = false ∧
        (k + 2 = P.verts.length ∨
         ∃ hk2 : k + 2 < P.verts.length,
           inV2 (P.verts[k + 2]'hk2) = true ∧
           P.verts[k]'(by omega) ≠ P.verts[k + 2]'hk2 ∧
           rankF (P.verts[k]'(by omega)) < rankF (P.verts[k + 2]'hk2) ∧
           (∀ i (hi : k + 2 ≤ i ∧ i < P.verts.length), inV2 (P.verts[i]'hi.2) = true) ∧
           (∀ i (hi : k + 2 ≤ i ∧ i + 1 < P.verts.length),
             inE2pp (P.verts[i]'(by omega)) (P.verts[i + 1]'hi.2) = true))) := by
    intro u v P hu
    by_cases hall : ∀ i (hi : i < P.verts.length), inV2 (P.verts[i]'hi) = true
    · exact Or.inl hall
    · obtain ⟨k, hk, hpre, hkf⟩ := exists_first_false_from P inV2 hu hall
      have h_no_pp : ∀ i (hi : i < k),
          inE2pp (P.verts[i]'(by omega)) (P.verts[i + 1]'(by omega)) = false := by
        intro i hi
        cases hep : inE2pp (P.verts[i]'(by omega)) (P.verts[i + 1]'(by omega))
        · rfl
        · exfalso
          have h1 := hE2pp_bounds (P.verts[i]'(by omega)) (P.verts[i + 1]'(by omega))
            (hpre i (by omega)) (hpre (i + 1) (by omega)) hep
          have h2 := (hF_bounds (P.verts[k]'(by omega)) (P.verts[k + 1]'hk)
            (by rw [hpre k (Nat.le_refl k), hkf]; decide)).2
          have hlt : φ.val (P.verts[i]'(by omega)) (P.verts[i + 1]'(by omega)) <
              φ.val (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) := by
            rcases Nat.eq_or_lt_of_le (by omega : i + 1 ≤ k) with heq | hlt_ik
            · have := isIncChain_get P.incChain i (by omega : i + 2 < P.verts.length)
              subst heq; exact this
            · exact isIncChain_lt P.incChain i k hk (by omega)
          omega
      right; refine ⟨k, hk, hpre, h_no_pp, hkf, ?_⟩
      by_cases hlen : k + 2 = P.verts.length
      · exact Or.inl hlen
      · have hk2 : k + 2 < P.verts.length := by omega
        right
        -- Edge `k+1 -> k+2` cannot go into `V₁` (`E₁ < F`)
        have hk2_t : inV2 (P.verts[k + 2]'hk2) = true := by
          cases h2 : inV2 (P.verts[k + 2]'hk2)
          · exfalso
            have hlt := isIncChain_get P.incChain k hk2
            have h1 := (hF_bounds (P.verts[k]'(by omega)) (P.verts[k + 1]'hk)
              (by rw [hpre k (Nat.le_refl k), hkf]; decide)).1
            have h2' := (hV1_bounds (P.verts[k + 1]'hk) (P.verts[k + 2]'hk2) hkf h2).2
            dsimp only [F_base] at h1; omega
          · rfl
        have hne_w : P.verts[k]'(by omega) ≠ P.verts[k + 2]'hk2 :=
          fun h => absurd (nodup_getElem_inj P.nodup (by omega) hk2 h) (by omega)
        have hrank_lt : rankF (P.verts[k]'(by omega)) < rankF (P.verts[k + 2]'hk2) := by
          have hlt := isIncChain_get P.incChain k hk2
          dsimp only [φ, lemma3CLabeling] at hlt
          simp only [hpre k (Nat.le_refl k), hkf, hk2_t, Bool.false_eq_true, Bool.true_eq_false,
            false_and, and_false, ↓reduceIte] at hlt
          have hlt' : (rankF (P.verts[k]'(by omega)) + rankShift) * ↑(n * n + 1) +
                edgeCode n (P.verts[k]'(by omega)) (P.verts[k + 1]'hk) <
              (rankF (P.verts[k + 2]'hk2) + rankShift) * ↑(n * n + 1) +
                edgeCode n (P.verts[k + 1]'hk) (P.verts[k + 2]'hk2) := by
            dsimp only [rankShift]; omega
          have hne_rank := hrank (P.verts[k + 1]'hk) hkf _ _ (hpre k (Nat.le_refl k)) hk2_t
            (G.symm (P.adj_at k hk)) (P.adj_at (k + 1) hk2) hne_w
          rcases Int.lt_trichotomy (rankF (P.verts[k]'(by omega))) (rankF (P.verts[k + 2]'hk2)) with
            hlt_r | heq_r | hgt_r
          · exact hlt_r
          · exact absurd heq_r hne_rank
          · have hrev := lex_int_lt hB_pos
              (edgeCode_lt_bound n (P.verts[k + 1]'hk) (P.verts[k + 2]'hk2))
              (edgeCode_nonneg n (P.verts[k]'(by omega)) (P.verts[k + 1]'hk))
              (by omega : rankF (P.verts[k + 2]'hk2) + rankShift < rankF (P.verts[k]'(by omega)) + rankShift)
            exact absurd hrev (by omega)
        refine ⟨hk2, hk2_t, hne_w, hrank_lt, ?_, ?_⟩
        · intro i ⟨hi1, hi2⟩
          rcases Nat.eq_or_lt_of_le hi1 with rfl | hlt
          · exact hk2_t
          · exact (no_V1_after_V1_to_V2 P (k + 1) hk2 hkf hk2_t (i - 1) (by omega) (by omega)).2.1 |>
              fun h => getElem_congr_idx (by omega) hi2 (by omega : i - 1 + 1 = i) ▸ h
        · intro i ⟨hi1, hi2⟩
          exact (no_V1_after_V1_to_V2 P (k + 1) hk2 hkf hk2_t i hi2 (by omega)).2.2
  -- Main uniqueness proof: `∀ u v (P₁ P₂ : IncPath G φ u v), P₁ = P₂`
  intro u v P₁ P₂
  apply IncPath.ext
  have hp1_pos : 0 < P₁.verts.length := P₁.length_pos
  have hp2_pos : 0 < P₂.verts.length := P₂.length_pos
  cases hu : inV2 u <;> cases hv : inV2 v
  · -- `u ∈ V₁`, `v ∈ V₁`: both must be all-`V₁`
    rcases struct_V1 P₁ hu with hall1 | ⟨k₁, hk₁, _, _, hall1, _⟩
    · rcases struct_V1 P₂ hu with hall2 | ⟨k₂, hk₂, _, _, hall2, _⟩
      · have hverts : P₁.verts = P₂.verts := by
          have hq := congrArg IncPath.verts (hgood₁ u v
            (P₁.toInducedShift (fun x => inV2 x = false) φ₁ (boundAbs φ₁ + 1)
              (fun hx hy hadj => hV1_val _ _ hx hy hadj) hall1)
            (P₂.toInducedShift (fun x => inV2 x = false) φ₁ (boundAbs φ₁ + 1)
              (fun hx hy hadj => hV1_val _ _ hx hy hadj) hall2))
          exact hq
        exact hverts
      · exfalso; have := hall2 (P₂.verts.length - 1) ⟨by omega, by omega⟩
        rw [P₂.get_last (by omega), hv] at this; contradiction
    · exfalso; have := hall1 (P₁.verts.length - 1) ⟨by omega, by omega⟩
      rw [P₁.get_last (by omega), hv] at this; contradiction
  · -- `u ∈ V₁`, `v ∈ V₂`: both are (1B): `u -(E₁)-> a -(F)-> w -(E₂⁺⁺)-> v`
    rcases struct_V1 P₁ hu with hall1 | ⟨k₁, hk₁, hpre1, hw1_t, hsuf1, hpp1⟩
    · exfalso; have := hall1 (P₁.verts.length - 1) (by omega); rw [P₁.get_last (by omega), hv] at this; contradiction
    rcases struct_V1 P₂ hu with hall2 | ⟨k₂, hk₂, hpre2, hw2_t, hsuf2, hpp2⟩
    · exfalso; have := hall2 (P₂.verts.length - 1) (by omega); rw [P₂.get_last (by omega), hv] at this; contradiction
    let R₁ := P₁.sliceRestrict_L3C (fun x => inV2 x = true) E2pp hsymmpp φ₂ (boundAbs φ₂ + 1 + F_HI)
      (fun hx hy hadj he => hE2pp_val _ _ hx hy hadj he) (k₁ + 1) (P₁.verts.length - 1) (by omega) (by omega)
      (fun i ⟨hi1, hi2⟩ => hsuf1 i ⟨hi1, by omega⟩) (fun i ⟨hi1, hi2⟩ => ⟨⟨hsuf1 i ⟨hi1, by omega⟩, hsuf1 (i + 1) ⟨by omega, by omega⟩, P₁.adj_at i (by omega)⟩, hpp1 i ⟨hi1, by omega⟩⟩)
    let R₂ := P₂.sliceRestrict_L3C (fun x => inV2 x = true) E2pp hsymmpp φ₂ (boundAbs φ₂ + 1 + F_HI)
      (fun hx hy hadj he => hE2pp_val _ _ hx hy hadj he) (k₂ + 1) (P₂.verts.length - 1) (by omega) (by omega)
      (fun i ⟨hi1, hi2⟩ => hsuf2 i ⟨hi1, by omega⟩) (fun i ⟨hi1, hi2⟩ => ⟨⟨hsuf2 i ⟨hi1, by omega⟩, hsuf2 (i + 1) ⟨by omega, by omega⟩, P₂.adj_at i (by omega)⟩, hpp2 i ⟨hi1, by omega⟩⟩)
    have hr1 : Reachable G2pp φ2pp (P₁.verts[k₁ + 1]'hk₁) v :=
      ⟨R₁.castEnds rfl (P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length))⟩
    have hr2 : Reachable G2pp φ2pp (P₂.verts[k₂ + 1]'hk₂) v :=
      ⟨R₂.castEnds rfl (P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length))⟩
    have hbd1 : IsBoundaryV2 G inV2 (P₁.verts[k₁ + 1]'hk₁) :=
      ⟨hw1_t, P₁.verts[k₁]'(by omega), hpre1 k₁ (Nat.le_refl k₁), G.symm (P₁.adj_at k₁ hk₁)⟩
    have hbd2 : IsBoundaryV2 G inV2 (P₂.verts[k₂ + 1]'hk₂) :=
      ⟨hw2_t, P₂.verts[k₂]'(by omega), hpre2 k₂ (Nat.le_refl k₂), G.symm (P₂.adj_at k₂ hk₂)⟩
    have hw_eq := hE1 v _ _ hv hbd1 hbd2 hr1 hr2
    have ha_eq := h_one (P₁.verts[k₁ + 1]'hk₁) hw1_t _ _
      (hpre1 k₁ (Nat.le_refl k₁)) (hpre2 k₂ (Nat.le_refl k₂))
      (G.symm (P₁.adj_at k₁ hk₁)) (hw_eq ▸ G.symm (P₂.adj_at k₂ hk₂))
    let Q₁ := P₁.sliceInducedShift (fun x => inV2 x = false) φ₁ (boundAbs φ₁ + 1)
      (fun hx hy hadj => hV1_val _ _ hx hy hadj) 0 k₁ (by omega) (by omega) (fun i ⟨_, hi⟩ => hpre1 i hi)
    let Q₂ := P₂.sliceInducedShift (fun x => inV2 x = false) φ₁ (boundAbs φ₁ + 1)
      (fun hx hy hadj => hV1_val _ _ hx hy hadj) 0 k₂ (by omega) (by omega) (fun i ⟨_, hi⟩ => hpre2 i hi)
    let Q₁' := Q₁.castEnds (P₁.get_zero (by omega)) rfl
    let Q₂' := Q₂.castEnds (P₂.get_zero (by omega)) ha_eq.symm
    have hpref : P₁.verts.take (k₁ + 1) = P₂.verts.take (k₂ + 1) := by
      have hq : Q₁'.verts = Q₂'.verts := congrArg IncPath.verts (hgood₁ u _ Q₁' Q₂')
      dsimp only [Q₁', Q₂', Q₁, Q₂, IncPath.castEnds, IncPath.sliceInducedShift_verts] at hq
      rw [Nat.sub_zero, Nat.sub_zero, List.drop_zero, List.drop_zero] at hq
      exact hq
    let R₁' := (IncPath.ofRestrictEdges φ₂ R₁).castEnds rfl (P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length))
    let R₂' := (IncPath.ofRestrictEdges φ₂ R₂).castEnds hw_eq.symm (P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length))
    have hsuf : P₁.verts.drop (k₁ + 1) = P₂.verts.drop (k₂ + 1) := by
      have hr : R₁'.verts = R₂'.verts := congrArg IncPath.verts (hgood₂ _ v R₁' R₂')
      dsimp only [R₁', R₂', R₁, R₂, IncPath.ofRestrictEdges, IncPath.mapSubgraph,
        IncPath.castEnds, IncPath.sliceRestrict_L3C_verts] at hr
      rw [List.take_of_length_le (by rw [List.length_drop]; omega),
          List.take_of_length_le (by rw [List.length_drop]; omega)] at hr
      exact hr
    rw [← List.take_append_drop (k₁ + 1) P₁.verts, ← List.take_append_drop (k₂ + 1) P₂.verts, hpref, hsuf]
  · -- `u ∈ V₂`, `v ∈ V₁`: both are (2B-end): `u -(E₂⁰)-> w -(F)-> v`
    rcases struct_V2 P₁ hu with hall1 | ⟨k₁, hk₁, hpre1, h0_1, hk1f, htail1⟩
    · exfalso; have := hall1 (P₁.verts.length - 1) (by omega); rw [P₁.get_last (by omega), hv] at this; contradiction
    rcases struct_V2 P₂ hu with hall2 | ⟨k₂, hk₂, hpre2, h0_2, hk2f, htail2⟩
    · exfalso; have := hall2 (P₂.verts.length - 1) (by omega); rw [P₂.get_last (by omega), hv] at this; contradiction
    have hlen1 : k₁ + 2 = P₁.verts.length := htail1.resolve_right fun ⟨hk2, _, _, _, hall_t, _⟩ => by
      have := hall_t (P₁.verts.length - 1) ⟨by omega, by omega⟩
      rw [P₁.get_last (by omega), hv] at this; contradiction
    have hlen2 : k₂ + 2 = P₂.verts.length := htail2.resolve_right fun ⟨hk2, _, _, _, hall_t, _⟩ => by
      have := hall_t (P₂.verts.length - 1) ⟨by omega, by omega⟩
      rw [P₂.get_last (by omega), hv] at this; contradiction
    let Q₁ := P₁.sliceRestrict_L3C (fun x => inV2 x = true) E20 hsymm0 φ₂ (boundAbs φ₂ + 1 + M₁)
      (fun hx hy hadj he => hE20_val _ _ hx hy hadj he) 0 k₁ (by omega) (by omega)
      (fun i ⟨_, hi⟩ => hpre1 i hi) (fun i ⟨_, hi⟩ => ⟨⟨hpre1 i (by omega), hpre1 (i + 1) (by omega), P₁.adj_at i (by omega)⟩, h0_1 i hi⟩)
    let Q₂ := P₂.sliceRestrict_L3C (fun x => inV2 x = true) E20 hsymm0 φ₂ (boundAbs φ₂ + 1 + M₁)
      (fun hx hy hadj he => hE20_val _ _ hx hy hadj he) 0 k₂ (by omega) (by omega)
      (fun i ⟨_, hi⟩ => hpre2 i hi) (fun i ⟨_, hi⟩ => ⟨⟨hpre2 i (by omega), hpre2 (i + 1) (by omega), P₂.adj_at i (by omega)⟩, h0_2 i hi⟩)
    have hr1 : Reachable G20 φ20 u (P₁.verts[k₁]'(by omega)) := ⟨Q₁.castEnds (P₁.get_zero (by omega)) rfl⟩
    have hr2 : Reachable G20 φ20 u (P₂.verts[k₂]'(by omega)) := ⟨Q₂.castEnds (P₂.get_zero (by omega)) rfl⟩
    have hadj1 : G.adj v (P₁.verts[k₁]'(by omega)) := by
      have h := P₁.adj_at k₁ hk₁
      rw [getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 1 = P₁.verts.length - 1), P₁.get_last (by omega)] at h
      exact G.symm h
    have hadj2 : G.adj v (P₂.verts[k₂]'(by omega)) := by
      have h := P₂.adj_at k₂ hk₂
      rw [getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 1 = P₂.verts.length - 1), P₂.get_last (by omega)] at h
      exact G.symm h
    have hw_eq := hE2 v hv u _ _ hu (hpre1 k₁ (Nat.le_refl k₁)) (hpre2 k₂ (Nat.le_refl k₂)) hadj1 hadj2 hr1 hr2
    let Q₁' := (IncPath.ofRestrictEdges φ₂ Q₁).castEnds (P₁.get_zero (by omega)) rfl
    let Q₂' := (IncPath.ofRestrictEdges φ₂ Q₂).castEnds (P₂.get_zero (by omega)) hw_eq.symm
    have hq : Q₁'.verts = Q₂'.verts := congrArg IncPath.verts (hgood₂ u _ Q₁' Q₂')
    dsimp only [Q₁', Q₂', Q₁, Q₂, IncPath.ofRestrictEdges, IncPath.mapSubgraph,
      IncPath.castEnds, IncPath.sliceRestrict_L3C_verts] at hq
    have h1 : k₁ + 1 = P₁.verts.length - 1 := by omega
    have h2 : k₂ + 1 = P₂.verts.length - 1 := by omega
    rw [Nat.sub_zero, Nat.sub_zero, List.drop_zero, List.drop_zero, h1, h2] at hq
    exact eq_of_take_eq_last_eq P₁.last_eq P₂.last_eq hq
  · -- `u ∈ V₂`, `v ∈ V₂`: each is either (2A) or (2B-cont)
    rcases struct_V2 P₁ hu with hall1 | ⟨k₁, hk₁, hpre1, h0_1, hk1f, htail1⟩ <;>
      rcases struct_V2 P₂ hu with hall2 | ⟨k₂, hk₂, hpre2, h0_2, hk2f, htail2⟩
    · -- (2A) vs (2A)
      simpa only [IncPath.toInduced_L3C_verts] using congrArg IncPath.verts (hgood₂ u v
        (P₁.toInduced_L3C inV2 inE2pp hE2pp_symm φ₁ φ₂ rankF hE2pp_gt hall1)
        (P₂.toInduced_L3C inV2 inE2pp hE2pp_symm φ₁ φ₂ rankF hE2pp_gt hall2))
    · -- (2A) vs (2B-cont): forbidden by `(E3)`!
      exfalso
      obtain ⟨hk2, hk2t, hne_w, hrank_lt, hall2_t, hpp2⟩ := htail2.resolve_left fun hlen2 => by
        have hlast := (getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 1 = P₂.verts.length - 1)).trans (P₂.get_last (by omega))
        rw [hlast, hv] at hk2f; contradiction
      let Q₁ := P₁.toInduced_L3C inV2 inE2pp hE2pp_symm φ₁ φ₂ rankF hE2pp_gt hall1
      let Q20 := P₂.sliceRestrict_L3C (fun x => inV2 x = true) E20 hsymm0 φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj he => hE20_val _ _ hx hy hadj he) 0 k₂ (by omega) (by omega)
        (fun i ⟨_, hi⟩ => hpre2 i hi) (fun i ⟨_, hi⟩ => ⟨⟨hpre2 i (by omega), hpre2 (i + 1) (by omega), P₂.adj_at i (by omega)⟩, h0_2 i hi⟩)
      let R2pp := P₂.sliceRestrict_L3C (fun x => inV2 x = true) E2pp hsymmpp φ₂ (boundAbs φ₂ + 1 + F_HI)
        (fun hx hy hadj he => hE2pp_val _ _ hx hy hadj he) (k₂ + 2) (P₂.verts.length - 1) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hall2_t i ⟨hi1, by omega⟩) (fun i ⟨hi1, hi2⟩ => ⟨⟨hall2_t i ⟨hi1, by omega⟩, hall2_t (i + 1) ⟨by omega, by omega⟩, P₂.adj_at i (by omega)⟩, hpp2 i ⟨hi1, by omega⟩⟩)
      exact hE3 (P₂.verts[k₂ + 1]'hk₂) hk2f (P₂.verts[k₂]'(by omega)) (P₂.verts[k₂ + 2]'hk2)
        (hpre2 k₂ (Nat.le_refl k₂)) hk2t (G.symm (P₂.adj_at k₂ hk₂)) (P₂.adj_at (k₂ + 1) hk2) hne_w hrank_lt
        u v hu hv ⟨Q20.castEnds (P₂.get_zero (by omega)) rfl⟩
        ⟨R2pp.castEnds rfl (P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length))⟩ ⟨Q₁⟩
    · -- (2B-cont) vs (2A): forbidden by `(E3)`!
      exfalso
      obtain ⟨hk2, hk2t, hne_w, hrank_lt, hall1_t, hpp1⟩ := htail1.resolve_left fun hlen1 => by
        have hlast := (getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 1 = P₁.verts.length - 1)).trans (P₁.get_last (by omega))
        rw [hlast, hv] at hk1f; contradiction
      let Q₂ := P₂.toInduced_L3C inV2 inE2pp hE2pp_symm φ₁ φ₂ rankF hE2pp_gt hall2
      let Q10 := P₁.sliceRestrict_L3C (fun x => inV2 x = true) E20 hsymm0 φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj he => hE20_val _ _ hx hy hadj he) 0 k₁ (by omega) (by omega)
        (fun i ⟨_, hi⟩ => hpre1 i hi) (fun i ⟨_, hi⟩ => ⟨⟨hpre1 i (by omega), hpre1 (i + 1) (by omega), P₁.adj_at i (by omega)⟩, h0_1 i hi⟩)
      let R1pp := P₁.sliceRestrict_L3C (fun x => inV2 x = true) E2pp hsymmpp φ₂ (boundAbs φ₂ + 1 + F_HI)
        (fun hx hy hadj he => hE2pp_val _ _ hx hy hadj he) (k₁ + 2) (P₁.verts.length - 1) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hall1_t i ⟨hi1, by omega⟩) (fun i ⟨hi1, hi2⟩ => ⟨⟨hall1_t i ⟨hi1, by omega⟩, hall1_t (i + 1) ⟨by omega, by omega⟩, P₁.adj_at i (by omega)⟩, hpp1 i ⟨hi1, by omega⟩⟩)
      exact hE3 (P₁.verts[k₁ + 1]'hk₁) hk1f (P₁.verts[k₁]'(by omega)) (P₁.verts[k₁ + 2]'hk2)
        (hpre1 k₁ (Nat.le_refl k₁)) hk2t (G.symm (P₁.adj_at k₁ hk₁)) (P₁.adj_at (k₁ + 1) hk2) hne_w hrank_lt
        u v hu hv ⟨Q10.castEnds (P₁.get_zero (by omega)) rfl⟩
        ⟨R1pp.castEnds rfl (P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length))⟩ ⟨Q₂⟩
    · -- (2B-cont) vs (2B-cont):
      -- E1 forces w₂ = w₂', 1-island forces a₁ = a₂, E2 forces w₁ = w₁'!
      obtain ⟨hk2_1, hk2t_1, _, _, hall1_t, hpp1⟩ := htail1.resolve_left fun hlen1 => by
        have hlast := (getElem_congr_idx (by omega) (by omega) (by omega : k₁ + 1 = P₁.verts.length - 1)).trans (P₁.get_last (by omega))
        rw [hlast, hv] at hk1f; contradiction
      obtain ⟨hk2_2, hk2t_2, _, _, hall2_t, hpp2⟩ := htail2.resolve_left fun hlen2 => by
        have hlast := (getElem_congr_idx (by omega) (by omega) (by omega : k₂ + 1 = P₂.verts.length - 1)).trans (P₂.get_last (by omega))
        rw [hlast, hv] at hk2f; contradiction
      let R₁ := P₁.sliceRestrict_L3C (fun x => inV2 x = true) E2pp hsymmpp φ₂ (boundAbs φ₂ + 1 + F_HI)
        (fun hx hy hadj he => hE2pp_val _ _ hx hy hadj he) (k₁ + 2) (P₁.verts.length - 1) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hall1_t i ⟨hi1, by omega⟩) (fun i ⟨hi1, hi2⟩ => ⟨⟨hall1_t i ⟨hi1, by omega⟩, hall1_t (i + 1) ⟨by omega, by omega⟩, P₁.adj_at i (by omega)⟩, hpp1 i ⟨hi1, by omega⟩⟩)
      let R₂ := P₂.sliceRestrict_L3C (fun x => inV2 x = true) E2pp hsymmpp φ₂ (boundAbs φ₂ + 1 + F_HI)
        (fun hx hy hadj he => hE2pp_val _ _ hx hy hadj he) (k₂ + 2) (P₂.verts.length - 1) (by omega) (by omega)
        (fun i ⟨hi1, hi2⟩ => hall2_t i ⟨hi1, by omega⟩) (fun i ⟨hi1, hi2⟩ => ⟨⟨hall2_t i ⟨hi1, by omega⟩, hall2_t (i + 1) ⟨by omega, by omega⟩, P₂.adj_at i (by omega)⟩, hpp2 i ⟨hi1, by omega⟩⟩)
      have hrpp1 : Reachable G2pp φ2pp (P₁.verts[k₁ + 2]'hk2_1) v :=
        ⟨R₁.castEnds rfl (P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length))⟩
      have hrpp2 : Reachable G2pp φ2pp (P₂.verts[k₂ + 2]'hk2_2) v :=
        ⟨R₂.castEnds rfl (P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length))⟩
      have hbd1 : IsBoundaryV2 G inV2 (P₁.verts[k₁ + 2]'hk2_1) :=
        ⟨hk2t_1, P₁.verts[k₁ + 1]'hk₁, hk1f, G.symm (P₁.adj_at (k₁ + 1) hk2_1)⟩
      have hbd2 : IsBoundaryV2 G inV2 (P₂.verts[k₂ + 2]'hk2_2) :=
        ⟨hk2t_2, P₂.verts[k₂ + 1]'hk₂, hk2f, G.symm (P₂.adj_at (k₂ + 1) hk2_2)⟩
      have hw2_eq := hE1 v _ _ hv hbd1 hbd2 hrpp1 hrpp2
      have ha_eq := h_one (P₁.verts[k₁ + 2]'hk2_1) hk2t_1 _ _ hk1f hk2f
        (G.symm (P₁.adj_at (k₁ + 1) hk2_1)) (hw2_eq ▸ G.symm (P₂.adj_at (k₂ + 1) hk2_2))
      let Q₁ := P₁.sliceRestrict_L3C (fun x => inV2 x = true) E20 hsymm0 φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj he => hE20_val _ _ hx hy hadj he) 0 k₁ (by omega) (by omega)
        (fun i ⟨_, hi⟩ => hpre1 i hi) (fun i ⟨_, hi⟩ => ⟨⟨hpre1 i (by omega), hpre1 (i + 1) (by omega), P₁.adj_at i (by omega)⟩, h0_1 i hi⟩)
      let Q₂ := P₂.sliceRestrict_L3C (fun x => inV2 x = true) E20 hsymm0 φ₂ (boundAbs φ₂ + 1 + M₁)
        (fun hx hy hadj he => hE20_val _ _ hx hy hadj he) 0 k₂ (by omega) (by omega)
        (fun i ⟨_, hi⟩ => hpre2 i hi) (fun i ⟨_, hi⟩ => ⟨⟨hpre2 i (by omega), hpre2 (i + 1) (by omega), P₂.adj_at i (by omega)⟩, h0_2 i hi⟩)
      have hr0_1 : Reachable G20 φ20 u (P₁.verts[k₁]'(by omega)) := ⟨Q₁.castEnds (P₁.get_zero (by omega)) rfl⟩
      have hr0_2 : Reachable G20 φ20 u (P₂.verts[k₂]'(by omega)) := ⟨Q₂.castEnds (P₂.get_zero (by omega)) rfl⟩
      have hw1_eq := hE2 (P₁.verts[k₁ + 1]'hk₁) hk1f u _ _ hu
        (hpre1 k₁ (Nat.le_refl k₁)) (hpre2 k₂ (Nat.le_refl k₂))
        (G.symm (P₁.adj_at k₁ hk₁)) (ha_eq ▸ G.symm (P₂.adj_at k₂ hk₂)) hr0_1 hr0_2
      let Q₁' := (IncPath.ofRestrictEdges φ₂ Q₁).castEnds (P₁.get_zero (by omega)) rfl
      let Q₂' := (IncPath.ofRestrictEdges φ₂ Q₂).castEnds (P₂.get_zero (by omega)) hw1_eq.symm
      have hpref : P₁.verts.take (k₁ + 1) = P₂.verts.take (k₂ + 1) := by
        have hq : Q₁'.verts = Q₂'.verts := congrArg IncPath.verts (hgood₂ u _ Q₁' Q₂')
        dsimp only [Q₁', Q₂', Q₁, Q₂, IncPath.ofRestrictEdges, IncPath.mapSubgraph,
          IncPath.castEnds, IncPath.sliceRestrict_L3C_verts] at hq
        rw [Nat.sub_zero, Nat.sub_zero, List.drop_zero, List.drop_zero] at hq
        exact hq
      let R₁' := (IncPath.ofRestrictEdges φ₂ R₁).castEnds rfl (P₁.get_last (by omega : P₁.verts.length - 1 < P₁.verts.length))
      let R₂' := (IncPath.ofRestrictEdges φ₂ R₂).castEnds hw2_eq.symm (P₂.get_last (by omega : P₂.verts.length - 1 < P₂.verts.length))
      have htail_eq : P₁.verts.drop (k₁ + 2) = P₂.verts.drop (k₂ + 2) := by
        have hr : R₁'.verts = R₂'.verts := congrArg IncPath.verts (hgood₂ _ v R₁' R₂')
        dsimp only [R₁', R₂', R₁, R₂, IncPath.ofRestrictEdges, IncPath.mapSubgraph,
          IncPath.castEnds, IncPath.sliceRestrict_L3C_verts] at hr
        rw [List.take_of_length_le (by rw [List.length_drop]; omega),
            List.take_of_length_le (by rw [List.length_drop]; omega)] at hr
        exact hr
      have hmid1 : P₁.verts.drop (k₁ + 1) = P₁.verts[k₁ + 1]'hk₁ :: P₁.verts.drop (k₁ + 2) :=
        list_drop_cons_getElem hk₁
      have hmid2 : P₂.verts.drop (k₂ + 1) = P₁.verts[k₁ + 1]'hk₁ :: P₂.verts.drop (k₂ + 2) := by
        have := list_drop_cons_getElem hk₂
        rw [ha_eq]; exact this
      rw [← List.take_append_drop (k₁ + 1) P₁.verts, ← List.take_append_drop (k₂ + 1) P₂.verts,
          hpref, hmid1, hmid2, htail_eq]

end Problem14
