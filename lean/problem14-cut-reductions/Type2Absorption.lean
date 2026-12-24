/-
  Type2Absorption.lean — Formalization of Theorem C (Type-2 Absorption:
  Unified BFT11 + Lemma 3) and the necessity of the V₁(H) × V₂(H) induced
  hypothesis, in Lean 4.36 (no Mathlib, standard axioms only).
-/
import GoodLabeling
import Lemma3
import Lemma3BC

namespace Problem14

/-! ## Simple Vertex Paths and BFT11 `decent` Predicates -/

/-- A simple path in `H` given as a non-empty vertex list of length `≥ 2` (`≥ 1` edge). -/
def IsSimpleVPath {n : Nat} (H : SimpleGraph n) (s : List (Fin n)) : Prop :=
  2 ≤ s.length ∧ s.Nodup ∧ IsAdjChain H s

/-- Edge label of the `i`-th edge `(s[i], s[i+1])` along vertex list `s`. -/
def pathEdgeLabel {n : Nat} {G : SimpleGraph n} (φ : EdgeLabeling G)
    (s : List (Fin n)) (i : Nat) (hi : i + 1 < s.length) : Int :=
  φ.val (s[i]'(by omega)) (s[i + 1]'hi)

/-- Edge `i` is a local minimum along linear edge sequence of `s`. -/
def PathIsLocalMin {n : Nat} {G : SimpleGraph n} (φ : EdgeLabeling G)
    (s : List (Fin n)) (i : Nat) (hi : i + 1 < s.length) : Prop :=
  (∀ h0 : 0 < i, pathEdgeLabel φ s i hi < pathEdgeLabel φ s (i - 1) (by omega)) ∧
  (∀ hlast : i + 2 < s.length, pathEdgeLabel φ s i hi < pathEdgeLabel φ s (i + 1) hlast)

/-- BFT11 `imin` with cutoff `k`: edge `i` is a local minimum on `s`, and either
    strictly interior (`0 < i` and `i + 2 < s.length`) or negative (`< k`). -/
def PathIsImin {n : Nat} {G : SimpleGraph n} (φ : EdgeLabeling G) (k : Int)
    (s : List (Fin n)) (i : Nat) (hi : i + 1 < s.length) : Prop :=
  PathIsLocalMin φ s i hi ∧ ((0 < i ∧ i + 2 < s.length) ∨ pathEdgeLabel φ s i hi < k)

/-- `s` has at least one strictly interior local minimum under `φ`. -/
def HasInteriorLocalMin {n : Nat} {G : SimpleGraph n} (φ : EdgeLabeling G)
    (s : List (Fin n)) : Prop :=
  ∃ i, ∃ hi : 0 < i ∧ i + 2 < s.length,
    pathEdgeLabel φ s i (by omega) < pathEdgeLabel φ s (i - 1) (by omega) ∧
    pathEdgeLabel φ s i (by omega) < pathEdgeLabel φ s (i + 1) hi.2

private theorem list_nodup_reverse {α : Type} {L : List α} (hn : L.Nodup) : L.reverse.Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  rw [List.length_reverse] at hi hj
  rw [List.getElem_reverse (by omega), List.getElem_reverse (by omega)] at heq
  have h_inj := nodup_getElem_inj hn (by omega : L.length - 1 - i < L.length)
    (by omega : L.length - 1 - j < L.length) heq
  omega

private theorem sub_three_add_one {m : Nat} (hm : 3 ≤ m) : m - 3 + 1 = m - 2 := by omega

private theorem nextIdx_of_lt {L i : Nat} (hi : i + 1 < L) : nextIdx L i = i + 1 := by
  dsimp [nextIdx]; simp only [hi, ↓reduceIte]

private theorem nextIdx_prevIdx {len i : Nat} (hlen : 2 ≤ len) (hi : i < len) :
    nextIdx len (prevIdx len i) = i := by
  dsimp [nextIdx, prevIdx]
  by_cases h0 : i = 0
  · subst h0; simp only [↓reduceIte, show ¬ (len - 1 + 1 < len) by omega]
  · simp only [h0, ↓reduceIte, show i - 1 + 1 < len by omega]; omega

/-- Reverse of a `SimpleCycle` preserves simplicity and adjacency. -/
def SimpleCycle.reverse {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G) : SimpleCycle G where
  verts := C.verts.reverse
  len_ge := by simp [List.length_reverse]; exact C.len_ge
  nodup := list_nodup_reverse C.nodup
  adjChain := by
    have hL : 3 ≤ C.verts.length := C.len_ge
    have hlen : C.verts.reverse.length = C.verts.length := List.length_reverse
    have hne : C.verts.reverse ≠ [] := by
      intro h; have h0 : C.verts.reverse.length = 0 := by rw [h]; rfl
      omega
    apply isAdjChain_of_get hne
    intro i hi
    have hiL : i + 1 < C.verts.length := by omega
    rw [List.getElem_reverse (by omega), List.getElem_reverse (by omega)]
    have hadj := isAdjChain_get C.adjChain (C.verts.length - 2 - i) (by omega)
    have h1 : C.verts[C.verts.length - 1 - i]'(by omega) =
        C.verts[C.verts.length - 2 - i + 1]'(by omega) := getElem_congr_idx _ _ (by omega)
    have h2 : C.verts[C.verts.length - 1 - (i + 1)]'(by omega) =
        C.verts[C.verts.length - 2 - i]'(by omega) := getElem_congr_idx _ _ (by omega)
    rw [h1, h2]
    exact G.symm hadj
  close_adj := fun _ => by
    have hL : 0 < C.verts.length := Nat.lt_of_lt_of_le (by omega) C.len_ge
    have hlen : C.verts.reverse.length = C.verts.length := List.length_reverse
    rw [List.getElem_reverse (by omega), List.getElem_reverse (by omega)]
    have h1 : C.verts[C.verts.length - 1 - (C.verts.reverse.length - 1)]'(by omega) =
        C.verts[0]'hL := getElem_congr_idx _ _ (by omega)
    have h2 : C.verts[C.verts.length - 1 - 0]'(by omega) =
        C.verts[C.verts.length - 1]'(by omega) := getElem_congr_idx _ _ (by omega)
    rw [h1, h2]
    exact G.symm (C.close_adj hL)

theorem SimpleCycle.reverse_length {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G) :
    C.reverse.verts.length = C.verts.length := List.length_reverse

/-- Index map from edge `i` of `C.reverse` to the corresponding edge of `C`. -/
private def revEdgeIdx (L i : Nat) : Nat :=
  if i + 1 < L then L - 2 - i else L - 1

private theorem revEdgeIdx_lt {L i : Nat} (hL : 3 ≤ L) (hi : i < L) :
    revEdgeIdx L i < L := by
  dsimp [revEdgeIdx]; split <;> omega

private theorem revEdgeIdx_invol {L i : Nat} (hL : 3 ≤ L) (hi : i < L) :
    revEdgeIdx L (revEdgeIdx L i) = i := by
  dsimp [revEdgeIdx]
  by_cases h : i + 1 < L
  · simp only [h, ↓reduceIte]
    have h2 : L - 2 - i + 1 < L := by omega
    simp only [h2, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]
    have h2 : ¬ (L - 1 + 1 < L) := by omega
    simp only [h2, ↓reduceIte]; omega

private theorem revEdgeIdx_next {L i : Nat} (hL : 3 ≤ L) (hi : i < L) :
    revEdgeIdx L (nextIdx L i) = prevIdx L (revEdgeIdx L i) := by
  dsimp [revEdgeIdx, nextIdx, prevIdx]
  by_cases h0 : i = 0
  · subst h0
    have h1 : 0 + 1 < L := by omega
    have h2 : 1 + 1 < L := by omega
    simp only [h1, h2, ↓reduceIte]
    have hne : L - 2 - 0 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]; omega
  · by_cases hm : i + 1 < L
    · have hm' : i + 1 < L := hm
      simp only [hm', ↓reduceIte]
      by_cases hm2 : i + 1 + 1 < L
      · simp only [hm2, ↓reduceIte]
        have hne : L - 2 - i ≠ 0 := by omega
        simp only [hne, ↓reduceIte]; omega
      · simp only [hm2, ↓reduceIte]
        have heq : L - 2 - i = 0 := by omega
        simp only [heq, ↓reduceIte]
    · have hm' : ¬ (i + 1 < L) := hm
      simp only [hm', ↓reduceIte]
      have h1 : 0 + 1 < L := by omega
      simp only [h1, ↓reduceIte]
      have hne : L - 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]; omega

private theorem revEdgeIdx_prev {L i : Nat} (hL : 3 ≤ L) (hi : i < L) :
    revEdgeIdx L (prevIdx L i) = nextIdx L (revEdgeIdx L i) := by
  dsimp [revEdgeIdx, nextIdx, prevIdx]
  by_cases h0 : i = 0
  · subst h0
    simp only [↓reduceIte, show ¬ (L - 1 + 1 < L) by omega, show 0 + 1 < L by omega]
    have hne : L - 2 - 0 + 1 < L := by omega
    simp only [hne, ↓reduceIte]; omega
  · simp only [h0, ↓reduceIte, show i - 1 + 1 < L by omega]
    by_cases hm : i + 1 < L
    · simp only [hm, ↓reduceIte, show L - 2 - i + 1 < L by omega]; omega
    · simp only [hm, ↓reduceIte]
      have heq : i = L - 1 := by omega
      subst heq
      have h1 : (L - 1) - 1 + 1 < L := by omega
      have h2 : ¬ (L - 1 + 1 < L) := by omega
      simp only [h2, ↓reduceIte]; omega

theorem SimpleCycle.reverse_edgeLabel {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G)
    (φ : EdgeLabeling G) (i : Nat) (hi : i < C.reverse.verts.length) :
    C.reverse.edgeLabel φ i hi =
      C.edgeLabel φ (revEdgeIdx C.verts.length i)
        (revEdgeIdx_lt C.len_ge (by rw [C.reverse_length] at hi; exact hi)) := by
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hlen : C.reverse.verts.length = C.verts.length := C.reverse_length
  have hiL : i < C.verts.length := by omega
  have hget : ∀ k (hk : k < C.reverse.verts.length),
      C.reverse.verts[k]'hk = C.verts[C.verts.length - 1 - k]'(by omega) := fun k hk => by
    change C.verts.reverse[k]'(by rw [List.length_reverse, ← hlen]; exact hk) = _
    rw [List.getElem_reverse]
  dsimp [SimpleCycle.edgeLabel, revEdgeIdx, nextIdx]
  by_cases hm : i + 1 < C.verts.length
  · have hm' : i + 1 < C.reverse.verts.length := by omega
    simp only [hm', hm, ↓reduceIte]
    rw [hget i hi, hget (i + 1) hm']
    rw [φ.symm]
    have hlt2 : C.verts.length - 2 - i + 1 < C.verts.length := by omega
    simp only [hlt2, ↓reduceIte]
    have e1 : C.verts[C.verts.length - 1 - (i + 1)]'(by omega) = C.verts[C.verts.length - 2 - i]'(by omega) :=
      getElem_congr_idx _ _ (by omega)
    have e2 : C.verts[C.verts.length - 1 - i]'(by omega) = C.verts[C.verts.length - 2 - i + 1]'(by omega) :=
      getElem_congr_idx _ _ (by omega)
    rw [e1, e2]
  · have hm' : ¬ (i + 1 < C.reverse.verts.length) := by omega
    simp only [hm', hm, ↓reduceIte]
    rw [hget i hi, hget 0 (by omega)]
    rw [φ.symm]
    have hnlt : ¬ (C.verts.length - 1 + 1 < C.verts.length) := by omega
    simp only [hnlt, ↓reduceIte]
    have e1 : C.verts[C.verts.length - 1 - 0]'(by omega) = C.verts[C.verts.length - 1]'(by omega) :=
      getElem_congr_idx _ _ (by omega)
    have e2 : C.verts[C.verts.length - 1 - i]'(by omega) = C.verts[0]'(by omega) :=
      getElem_congr_idx _ _ (by omega)
    rw [e1, e2]

theorem SimpleCycle.reverse_isLocalMin {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G)
    (φ : EdgeLabeling G) (i : Nat) (hi : i < C.reverse.verts.length) :
    C.reverse.IsLocalMin φ i hi ↔
      C.IsLocalMin φ (revEdgeIdx C.verts.length i)
        (revEdgeIdx_lt C.len_ge (by rw [C.reverse_length] at hi; exact hi)) := by
  have hlen := C.reverse_length
  have hL := C.len_ge
  have hi' : i < C.verts.length := by omega
  have hpos : 0 < C.verts.length := by omega
  have hr_lt := revEdgeIdx_lt hL hi'
  dsimp [SimpleCycle.IsLocalMin]
  have he0 := C.reverse_edgeLabel φ i hi
  have hep := (C.reverse_edgeLabel φ (prevIdx C.reverse.verts.length i) (prevIdx_lt (by omega) hi)).trans
    (C.edgeLabel_congr φ _ (nextIdx_lt hpos) (by simp only [hlen]; exact revEdgeIdx_prev hL hi'))
  have hen := (C.reverse_edgeLabel φ (nextIdx C.reverse.verts.length i) (nextIdx_lt (by omega))).trans
    (C.edgeLabel_congr φ _ (prevIdx_lt hpos hr_lt) (by simp only [hlen]; exact revEdgeIdx_next hL hi'))
  rw [he0, hep, hen]
  exact and_comm

private theorem cycle_edgeLabel_eq_of_next {n : Nat} {G : SimpleGraph n}
    (C : SimpleCycle G) (φ : EdgeLabeling G) {i j : Nat}
    (hi : i < C.verts.length) (hj : j < C.verts.length)
    (hnx : nextIdx C.verts.length i = j) :
    C.edgeLabel φ i hi = φ.val (C.verts[i]'hi) (C.verts[j]'hj) := by
  dsimp [SimpleCycle.edgeLabel]
  exact congrArg (φ.val (C.verts[i]'hi)) (getElem_congr_idx (nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge)) hj hnx)

/-- A `SimpleCycle` has at least two distinct local minima under `φ`. -/
def HasTwoLocalMin {n : Nat} {G : SimpleGraph n} (C : SimpleCycle G) (φ : EdgeLabeling G) : Prop :=
  ∃ i, ∃ j, ∃ hi : i < C.verts.length, ∃ hj : j < C.verts.length,
    i ≠ j ∧ C.IsLocalMin φ i hi ∧ C.IsLocalMin φ j hj

private theorem mod_add_sub_self (r i L : Nat) (_hL : 0 < L) (hr : r < L) (hi : i < L) :
    (r + i) % L = if r + i < L then r + i else r + i - L := by
  by_cases hlt : r + i < L
  · simp only [hlt, ↓reduceIte]; exact Nat.mod_eq_of_lt hlt
  · simp only [hlt, ↓reduceIte]
    have hadd : r + i = L + (r + i - L) := by omega
    have hlhs : (r + i) % L = (r + i - L) % L := by
      calc (r + i) % L = (L + (r + i - L)) % L := congrArg (· % L) hadd
        _ = (r + i - L) % L := Nat.add_mod_left _ _
    rw [hlhs]
    exact Nat.mod_eq_of_lt (by omega)

theorem hasTwoLocalMin_of_rotate {n : Nat} {G : SimpleGraph n} {C : SimpleCycle G}
    {φ : EdgeLabeling G} (r : Nat) (hr : r < C.verts.length)
    (htwo : HasTwoLocalMin (C.rotate r hr) φ) : HasTwoLocalMin C φ := by
  obtain ⟨i, j, hi, hj, hne, hmi, hmj⟩ := htwo
  have hlen := C.rotate_length r hr
  have hpos : 0 < C.verts.length := Nat.lt_of_lt_of_le (by omega) C.len_ge
  refine ⟨(r + i) % C.verts.length, (r + j) % C.verts.length,
    Nat.mod_lt _ hpos, Nat.mod_lt _ hpos, ?_,
    (C.rotate_isLocalMin φ r hr i hi).mp hmi,
    (C.rotate_isLocalMin φ r hr j hj).mp hmj⟩
  intro hmod
  have hiL : i < C.verts.length := by rw [← hlen]; exact hi
  have hjL : j < C.verts.length := by rw [← hlen]; exact hj
  have h1 := mod_add_sub_self r i C.verts.length hpos hr hiL
  have h2 := mod_add_sub_self r j C.verts.length hpos hr hjL
  rw [h1, h2] at hmod
  split at hmod <;> split at hmod <;> omega

theorem hasTwoLocalMin_of_reverse {n : Nat} {G : SimpleGraph n} {C : SimpleCycle G}
    {φ : EdgeLabeling G} (htwo : HasTwoLocalMin C.reverse φ) : HasTwoLocalMin C φ := by
  obtain ⟨i, j, hi, hj, hne, hmi, hmj⟩ := htwo
  have hlen := C.reverse_length
  refine ⟨revEdgeIdx C.verts.length i, revEdgeIdx C.verts.length j,
    revEdgeIdx_lt C.len_ge (by omega), revEdgeIdx_lt C.len_ge (by omega), ?_,
    (C.reverse_isLocalMin φ i hi).mp hmi,
    (C.reverse_isLocalMin φ j hj).mp hmj⟩
  intro heq
  have h := congrArg (revEdgeIdx C.verts.length) heq
  rw [revEdgeIdx_invol C.len_ge (by omega), revEdgeIdx_invol C.len_ge (by omega)] at h
  exact hne h

/-- **BFT11 Decent Edge-Labeling** of a typed subgraph `(H, inH, vtype)` with cutoff `k`. -/
structure IsDecent {n : Nat} (H : SimpleGraph n) (inH : Fin n → Bool)
    (vtype : Fin n → Fin 3) (φH : EdgeLabeling H) (k : Int) : Prop where
  no_t2_t2 : ∀ u v, inH u = true → inH v = true → vtype u = 2 → vtype v = 2 → ¬ H.adj u v
  no_t2_t2_dist2 : ∀ u x v, inH u = true → inH x = true → inH v = true →
    vtype u = 2 → vtype v = 2 → H.adj u x → H.adj x v → u = v
  no_t1_t2 : ∀ u v, inH u = true → inH v = true → vtype u = 1 → vtype v = 2 → ¬ H.adj u v
  decent_22 : ∀ s (hs : IsSimpleVPath H s) (hne : s ≠ []),
    4 ≤ s.length →
    inH (s.head hne) = true → inH (s.getLast hne) = true →
    vtype (s.head hne) = 2 → vtype (s.getLast hne) = 2 →
    (∀ i (hi : 0 < i ∧ i + 1 < s.length), inH (s[i]'(by omega)) = true ∧ vtype (s[i]'(by omega)) ≠ 2) →
    (∃ i, ∃ j, ∃ hi : i + 1 < s.length, ∃ hj : j + 1 < s.length,
      i ≠ j ∧ PathIsImin φH k s i hi ∧ PathIsImin φH k s j hj) ∨
    (∃ j₁, ∃ i, ∃ j₂, ∃ hj₁ : j₁ + 1 < s.length, ∃ hi : i + 1 < s.length, ∃ hj₂ : j₂ + 1 < s.length,
      j₁ < i ∧ i < j₂ ∧ k ≤ pathEdgeLabel φH s j₁ hj₁ ∧ k ≤ pathEdgeLabel φH s j₂ hj₂ ∧
      PathIsImin φH k s i hi)
  decent_12 : ∀ s (hs : IsSimpleVPath H s) (hne : s ≠ []),
    3 ≤ s.length →
    inH (s.head hne) = true → inH (s.getLast hne) = true →
    vtype (s.head hne) = 1 → vtype (s.getLast hne) = 2 →
    (∀ i (hi : 0 < i ∧ i + 1 < s.length), inH (s[i]'(by omega)) = true ∧ vtype (s[i]'(by omega)) = 0) →
    ∃ i, ∃ hi : i + 1 < s.length, 0 < i ∧ PathIsImin φH k s i hi

/-- **Swell Conditions (without BFT11 `swell (c)`)** plus the audited induced hypothesis
    on `(V₀(H) ∪ V₁(H)) × V(H)` (in particular `V₁(H) × V₂(H)`). -/
structure IsSwellWithoutC {n : Nat} (G H : SimpleGraph n) (inH : Fin n → Bool)
    (vtype : Fin n → Fin 3) : Prop where
  h_sub : ∀ u v, H.adj u v → inH u = true ∧ inH v = true ∧ G.adj u v
  h_induced_V01 : ∀ u v, inH u = true → inH v = true →
    (vtype u ≠ 2 ∨ vtype v ≠ 2) → G.adj u v → H.adj u v
  t0_no_ext : ∀ v a, inH v = true → vtype v = 0 → inH a = false → ¬ G.adj a v
  t1_le1_ext : ∀ v a₁ a₂, inH v = true → vtype v = 1 →
    inH a₁ = false → inH a₂ = false → G.adj a₁ v → G.adj a₂ v → a₁ = a₂

/-- **Type-2 Absorption (Lemma 3 Block Condition)**: every simple path in `H` between
    two distinct type-1 neighbors `w₁ ≠ w₂` of the same external vertex `a ∉ V(H)`
    has at least one strictly interior local minimum under `φH`. -/
def HasBlockInteriorMin {n : Nat} (G H : SimpleGraph n) (inH : Fin n → Bool)
    (vtype : Fin n → Fin 3) (φH : EdgeLabeling H) : Prop :=
  ∀ a w₁ w₂ s (_hs : IsSimpleVPath H s) (hne : s ≠ []),
    inH a = false → inH w₁ = true → inH w₂ = true →
    vtype w₁ = 1 → vtype w₂ = 1 → w₁ ≠ w₂ →
    G.adj a w₁ → G.adj a w₂ →
    s.head hne = w₁ → s.getLast hne = w₂ →
    HasInteriorLocalMin φH s

/-! ## Helper Lemmas on `IsSimpleVPath` and `IsDecent` -/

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

/-- In `decent_22`, the `a1_ok` disjunct implies either two `PathIsImin`s or
    both endpoint edges lie in `H⁺` (`≥ k`). -/
private theorem decent22_ends_or_two {n : Nat} {H : SimpleGraph n} {inH : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int}
    (hdec : IsDecent H inH vtype φH k)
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
    · -- Minimum on `[0 .. j₁ - 1]` gives a second `PathIsImin` `m < j₁ < i` (`0 < j₁` because `he0` vs `hk1`)
      have hj1_pos : 0 < j₁ := by
        rcases Nat.eq_zero_or_pos j₁ with hj0 | hpos
        · exfalso
          have heq : pathEdgeLabel φH s j₁ hj₁ = pathEdgeLabel φH s 0 (by omega) := by
            dsimp [pathEdgeLabel]
            have e1 : s[j₁]'(by omega) = s[0]'(by omega) := getElem_congr_idx _ _ hj0
            have e2 : s[j₁ + 1]'hj₁ = s[0 + 1]'(by omega) := getElem_congr_idx _ _ (by omega)
            rw [e1, e2]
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
              have e1 : s[m + 1]'(by omega) = s[j₁]'(by omega) := getElem_congr_idx _ _ hm_eq
              have e2 : s[m + 1 + 1]'hmlast = s[j₁ + 1]'hj₁ := getElem_congr_idx _ _ (by omega)
              rw [e1, e2]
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
      · -- Minimum on `[j₂ + 1 .. s.length - 2]` gives a second `PathIsImin` `m > j₂ > i`
        have hj2_lt : j₂ + 1 ≤ s.length - 2 := by
          rcases Nat.lt_or_ge j₂ (s.length - 2) with hlt | hge
          · exact hlt
          · exfalso
            have hj2_eq : j₂ = s.length - 2 := by omega
            have heq : pathEdgeLabel φH s j₂ hj₂ = pathEdgeLabel φH s (s.length - 2) (by omega) := by
              dsimp [pathEdgeLabel]
              have e1 : s[j₂]'(by omega) = s[s.length - 2]'(by omega) := getElem_congr_idx _ _ hj2_eq
              have e2 : s[j₂ + 1]'hj₂ = s[s.length - 2 + 1]'(by omega) := getElem_congr_idx _ _ (by omega)
              rw [e1, e2]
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
    (hH : ∀ i (_hi1 : a ≤ i) (hi2 : i < b), H.adj (C.verts[i]'(by omega)) (C.verts[i + 1]'(by omega))) :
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
  have ha1 : a + (j + 1) = (a + j) + 1 := by omega
  have ha_lt : a + j < b := by omega
  have h1 : C.verts[a + (j + 1)]'(by omega) =
      C.verts[(a + j) + 1]'(by omega) := getElem_congr_idx _ _ ha1
  rw [h1]
  exact hH (a + j) (by omega) ha_lt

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

/-- Reverse version of `decent_12`: if `s` goes from `V₂` (`head`) to `V₁` (`getLast`) with
    `V₀` interior, then `s` has a `PathIsImin` at index `< s.length - 2` (NOT touching `V₁`). -/
private theorem decent12_rev {n : Nat} {H : SimpleGraph n} {inH : Fin n → Bool}
    {vtype : Fin n → Fin 3} {φH : EdgeLabeling H} {k : Int}
    (hdec : IsDecent H inH vtype φH k)
    {s : List (Fin n)} (hs : IsSimpleVPath H s) (hne : s ≠ []) (hlen : 3 ≤ s.length)
    (hhu : inH (s.head hne) = true) (hhv : inH (s.getLast hne) = true)
    (htu : vtype (s.head hne) = 2) (htv : vtype (s.getLast hne) = 1)
    (hint : ∀ i (hi : 0 < i ∧ i + 1 < s.length), inH (s[i]'(by omega)) = true ∧ vtype (s[i]'(by omega)) = 0) :
    ∃ i, ∃ hi : i + 1 < s.length, i + 2 < s.length ∧ PathIsImin φH k s i hi := by
  have hs_rev := revSimpleVPath hs
  have hlen_rev : s.reverse.length = s.length := List.length_reverse
  have hne_rev : s.reverse ≠ [] := by
    intro h0; rw [h0] at hlen_rev; simp at hlen_rev; omega
  have hhead_rev : s.reverse.head hne_rev = s.getLast hne := List.head_reverse hne_rev
  have hlast_rev : s.reverse.getLast hne_rev = s.head hne := List.getLast_reverse hne_rev
  have hint_rev : ∀ j (hj : 0 < j ∧ j + 1 < s.reverse.length),
      inH (s.reverse[j]'(by omega)) = true ∧ vtype (s.reverse[j]'(by omega)) = 0 := by
    intro j hj
    rw [List.getElem_reverse (by omega)]
    exact hint (s.length - 1 - j) (by rw [hlen_rev] at hj; omega)
  obtain ⟨j, hj, hj_pos, hloc_j, hk_j⟩ :=
    hdec.decent_12 s.reverse hs_rev hne_rev (by omega)
      (by rw [hhead_rev]; exact hhv) (by rw [hlast_rev]; exact hhu)
      (by rw [hhead_rev]; exact htv) (by rw [hlast_rev]; exact htu) hint_rev
  let i := s.length - 2 - j
  have hi : i + 1 < s.length := by rw [hlen_rev] at hj; omega
  have hi_nlast : i + 2 < s.length := by rw [hlen_rev] at hj; omega
  refine ⟨i, hi, hi_nlast, ?_, ?_⟩
  · constructor
    · intro h0
      have hj_next : j + 2 < s.reverse.length := by omega
      have hcmp := hloc_j.2 hj_next
      rw [pathEdgeLabel_reverse φH hs j hj, pathEdgeLabel_reverse φH hs (j + 1) hj_next] at hcmp
      have heq1 : pathEdgeLabel φH s i hi = pathEdgeLabel φH s (s.length - 2 - j) (by omega) := rfl
      have heq2 : pathEdgeLabel φH s (i - 1) (by omega) =
          pathEdgeLabel φH s (s.length - 2 - (j + 1)) (by omega) := by
        dsimp [pathEdgeLabel]
        have he1 : s[i - 1]'(by omega) = s[s.length - 2 - (j + 1)]'(by omega) :=
          getElem_congr_idx _ _ (by omega)
        have he2 : s[i - 1 + 1]'(by omega) = s[s.length - 2 - (j + 1) + 1]'(by omega) :=
          getElem_congr_idx _ _ (by omega)
        rw [he1, he2]
      rw [heq1, heq2]; exact hcmp
    · intro hlast
      have hcmp := hloc_j.1 hj_pos
      rw [pathEdgeLabel_reverse φH hs j hj, pathEdgeLabel_reverse φH hs (j - 1) (by omega)] at hcmp
      have heq1 : pathEdgeLabel φH s i hi = pathEdgeLabel φH s (s.length - 2 - j) (by omega) := rfl
      have heq2 : pathEdgeLabel φH s (i + 1) hlast =
          pathEdgeLabel φH s (s.length - 2 - (j - 1)) (by omega) := by
        dsimp [pathEdgeLabel]
        have he1 : s[i + 1]'(by omega) = s[s.length - 2 - (j - 1)]'(by omega) :=
          getElem_congr_idx _ _ (by omega)
        have he2 : s[i + 1 + 1]'(by omega) = s[s.length - 2 - (j - 1) + 1]'(by omega) :=
          getElem_congr_idx _ _ (by omega)
        rw [he1, he2]
      rw [heq1, heq2]; exact hcmp
  · rcases hk_j with ⟨h1, h2⟩ | hlt
    · exact Or.inl ⟨by rw [hlen_rev] at h2; omega, hi_nlast⟩
    · rw [pathEdgeLabel_reverse φH hs j hj] at hlt
      exact Or.inr hlt

/-! ## The 4-Band Combined Labeling `F₁ < H⁻ < E(G₁) < H⁺` -/

/-- Membership in `G₁ = G - (V₀ ∪ V₁)`, i.e., vertices outside `H` or of type `2` in `H`. -/
def inG1 (inH : Fin n → Bool) (vtype : Fin n → Fin 3) (x : Fin n) : Bool :=
  !inH x || decide (vtype x = 2)

/-- Membership in the cut `F₁ = E(V \ V(H), V₁(H))`. -/
def isF1Edge (inH : Fin n → Bool) (vtype : Fin n → Fin 3) (u v : Fin n) : Bool :=
  (!inH u && inH v && decide (vtype v = 1)) || (!inH v && inH u && decide (vtype u = 1))

private theorem isF1Edge_symm {n : Nat} (inH : Fin n → Bool) (vtype : Fin n → Fin 3) (u v : Fin n) :
    isF1Edge inH vtype u v = isF1Edge inH vtype v u := by
  dsimp [isF1Edge]; exact Bool.or_comm _ _

/-- The 4-band labeling `F₁ < H⁻ < E(G₁) < H⁺` of `G`:
    - `F₁ ⊂ [-(n²+1), -1]`
    - `H⁻ ⊂ [1, M_H]` (with `< k + boundAbs φH + 1`)
    - `E(G₁) ⊂ [M_H + 1, M_H + M₁]`
    - `H⁺ ⊂ [M_H + M₁ + 1, 2 * M_H + M₁]`. -/
def type2Labeling {n : Nat} (G H : SimpleGraph n) (inH : Fin n → Bool) (vtype : Fin n → Fin 3)
    (hswell : IsSwellWithoutC G H inH vtype)
    (h_no_t2_t2 : ∀ u v, inH u = true → inH v = true → vtype u = 2 → vtype v = 2 → ¬ H.adj u v)
    (φ₁ : EdgeLabeling (G.induced (fun v => inG1 inH vtype v = true)))
    (φH : EdgeLabeling H) (k : Int) : EdgeLabeling G :=
  let M_H := 2 * boundAbs φH + 1
  let M₁ := 2 * boundAbs φ₁ + 1
  { val := fun u v =>
      if isF1Edge inH vtype u v = true then edgeCode n u v - ↑(n * n + 1)
      else if inG1 inH vtype u = true ∧ inG1 inH vtype v = true then φ₁.normalize.val u v + M_H
      else if φH.val u v < k then φH.normalize.val u v
      else φH.normalize.val u v + (M_H + M₁)
    symm := fun u v => by
      dsimp
      rw [isF1Edge_symm inH vtype u v]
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
      -- Every `G.adj a b` falls into one of the three mutually exclusive bands: `isF1`, `G₁`, or `H`.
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
          · refine Or.inl ?_
            simp [isF1Edge, ha, hb, h1]
          · have h2 : vtype b = 2 := by
              apply Fin.ext; dsimp
              have hval0 : (vtype b).val ≠ 0 := fun h => hne0 (Fin.ext h)
              have hval1 : (vtype b).val ≠ 1 := fun h => h1 (Fin.ext h)
              omega
            exact Or.inr (Or.inl ⟨by simp [inG1, ha], by simp [inG1, hb, h2]⟩)
        · have hne0 : vtype a ≠ 0 := fun h0 => hswell.t0_no_ext a b ha h0 hb (G.symm hab)
          have hfin : (vtype a).val < 3 := (vtype a).isLt
          by_cases h1 : vtype a = 1
          · refine Or.inl ?_
            simp [isF1Edge, ha, hb, h1]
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
        exact edgeCode_inj n (by omega)
      · simp only [hf_uv, ↓reduceIte, hg_x, hg_y, and_self] at heq
        have hf_xy' : ¬ (isF1Edge inH vtype x y = true) := fun h => excl_F_G1 h ⟨hg_x, hg_y⟩
        simp only [hf_xy', Bool.false_eq_true, ↓reduceIte] at heq
        dsimp only [M_H] at heq; omega
      · have hf_xy' : ¬ (isF1Edge inH vtype x y = true) := fun h => excl_F_H h hh_xy
        have hg_xy' : ¬ (inG1 inH vtype x = true ∧ inG1 inH vtype y = true) :=
          fun h => excl_G1_H h.1 h.2 hh_xy
        simp only [hf_uv, hf_xy', hg_xy', Bool.false_eq_true, ↓reduceIte] at heq
        split at heq <;> omega
      · have hf_uv' : ¬ (isF1Edge inH vtype u v = true) := fun h => excl_F_G1 h ⟨hg_u, hg_v⟩
        simp only [hf_uv', hf_xy, hg_u, hg_v, and_self, Bool.false_eq_true, ↓reduceIte] at heq
        dsimp only [M_H] at heq; omega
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
        split at heq <;> omega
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
        · simp only [hk_uv, hk_xy, ↓reduceIte] at heq
          dsimp only [M_H, M₁] at heq; omega
        · simp only [hk_uv, hk_xy, ↓reduceIte] at heq
          dsimp only [M_H, M₁] at heq; omega
        · simp only [hk_uv, hk_xy, ↓reduceIte] at heq
          exact φH.normalize.adj_inj hh_uv hh_xy (by omega) }

/-! ## Theorem C — Type-2 Absorption (Unified BFT11 + Lemma 3) -/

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

private theorem type2_arc_helpers {n : Nat} (G H : SimpleGraph n) (inH : Fin n → Bool)
    (vtype : Fin n → Fin 3)
    (hswell : IsSwellWithoutC G H inH vtype)
    (φH : EdgeLabeling H) (k : Int)
    (hdec : IsDecent H inH vtype φH k)
    (φ : EdgeLabeling G) (M_H M₁ : Int)
    (classify : ∀ {a b : Fin n}, G.adj a b →
      isF1Edge inH vtype a b = true ∨
      (inG1 inH vtype a = true ∧ inG1 inH vtype b = true) ∨ H.adj a b)
    (hG1_bounds : ∀ u v, inG1 inH vtype u = true → inG1 inH vtype v = true →
      M_H + 1 ≤ φ.val u v ∧ φ.val u v ≤ M_H + M₁)
    (hHm_bounds : ∀ u v, H.adj u v → φH.val u v < k → 1 ≤ φ.val u v ∧ φ.val u v ≤ M_H)
    (hHp_bounds : ∀ u v, H.adj u v → ¬ (φH.val u v < k) → M_H + M₁ + 1 ≤ φ.val u v)
    (hH_order : ∀ u v x y, H.adj u v → H.adj x y → (φH.val u v < φH.val x y ↔ φ.val u v < φ.val x y)) :
    (∀ {C : SimpleCycle G} (i : Nat) (hi : i < C.verts.length),
      ¬ (isF1Edge inH vtype (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true) →
      ¬ H.adj (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) →
      inG1 inH vtype (C.verts[i]'hi) = true ∧
      inG1 inH vtype (C.verts[nextIdx C.verts.length i]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true) ∧
    (∀ (C : SimpleCycle G) (s b : Nat) (_hs_pos : 0 < s) (hsb : s < b) (hb : b < C.verts.length),
      (∀ t, s ≤ t → ∀ ht2 : t < b, H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega))) →
      φH.val (C.verts[s]'(by omega)) (C.verts[s + 1]'(by omega)) < k →
      (∀ (hs : s < C.verts.length) (hsm : s - 1 < C.verts.length), C.edgeLabel φ s hs < C.edgeLabel φ (s - 1) hsm) →
      (inG1 inH vtype (C.verts[b]'(by omega)) = true ∧
       inG1 inH vtype (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true) →
      ∃ r, ∃ hr : r < C.verts.length, s ≤ r ∧ r < b ∧ C.IsLocalMin φ r hr) ∧
    (∀ (C : SimpleCycle G) (b : Nat) (hb1 : 1 ≤ b) (hb : b < C.verts.length),
      inH (C.verts[0]'(by omega)) = true → vtype (C.verts[0]'(by omega)) = 1 →
      (∀ t (ht : t < b), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega))) →
      (inG1 inH vtype (C.verts[b]'hb) = true ∧
       inG1 inH vtype (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true) →
      ∃ r, ∃ hr : r < C.verts.length, 0 < r ∧ r < b ∧ C.IsLocalMin φ r hr) ∧
    (∀ (C : SimpleCycle G) (b : Nat) (hb1 : 1 ≤ b) (hb : b < C.verts.length),
      (inG1 inH vtype (C.verts[C.verts.length - 1]'(by omega)) = true ∧
       inG1 inH vtype (C.verts[0]'(by omega)) = true) →
      (∀ t (ht : t < b), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega))) →
      (inG1 inH vtype (C.verts[b]'hb) = true ∧
       inG1 inH vtype (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true) →
      (∃ t₁, ∃ _ht1_ge : 3 ≤ t₁, ∃ _ht1_le : t₁ ≤ b,
        (∀ j (_hj1 : 0 < j) (hj2 : j < t₁), vtype (C.verts[j]'(by omega)) ≠ 2) ∧
        inH (C.verts[t₁]'(by omega)) = true ∧ vtype (C.verts[t₁]'(by omega)) = 2 ∧
        (∃ r, ∃ hr : r < C.verts.length, r + 1 < t₁ ∧ C.IsLocalMin φ r hr) ∧
        ((t₁ = b ∧ ∀ j (_hjb : b ≤ j) (hjL : j < C.verts.length),
            inG1 inH vtype (C.verts[j]'(by omega)) = true ∧
            inG1 inH vtype (C.verts[nextIdx C.verts.length j]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true) →
          HasTwoLocalMin C φ))) := by
  have edge_isG1_of_not_F1 : ∀ {C : SimpleCycle G} (i : Nat) (hi : i < C.verts.length)
      (hnotF : ¬ (isF1Edge inH vtype (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true))
      (hnotH : ¬ H.adj (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge)))),
      inG1 inH vtype (C.verts[i]'hi) = true ∧
      inG1 inH vtype (C.verts[nextIdx C.verts.length i]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true := by
    intro C i hi hnotF hnotH
    rcases classify (C.edge_adj i hi) with hf | hg | hh
    · exact absurd hf hnotF
    · exact hg
    · exact absurd hh hnotH
  -- Strong helper: descending from an `H⁻` edge `s` (`0 < s`) through `E(H)` into `edge b ∈ E(G₁)` yields a `C.IsLocalMin φ` in `[s .. b - 1]`.
  have min_in_H_to_G1 : ∀ (C : SimpleCycle G) (s b : Nat) (hs : 0 < s) (hsb : s < b)
      (hb : b < C.verts.length)
      (hH : ∀ t (ht1 : s ≤ t) (ht2 : t < b), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega)))
      (hs_neg : φH.val (C.verts[s]'(by omega)) (C.verts[s + 1]'(by omega)) < k)
      (hs_lt : C.edgeLabel φ s (by omega) < C.edgeLabel φ (s - 1) (by omega))
      (hb_G1 : inG1 inH vtype (C.verts[b]'hb) = true ∧
               inG1 inH vtype (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true),
      ∃ r, ∃ hr : r < C.verts.length, s ≤ r ∧ r < b ∧ C.IsLocalMin φ r hr := by
    intro C s b hs hsb hb hH hs_neg hs_lt hb_G1
    let f : Nat → Int := fun t => if ht : t < C.verts.length then C.edgeLabel φ t ht else 0
    obtain ⟨r, hsr, hrb, hr_min⟩ := exists_min_on_range f s (b - 1) (by omega)
    have hr : r < C.verts.length := by omega
    have hL : 3 ≤ C.verts.length := C.len_ge
    have hf_r : f r = C.edgeLabel φ r hr := by simp [f, hr]
    have hf_s : f s = C.edgeLabel φ s (by omega) := by
      have hs' : s < C.verts.length := by omega
      simp [f, hs']
    have hr_le_s : C.edgeLabel φ r hr ≤ C.edgeLabel φ s (by omega) := by
      rw [← hf_r, ← hf_s]; exact hr_min s (Nat.le_refl _) (by omega)
    have hnx_r : nextIdx C.verts.length r = r + 1 := by
      dsimp [nextIdx]; simp only [show r + 1 < C.verts.length by omega, ↓reduceIte]
    have hHr : H.adj (C.verts[r]'hr) (C.verts[nextIdx C.verts.length r]'(nextIdx_lt (by omega))) := by
      have := hH r hsr (by omega)
      exact getElem_congr_idx _ _ hnx_r.symm ▸ this
    have hs_bnds := hHm_bounds (C.verts[s]'(by omega)) (C.verts[s + 1]'(by omega)) (hH s (Nat.le_refl _) hsb) hs_neg
    have h_s_eq : C.edgeLabel φ s (by omega) = φ.val (C.verts[s]'(by omega)) (C.verts[s + 1]'(by omega)) := by
      dsimp [SimpleCycle.edgeLabel, nextIdx]; simp only [show s + 1 < C.verts.length by omega, ↓reduceIte]
    have hr_le_MH : C.edgeLabel φ r hr ≤ M_H := by omega
    refine ⟨r, hr, hsr, by omega, ?_, ?_⟩
    · have hpr : prevIdx C.verts.length r = r - 1 := by
        dsimp [prevIdx]; simp only [show r ≠ 0 by omega, ↓reduceIte]
      rcases Nat.eq_or_lt_of_le hsr with hsr_eq | hgt
      · have heq_p : C.edgeLabel φ (prevIdx C.verts.length r) (prevIdx_lt (by omega) hr) =
            C.edgeLabel φ (s - 1) (by omega) := C.edgeLabel_congr φ _ (by omega) (by rw [hpr, ← hsr_eq])
        have heq_r : C.edgeLabel φ r hr = C.edgeLabel φ s (by omega) :=
          C.edgeLabel_congr φ _ (by omega) hsr_eq.symm
        rw [heq_p, heq_r]; exact hs_lt
      · have hpr_lt : r - 1 < C.verts.length := by omega
        have hf_pr : f (r - 1) = C.edgeLabel φ (r - 1) hpr_lt := by simp [f, hpr_lt]
        have hle := hr_min (r - 1) (by omega) (by omega)
        rw [hf_r, hf_pr] at hle
        have hne_i : r ≠ prevIdx C.verts.length r := by rw [hpr]; omega
        have hne_v : C.edgeLabel φ r hr ≠ C.edgeLabel φ (prevIdx C.verts.length r) (prevIdx_lt (by omega) hr) :=
          fun h => hne_i (C.edgeLabel_inj φ r _ hr _ h)
        have heq_p : C.edgeLabel φ (prevIdx C.verts.length r) (prevIdx_lt (by omega) hr) =
            C.edgeLabel φ (r - 1) hpr_lt := C.edgeLabel_congr φ _ hpr_lt hpr
        omega
    · by_cases hrb_eq : r + 1 = b
      · have hG1_b := hG1_bounds (C.verts[b]'hb)
          (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (by omega))) hb_G1.1 hb_G1.2
        have hnx_b : C.edgeLabel φ (nextIdx C.verts.length r) (nextIdx_lt (by omega)) =
            C.edgeLabel φ b hb := C.edgeLabel_congr φ _ hb (by rw [hnx_r, hrb_eq])
        change _ < C.edgeLabel φ (nextIdx C.verts.length r) (nextIdx_lt (by omega))
        rw [hnx_b]; dsimp [SimpleCycle.edgeLabel] at hr_le_MH hG1_b ⊢; omega
      · have hnx_lt : r + 1 < C.verts.length := by omega
        have hf_nx : f (r + 1) = C.edgeLabel φ (r + 1) hnx_lt := by simp [f, hnx_lt]
        have hle := hr_min (r + 1) (by omega) (by omega)
        rw [hf_r, hf_nx] at hle
        have hne_i : r ≠ nextIdx C.verts.length r := by rw [hnx_r]; omega
        have hne_v : C.edgeLabel φ r hr ≠ C.edgeLabel φ (nextIdx C.verts.length r) (nextIdx_lt (by omega)) :=
          fun h => hne_i (C.edgeLabel_inj φ r _ hr _ h)
        have heq_n : C.edgeLabel φ (nextIdx C.verts.length r) (nextIdx_lt (by omega)) =
            C.edgeLabel φ (r + 1) hnx_lt := C.edgeLabel_congr φ _ hnx_lt hnx_r
        omega
  -- Helper: given a `SimpleCycle` with `edge (L - 1) ∈ E(G₁)` and `edge 0..b-1 ∈ E(H)`, `edge b ∈ E(G₁)`
  -- there is a `C.IsLocalMin φ r` with `0 < r < b`.
  have min_V1_H_arc : ∀ (C : SimpleCycle G) (b : Nat) (hb1 : 1 ≤ b) (hb : b < C.verts.length)
      (hv0_in : inH (C.verts[0]'(by omega)) = true) (hv0_t1 : vtype (C.verts[0]'(by omega)) = 1)
      (hH : ∀ t (ht : t < b), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega)))
      (hb_G1 : inG1 inH vtype (C.verts[b]'hb) = true ∧
               inG1 inH vtype (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true),
      ∃ r, ∃ hr : r < C.verts.length, 0 < r ∧ r < b ∧ C.IsLocalMin φ r hr := by
    intro C b hb1 hb hv0_in hv0_t1 hH hb_G1
    have hb_inH : inH (C.verts[b]'hb) = true := by
      have := (hswell.h_sub (C.verts[b - 1]'(by omega)) (C.verts[b - 1 + 1]'(by omega)) (hH (b - 1) (by omega))).2.1
      exact (getElem_congr_idx (by omega) hb (by omega : b - 1 + 1 = b)) ▸ this
    have hb_t2 : vtype (C.verts[b]'hb) = 2 := by
      have hg := hb_G1.1
      simp only [inG1, hb_inH, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg
      exact hg
    obtain ⟨t₁, ht1_ge, ht1_le, ht1_p, ht1_min⟩ :=
      first_idx (fun t => if ht : t < C.verts.length then decide (vtype (C.verts[t]'ht) = 2) else false)
        1 b hb1 (by simp [hb, hb_t2])
    have ht1_lt : t₁ < C.verts.length := by omega
    have ht1_t2 : vtype (C.verts[t₁]'ht1_lt) = 2 := by
      simp only [ht1_lt, ↓reduceDIte, decide_eq_true_eq] at ht1_p; exact ht1_p
    have ht1_inH : inH (C.verts[t₁]'ht1_lt) = true := by
      have := (hswell.h_sub (C.verts[t₁ - 1]'(by omega)) (C.verts[t₁ - 1 + 1]'(by omega)) (hH (t₁ - 1) (by omega))).2.1
      exact (getElem_congr_idx (by omega) ht1_lt (by omega : t₁ - 1 + 1 = t₁)) ▸ this
    obtain ⟨t₀, ht0_ge, ht0_lt, ht0_p, ht0_max⟩ :=
      last_idx (fun t => if ht : t < C.verts.length then decide (vtype (C.verts[t]'ht) = 1) else false)
        0 (t₁ - 1) (by omega) (by simp [show (0 : Nat) < C.verts.length by omega, hv0_t1])
    have ht0_ltL : t₀ < C.verts.length := by omega
    have ht0_t1 : vtype (C.verts[t₀]'ht0_ltL) = 1 := by
      simp only [ht0_ltL, ↓reduceDIte, decide_eq_true_eq] at ht0_p; exact ht0_p
    have ht0_inH : inH (C.verts[t₀]'ht0_ltL) = true := by
      rcases Nat.eq_zero_or_pos t₀ with rfl | hpos
      · exact hv0_in
      · have := (hswell.h_sub (C.verts[t₀ - 1]'(by omega)) (C.verts[t₀ - 1 + 1]'(by omega)) (hH (t₀ - 1) (by omega))).2.1
        exact (getElem_congr_idx (by omega) ht0_ltL (by omega : t₀ - 1 + 1 = t₀)) ▸ this
    have ht01_gap : t₀ + 1 < t₁ := by
      rcases Nat.lt_or_ge (t₀ + 1) t₁ with hlt | hge
      · exact hlt
      · exfalso
        have heq : t₀ + 1 = t₁ := by omega
        have hadj := hH t₀ (by omega)
        have he1 : C.verts[t₀ + 1]'(by omega) = C.verts[t₁]'ht1_lt := getElem_congr_idx _ _ heq
        rw [he1] at hadj
        exact hdec.no_t1_t2 _ _ ht0_inH ht1_inH ht0_t1 ht1_t2 hadj
    let s := (C.verts.drop t₀).take (t₁ - t₀ + 1)
    have hs := sliceCycleVPath C t₀ t₁ (by omega) ht1_lt (fun i _ hi => hH i (by omega))
    have hs_len : s.length = t₁ - t₀ + 1 := list_take_drop_length (by omega) ht1_lt
    have hs_ne : s ≠ [] := by intro h0; rw [h0] at hs_len; simp at hs_len
    have hs_hd : s.head hs_ne = C.verts[t₀]'ht0_ltL := list_take_drop_head (by omega) ht1_lt hs_ne
    have hs_lt : s.getLast hs_ne = C.verts[t₁]'ht1_lt := list_take_drop_getLast (by omega) ht1_lt hs_ne
    have hs_get : ∀ q (hq : q < s.length),
        s[q]'hq = C.verts[t₀ + q]'(by rw [hs_len] at hq; omega) :=
      fun q hq => list_take_drop_getElem (by omega) ht1_lt hq
    have hs_int : ∀ i (hi : 0 < i ∧ i + 1 < s.length),
        inH (s[i]'(by omega)) = true ∧ vtype (s[i]'(by omega)) = 0 := by
      intro i hi
      rw [hs_get i (by omega)]
      have idx_lt : t₀ + i < C.verts.length := by rw [hs_len] at hi; omega
      have idx_lt_t1 : t₀ + i < t₁ := by rw [hs_len] at hi; omega
      have hin : inH (C.verts[t₀ + i]'idx_lt) = true := by
        have := (hswell.h_sub (C.verts[t₀ + i - 1]'(by omega)) (C.verts[t₀ + i - 1 + 1]'(by omega))
          (hH (t₀ + i - 1) (by omega))).2.1
        exact (getElem_congr_idx (by omega) idx_lt (by omega : t₀ + i - 1 + 1 = t₀ + i)) ▸ this
      have hne2 : vtype (C.verts[t₀ + i]'idx_lt) ≠ 2 := by
        have hf := ht1_min (t₀ + i) (by omega) idx_lt_t1
        simp only [idx_lt, ↓reduceDIte, decide_eq_false_iff_not] at hf; exact hf
      have hne1 : vtype (C.verts[t₀ + i]'idx_lt) ≠ 1 := by
        have hf := ht0_max (t₀ + i) (by omega) (by omega)
        simp only [idx_lt, ↓reduceDIte, decide_eq_false_iff_not] at hf; exact hf
      refine ⟨hin, Fin.ext ?_⟩
      have hfin := (vtype (C.verts[t₀ + i]'idx_lt)).isLt
      have hv1 : (vtype (C.verts[t₀ + i]'idx_lt)).val ≠ 1 := fun h => hne1 (Fin.ext h)
      have hv2 : (vtype (C.verts[t₀ + i]'idx_lt)).val ≠ 2 := fun h => hne2 (Fin.ext h)
      dsimp; omega
    obtain ⟨j, hj, hj_pos, hj_loc, hj_imin⟩ :=
      hdec.decent_12 s hs hs_ne (by omega) (by rw [hs_hd]; exact ht0_inH) (by rw [hs_lt]; exact ht1_inH)
        (by rw [hs_hd]; exact ht0_t1) (by rw [hs_lt]; exact ht1_t2) hs_int
    let i := t₀ + j
    have hi_lt : i < C.verts.length := by rw [hs_len] at hj; omega
    have hi_b : i < b := by rw [hs_len] at hj; omega
    have h_pel_eq : ∀ q (hq : q + 1 < s.length),
        pathEdgeLabel φH s q hq = φH.val (C.verts[t₀ + q]'(by rw [hs_len] at hq; omega))
          (C.verts[t₀ + q + 1]'(by rw [hs_len] at hq; omega)) := by
      intro q hq; dsimp [pathEdgeLabel]
      rw [hs_get q (by omega), hs_get (q + 1) hq]
      have e1 : C.verts[t₀ + (q + 1)]'(by rw [hs_len] at hq; omega) =
          C.verts[t₀ + q + 1]'(by rw [hs_len] at hq; omega) := getElem_congr_idx _ _ (by omega)
      rw [e1]
    by_cases hij_last : j + 2 < s.length
    · refine ⟨i, hi_lt, by omega, hi_b, ?_, ?_⟩
      · have hpr : prevIdx C.verts.length i = i - 1 := by dsimp [prevIdx]; simp only [show i ≠ 0 by omega, ↓reduceIte]
        rw [C.edgeLabel_congr φ _ (by omega) hpr]
        have hnx_i : nextIdx C.verts.length i = i + 1 := by dsimp [nextIdx]; simp only [show i + 1 < C.verts.length by omega, ↓reduceIte]
        have hnx_p : nextIdx C.verts.length (i - 1) = i := by dsimp [nextIdx]; simp only [show i - 1 + 1 < C.verts.length by omega, ↓reduceIte]; omega
        dsimp [SimpleCycle.edgeLabel]
        rw [getElem_congr_idx _ _ hnx_i, getElem_congr_idx _ _ hnx_p]
        have hcmp := hj_loc.1 hj_pos
        rw [h_pel_eq j hj, h_pel_eq (j - 1) (by omega)] at hcmp
        have e0 : C.verts[t₀ + j]'(by omega) = C.verts[i]'hi_lt := getElem_congr_idx _ _ (by omega)
        have e1 : C.verts[t₀ + j + 1]'(by omega) = C.verts[i + 1]'(by omega) := getElem_congr_idx _ _ (by omega)
        have e2 : C.verts[t₀ + (j - 1)]'(by omega) = C.verts[i - 1]'(by omega) := getElem_congr_idx _ _ (by omega)
        have e3 : C.verts[t₀ + (j - 1) + 1]'(by omega) = C.verts[i]'(by omega) := getElem_congr_idx _ _ (by omega)
        rw [e0, e1, e2, e3] at hcmp
        have hadj_i := hH i (by omega)
        have hadj_p : H.adj (C.verts[i - 1]'(by omega)) (C.verts[i]'(by omega)) :=
          getElem_congr_idx _ _ (by omega : i - 1 + 1 = i) ▸ hH (i - 1) (by omega)
        exact (hH_order _ _ _ _ hadj_i hadj_p).mp hcmp
      · have hnx_i : nextIdx C.verts.length i = i + 1 := by dsimp [nextIdx]; simp only [show i + 1 < C.verts.length by omega, ↓reduceIte]
        have hnx_n : nextIdx C.verts.length (i + 1) = i + 2 := by dsimp [nextIdx]; simp only [show i + 1 + 1 < C.verts.length by omega, ↓reduceIte]
        rw [C.edgeLabel_congr φ _ (by omega) hnx_i]
        dsimp [SimpleCycle.edgeLabel]
        rw [getElem_congr_idx _ _ hnx_i, getElem_congr_idx _ _ hnx_n]
        have hcmp := hj_loc.2 hij_last
        rw [h_pel_eq j hj, h_pel_eq (j + 1) hij_last] at hcmp
        have e0 : C.verts[t₀ + j]'(by omega) = C.verts[i]'hi_lt := getElem_congr_idx _ _ (by omega)
        have e1 : C.verts[t₀ + j + 1]'(by omega) = C.verts[i + 1]'(by omega) := getElem_congr_idx _ _ (by omega)
        have e2 : C.verts[t₀ + (j + 1)]'(by omega) = C.verts[i + 1]'(by omega) := getElem_congr_idx _ _ (by omega)
        have e3 : C.verts[t₀ + (j + 1) + 1]'(by omega) = C.verts[i + 2]'(by omega) := getElem_congr_idx _ _ (by omega)
        rw [e0, e1, e2, e3] at hcmp
        exact (hH_order _ _ _ _ (hH i (by omega)) (hH (i + 1) (by omega))).mp hcmp
    · have hk_neg : φH.val (C.verts[i]'(by omega)) (C.verts[i + 1]'(by omega)) < k := by
        rcases hj_imin with ⟨_, hbad⟩ | hk
        · omega
        · rw [h_pel_eq j hj] at hk
          have e0 : C.verts[t₀ + j]'(by omega) = C.verts[i]'hi_lt := getElem_congr_idx _ _ (by omega)
          have e1 : C.verts[t₀ + j + 1]'(by omega) = C.verts[i + 1]'(by omega) := getElem_congr_idx _ _ (by omega)
          rw [e0, e1] at hk; exact hk
      have h_prev_lt : C.edgeLabel φ i hi_lt < C.edgeLabel φ (i - 1) (by omega) := by
        have hnx_i : nextIdx C.verts.length i = i + 1 := by dsimp [nextIdx]; simp only [show i + 1 < C.verts.length by omega, ↓reduceIte]
        have hnx_p : nextIdx C.verts.length (i - 1) = i := by dsimp [nextIdx]; simp only [show i - 1 + 1 < C.verts.length by omega, ↓reduceIte]; omega
        dsimp [SimpleCycle.edgeLabel]
        rw [getElem_congr_idx _ _ hnx_i, getElem_congr_idx _ _ hnx_p]
        have hcmp := hj_loc.1 hj_pos
        rw [h_pel_eq j hj, h_pel_eq (j - 1) (by omega)] at hcmp
        have e0 : C.verts[t₀ + j]'(by omega) = C.verts[i]'hi_lt := getElem_congr_idx _ _ (by omega)
        have e1 : C.verts[t₀ + j + 1]'(by omega) = C.verts[i + 1]'(by omega) := getElem_congr_idx _ _ (by omega)
        have e2 : C.verts[t₀ + (j - 1)]'(by omega) = C.verts[i - 1]'(by omega) := getElem_congr_idx _ _ (by omega)
        have e3 : C.verts[t₀ + (j - 1) + 1]'(by omega) = C.verts[i]'(by omega) := getElem_congr_idx _ _ (by omega)
        rw [e0, e1, e2, e3] at hcmp
        have hadj_p : H.adj (C.verts[i - 1]'(by omega)) (C.verts[i]'(by omega)) :=
          getElem_congr_idx _ _ (by omega : i - 1 + 1 = i) ▸ hH (i - 1) (by omega)
        exact (hH_order _ _ _ _ (hH i (by omega)) hadj_p).mp hcmp
      obtain ⟨r, hr, hri, hrb, hrmin⟩ :=
        min_in_H_to_G1 C i b (by omega) hi_b hb (fun t _ ht2 => hH t ht2) hk_neg h_prev_lt hb_G1
      exact ⟨r, hr, by omega, hrb, hrmin⟩
  -- Helper: given a `SimpleCycle` with `edge (L - 1) ∈ E(G₁)` and `edge 0..b-1 ∈ E(H)`, `edge b ∈ E(G₁)`,
  -- its first `V₂`-to-`V₂` segment `[0 .. t₁]` always yields a `C.IsLocalMin φ` in `[0 .. t₁ - 2]`,
  -- and if `t₁ = b` and `b .. L-1` are all `E(G₁)`, yields TWO distinct `C.IsLocalMin φ`s.
  have min_V2_H_seg_first : ∀ (C : SimpleCycle G) (b : Nat) (hb1 : 1 ≤ b) (hb : b < C.verts.length)
      (hL_G1 : inG1 inH vtype (C.verts[C.verts.length - 1]'(by omega)) = true ∧
               inG1 inH vtype (C.verts[0]'(by omega)) = true)
      (hH : ∀ t (ht : t < b), H.adj (C.verts[t]'(by omega)) (C.verts[t + 1]'(by omega)))
      (hb_G1 : inG1 inH vtype (C.verts[b]'hb) = true ∧
               inG1 inH vtype (C.verts[nextIdx C.verts.length b]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true),
      (∃ t₁, ∃ _ht1_ge : 3 ≤ t₁, ∃ _ht1_le : t₁ ≤ b,
        (∀ j (_hj1 : 0 < j) (hj2 : j < t₁), vtype (C.verts[j]'(by omega)) ≠ 2) ∧
        inH (C.verts[t₁]'(by omega)) = true ∧ vtype (C.verts[t₁]'(by omega)) = 2 ∧
        (∃ r, ∃ hr : r < C.verts.length, r + 1 < t₁ ∧ C.IsLocalMin φ r hr) ∧
        ((t₁ = b ∧ ∀ j (_hjb : b ≤ j) (hjL : j < C.verts.length),
            inG1 inH vtype (C.verts[j]'(by omega)) = true ∧
            inG1 inH vtype (C.verts[nextIdx C.verts.length j]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true) →
          HasTwoLocalMin C φ)) := by
    intro C b hb1 hb hL_G1 hH hb_G1
    have h0_inH : inH (C.verts[0]'(by omega)) = true := (hswell.h_sub _ _ (hH 0 hb1)).1
    have h0_t2 : vtype (C.verts[0]'(by omega)) = 2 := by
      have hg := hL_G1.2
      simp only [inG1, h0_inH, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg; exact hg
    have hb_inH : inH (C.verts[b]'hb) = true := by
      have := (hswell.h_sub _ _ (hH (b - 1) (by omega))).2.1
      exact (getElem_congr_idx (by omega) hb (by omega : b - 1 + 1 = b)) ▸ this
    have hb_t2 : vtype (C.verts[b]'hb) = 2 := by
      have hg := hb_G1.1
      simp only [inG1, hb_inH, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg; exact hg
    obtain ⟨t₁, ht1_ge, ht1_le, ht1_p, ht1_min⟩ :=
      first_idx (fun t => if ht : t < C.verts.length then decide (vtype (C.verts[t]'ht) = 2) else false)
        1 b hb1 (by simp [hb, hb_t2])
    have ht1_lt : t₁ < C.verts.length := by omega
    have ht1_t2 : vtype (C.verts[t₁]'ht1_lt) = 2 := by
      simp only [ht1_lt, ↓reduceDIte, decide_eq_true_eq] at ht1_p; exact ht1_p
    have ht1_inH : inH (C.verts[t₁]'ht1_lt) = true := by
      have := (hswell.h_sub _ _ (hH (t₁ - 1) (by omega))).2.1
      exact (getElem_congr_idx (by omega) ht1_lt (by omega : t₁ - 1 + 1 = t₁)) ▸ this
    have ht1_ne1 : t₁ ≠ 1 := by
      intro heq; subst heq
      exact hdec.no_t2_t2 _ _ h0_inH ht1_inH h0_t2 ht1_t2 (hH 0 hb1)
    have ht1_ne2 : t₁ ≠ 2 := by
      intro heq; subst heq
      have hx_inH : inH (C.verts[1]'(by omega)) = true := (hswell.h_sub _ _ (hH 0 hb1)).2.1
      have heq02 := hdec.no_t2_t2_dist2 _ _ _ h0_inH hx_inH ht1_inH h0_t2 ht1_t2 (hH 0 hb1) (hH 1 (by omega))
      have h02 := nodup_getElem_inj C.nodup (by omega) ht1_lt heq02
      omega
    have ht1_ge3 : 3 ≤ t₁ := by omega
    have ht1_int_ne2 : ∀ j (_hj1 : 0 < j) (hj2 : j < t₁), vtype (C.verts[j]'(by omega)) ≠ 2 := by
      intro j hj1 hj2
      have hf := ht1_min j hj1 hj2
      simp only [show j < C.verts.length by omega, ↓reduceDIte, decide_eq_false_iff_not] at hf; exact hf
    let s := (C.verts.drop 0).take (t₁ - 0 + 1)
    have hs := sliceCycleVPath C 0 t₁ (by omega) ht1_lt (fun i _ hi => hH i (by omega))
    have hs_len : s.length = t₁ + 1 := by simpa [s] using list_take_drop_length (by omega : 0 ≤ t₁) ht1_lt
    have hs_ne : s ≠ [] := by intro h0; rw [h0] at hs_len; simp at hs_len
    have hs_hd : s.head hs_ne = C.verts[0]'(by omega) := by
      simpa [s] using list_take_drop_head (by omega : 0 ≤ t₁) ht1_lt hs_ne
    have hs_lt : s.getLast hs_ne = C.verts[t₁]'ht1_lt := by
      simpa [s] using list_take_drop_getLast (by omega : 0 ≤ t₁) ht1_lt hs_ne
    have hs_get : ∀ q (hq : q < s.length),
        s[q]'hq = C.verts[0 + q]'(by rw [hs_len] at hq; omega) :=
      fun q hq => list_take_drop_getElem (by omega : 0 ≤ t₁) ht1_lt hq
    have hs_int : ∀ i (hi : 0 < i ∧ i + 1 < s.length),
        inH (s[i]'(by omega)) = true ∧ vtype (s[i]'(by omega)) ≠ 2 := by
      intro i hi
      rw [hs_get i (by omega)]
      have idx_lt : 0 + i < C.verts.length := by rw [hs_len] at hi; omega
      have hin : inH (C.verts[0 + i]'idx_lt) = true := by
        have := (hswell.h_sub (C.verts[i - 1]'(by omega)) (C.verts[i - 1 + 1]'(by omega))
          (hH (i - 1) (by rw [hs_len] at hi; omega))).2.1
        exact (getElem_congr_idx (by omega) idx_lt (by omega : i - 1 + 1 = 0 + i)) ▸ this
      refine ⟨hin, ht1_int_ne2 (0 + i) (by omega) (by rw [hs_len] at hi; omega)⟩
    have h_pel_eq : ∀ q (hq : q + 1 < s.length),
        pathEdgeLabel φH s q hq = φH.val (C.verts[q]'(by rw [hs_len] at hq; omega))
          (C.verts[q + 1]'(by rw [hs_len] at hq; omega)) := by
      intro q hq; dsimp [pathEdgeLabel]
      rw [hs_get q (by omega), hs_get (q + 1) hq]
      have e0 : C.verts[0 + q]'(by rw [hs_len] at hq; omega) = C.verts[q]'(by rw [hs_len] at hq; omega) :=
        getElem_congr_idx _ _ (by omega)
      have e1 : C.verts[0 + (q + 1)]'(by rw [hs_len] at hq; omega) = C.verts[q + 1]'(by rw [hs_len] at hq; omega) :=
        getElem_congr_idx _ _ (by omega)
      rw [e0, e1]
    have lift_imin_not_last : ∀ q (hq : q + 1 < s.length), q + 2 < s.length → PathIsImin φH k s q hq →
        ∃ hr : q < C.verts.length, C.IsLocalMin φ q hr := by
      intro q hq hqn hqm
      have hq_lt : q < C.verts.length := by rw [hs_len] at hq; omega
      refine ⟨hq_lt, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos q with rfl | hpos
        · have hk_neg : φH.val (C.verts[0]'(by omega)) (C.verts[1]'(by omega)) < k := by
            rcases hqm.2 with ⟨hbad, _⟩ | hk
            · omega
            · rw [h_pel_eq 0 hq] at hk; exact hk
          have h0_bnds := hHm_bounds (C.verts[0]'(by omega)) (C.verts[1]'(by omega)) (hH 0 hb1) hk_neg
          have hp0 : prevIdx C.verts.length 0 = C.verts.length - 1 := rfl
          rw [C.edgeLabel_congr φ _ (by omega) hp0]
          have hnx_L : nextIdx C.verts.length (C.verts.length - 1) = 0 := by
            dsimp [nextIdx]; simp only [show ¬ (C.verts.length - 1 + 1 < C.verts.length) by omega, ↓reduceIte]
          have hnx_0 : nextIdx C.verts.length 0 = 1 := by
            dsimp [nextIdx]; simp only [show 0 + 1 < C.verts.length by omega, ↓reduceIte]
          dsimp [SimpleCycle.edgeLabel]
          rw [getElem_congr_idx (nextIdx_lt (by omega)) (by omega) hnx_L,
              getElem_congr_idx (nextIdx_lt (by omega)) (by omega) hnx_0]
          have hG1_L := hG1_bounds (C.verts[C.verts.length - 1]'(by omega)) (C.verts[0]'(by omega)) hL_G1.1 hL_G1.2
          omega
        · have hpr : prevIdx C.verts.length q = q - 1 := by dsimp [prevIdx]; simp only [show q ≠ 0 by omega, ↓reduceIte]
          rw [C.edgeLabel_congr φ _ (by omega) hpr]
          have hnx_q : nextIdx C.verts.length q = q + 1 := by dsimp [nextIdx]; simp only [show q + 1 < C.verts.length by omega, ↓reduceIte]
          have hnx_p : nextIdx C.verts.length (q - 1) = q := by dsimp [nextIdx]; simp only [show q - 1 + 1 < C.verts.length by omega, ↓reduceIte]; omega
          dsimp [SimpleCycle.edgeLabel]
          rw [getElem_congr_idx _ _ hnx_q, getElem_congr_idx _ _ hnx_p]
          have hcmp := hqm.1.1 hpos
          rw [h_pel_eq q hq, h_pel_eq (q - 1) (by omega)] at hcmp
          have e_qm : C.verts[q - 1 + 1]'(by omega) = C.verts[q]'hq_lt := getElem_congr_idx _ _ (by omega)
          rw [e_qm] at hcmp
          have hadj_q := hH q (by rw [hs_len] at hq; omega)
          have hadj_p : H.adj (C.verts[q - 1]'(by omega)) (C.verts[q]'hq_lt) :=
            e_qm ▸ hH (q - 1) (by rw [hs_len] at hq; omega)
          exact (hH_order _ _ _ _ hadj_q hadj_p).mp hcmp
      · have hnx_q : nextIdx C.verts.length q = q + 1 := by dsimp [nextIdx]; simp only [show q + 1 < C.verts.length by omega, ↓reduceIte]
        have hnx_n : nextIdx C.verts.length (q + 1) = q + 2 := by dsimp [nextIdx]; simp only [show q + 1 + 1 < C.verts.length by omega, ↓reduceIte]
        rw [C.edgeLabel_congr φ _ (by omega) hnx_q]
        dsimp [SimpleCycle.edgeLabel]
        rw [getElem_congr_idx _ _ hnx_q, getElem_congr_idx _ _ hnx_n]
        have hcmp := hqm.1.2 hqn
        rw [h_pel_eq q hq, h_pel_eq (q + 1) hqn] at hcmp
        have hadj_q := hH q (by rw [hs_len] at hq; omega)
        have hadj_n := hH (q + 1) (by rw [hs_len] at hqn; omega)
        exact (hH_order _ _ _ _ hadj_q hadj_n).mp hcmp
    rcases decent22_ends_or_two hdec hs hs_ne (by rw [hs_len]; omega) (by rw [hs_hd]; exact h0_inH) (by rw [hs_lt]; exact ht1_inH)
        (by rw [hs_hd]; exact h0_t2) (by rw [hs_lt]; exact ht1_t2) hs_int with
      ⟨i, j, hi, hj, hne, himi, himj⟩ | ⟨i, hi_int, himi, hk0, hkL⟩
    · have hex_one : ∃ r, ∃ hr : r < C.verts.length, r + 1 < t₁ ∧ C.IsLocalMin φ r hr := by
        by_cases hi_last : i + 2 < s.length
        · obtain ⟨hr, hloc⟩ := lift_imin_not_last i hi hi_last himi
          exact ⟨i, hr, by rw [hs_len] at hi_last; omega, hloc⟩
        · have hj_last : j + 2 < s.length := by rw [hs_len] at hi hj; omega
          obtain ⟨hr, hloc⟩ := lift_imin_not_last j hj hj_last himj
          exact ⟨j, hr, by rw [hs_len] at hj_last; omega, hloc⟩
      refine ⟨t₁, ht1_ge3, ht1_le, ht1_int_ne2, ht1_inH, ht1_t2, hex_one, ?_⟩
      rintro ⟨rfl, htail⟩
      have lift_any : ∀ q (hq : q + 1 < s.length), PathIsImin φH k s q hq →
          ∃ hr : q < C.verts.length, C.IsLocalMin φ q hr := by
        intro q hq hqm
        by_cases hqn : q + 2 < s.length
        · exact lift_imin_not_last q hq hqn hqm
        · have hq_eq : q = t₁ - 1 := by rw [hs_len] at hq; omega
          have hq_lt : q < C.verts.length := by omega
          have hk_neg : φH.val (C.verts[q]'(by omega)) (C.verts[q + 1]'(by omega)) < k := by
            rcases hqm.2 with ⟨_, hbad⟩ | hk
            · omega
            · rw [h_pel_eq q hq] at hk; exact hk
          have hq_bnds := hHm_bounds (C.verts[q]'(by omega)) (C.verts[q + 1]'(by omega))
            (hH q (by omega)) hk_neg
          refine ⟨hq_lt, ?_, ?_⟩
          · have hpr : prevIdx C.verts.length q = q - 1 := by dsimp [prevIdx]; simp only [show q ≠ 0 by omega, ↓reduceIte]
            rw [C.edgeLabel_congr φ _ (by omega) hpr]
            have hnx_q : nextIdx C.verts.length q = q + 1 := by dsimp [nextIdx]; simp only [show q + 1 < C.verts.length by omega, ↓reduceIte]
            have hnx_p : nextIdx C.verts.length (q - 1) = q := by dsimp [nextIdx]; simp only [show q - 1 + 1 < C.verts.length by omega, ↓reduceIte]; omega
            dsimp [SimpleCycle.edgeLabel]
            rw [getElem_congr_idx _ _ hnx_q, getElem_congr_idx _ _ hnx_p]
            have hcmp := hqm.1.1 (by omega)
            rw [h_pel_eq q hq, h_pel_eq (q - 1) (by omega)] at hcmp
            have e_qm : C.verts[q - 1 + 1]'(by omega) = C.verts[q]'hq_lt := getElem_congr_idx _ _ (by omega)
            rw [e_qm] at hcmp
            have hadj_q := hH q (by omega)
            have hadj_p : H.adj (C.verts[q - 1]'(by omega)) (C.verts[q]'hq_lt) :=
              e_qm ▸ hH (q - 1) (by omega)
            exact (hH_order _ _ _ _ hadj_q hadj_p).mp hcmp
          · have hnx_q : nextIdx C.verts.length q = q + 1 := by dsimp [nextIdx]; simp only [show q + 1 < C.verts.length by omega, ↓reduceIte]
            have hnx_q' : nextIdx C.verts.length q = t₁ := by rw [hnx_q, hq_eq]; omega
            rw [C.edgeLabel_congr φ _ ht1_lt hnx_q']
            have hG1_t := hG1_bounds (C.verts[t₁]'ht1_lt)
              (C.verts[nextIdx C.verts.length t₁]'(nextIdx_lt (by omega)))
              (htail t₁ (Nat.le_refl _) ht1_lt).1 (htail t₁ (Nat.le_refl _) ht1_lt).2
            dsimp [SimpleCycle.edgeLabel]
            rw [getElem_congr_idx (nextIdx_lt (by omega)) (by omega) hnx_q]
            omega
      obtain ⟨hri, hloci⟩ := lift_any i hi himi
      obtain ⟨hrj, hlocj⟩ := lift_any j hj himj
      exact ⟨i, j, hri, hrj, hne, hloci, hlocj⟩
    · obtain ⟨hri, hloci⟩ := lift_imin_not_last i (by have : i + 2 < s.length := hi_int.2; omega) hi_int.2 himi
      have hi_lt_s : i + 2 < s.length := hi_int.2
      have hi_lt_t1 : i + 1 < t₁ := by rw [hs_len] at hi_lt_s; omega
      refine ⟨t₁, ht1_ge3, ht1_le, ht1_int_ne2, ht1_inH, ht1_t2, ⟨i, hri, hi_lt_t1, hloci⟩, ?_⟩
      rintro ⟨rfl, htail⟩
      let f : Nat → Int := fun t => if ht : t < C.verts.length then C.edgeLabel φ t ht else 0
      obtain ⟨r, hrt1, hrL, hr_min⟩ := exists_min_on_range f t₁ (C.verts.length - 1) (by omega)
      have hr : r < C.verts.length := by omega
      have hf_r : f r = C.edgeLabel φ r hr := by simp [f, hr]
      have hGr := hG1_bounds (C.verts[r]'hr) (C.verts[nextIdx C.verts.length r]'(nextIdx_lt (by omega)))
        (htail r hrt1 hr).1 (htail r hrt1 hr).2
      have h0_Hp := hHp_bounds (C.verts[0]'(by omega)) (C.verts[1]'(by omega)) (hH 0 hb1)
        (by
          have hk0' : k ≤ pathEdgeLabel φH s 0 (by rw [hs_len]; omega) := hk0
          rw [h_pel_eq 0 (by rw [hs_len]; omega)] at hk0'
          simp only [Nat.zero_add] at hk0'
          omega)
      have hL_Hp := hHp_bounds (C.verts[t₁ - 1]'(by omega)) (C.verts[t₁]'ht1_lt)
        (getElem_congr_idx (by omega) ht1_lt (by omega : t₁ - 1 + 1 = t₁) ▸ hH (t₁ - 1) (by omega))
        (by
          have hkL' : k ≤ pathEdgeLabel φH s (s.length - 2) (by rw [hs_len]; omega) := hkL
          rw [h_pel_eq (s.length - 2) (by rw [hs_len]; omega)] at hkL'
          have e_a : C.verts[s.length - 2]'(by rw [hs_len]; omega) = C.verts[t₁ - 1]'(by omega) :=
            getElem_congr_idx _ _ (by rw [hs_len]; omega)
          have e_b : C.verts[s.length - 2 + 1]'(by rw [hs_len]; omega) = C.verts[t₁]'ht1_lt :=
            getElem_congr_idx _ _ (by rw [hs_len]; omega)
          rw [e_a, e_b] at hkL'
          omega)
      refine ⟨i, r, hri, hr, by omega, hloci, ?_, ?_⟩
      · rcases Nat.eq_or_lt_of_le hrt1 with hrt_eq | hgt
        · have hpr : prevIdx C.verts.length r = t₁ - 1 := by
            dsimp [prevIdx]; simp only [show r ≠ 0 by omega, ↓reduceIte]; omega
          rw [C.edgeLabel_congr φ _ (by omega) hpr]
          have hnx_p : nextIdx C.verts.length (t₁ - 1) = t₁ := by
            dsimp [nextIdx]; simp only [show t₁ - 1 + 1 < C.verts.length by omega, ↓reduceIte]; omega
          dsimp [SimpleCycle.edgeLabel]
          rw [getElem_congr_idx (nextIdx_lt (by omega)) ht1_lt hnx_p]
          omega
        · have hpr : prevIdx C.verts.length r = r - 1 := by
            dsimp [prevIdx]; simp only [show r ≠ 0 by omega, ↓reduceIte]
          have hpr_lt : r - 1 < C.verts.length := by omega
          have hf_p : f (r - 1) = C.edgeLabel φ (r - 1) hpr_lt := by simp [f, hpr_lt]
          have hle := hr_min (r - 1) (by omega) (by omega)
          rw [hf_r, hf_p] at hle
          have hne_i : r ≠ prevIdx C.verts.length r := by rw [hpr]; omega
          have hne_v : C.edgeLabel φ r hr ≠ C.edgeLabel φ (prevIdx C.verts.length r) (prevIdx_lt (by omega) hr) :=
            fun h => hne_i (C.edgeLabel_inj φ r _ hr _ h)
          have heq_p := C.edgeLabel_congr φ (prevIdx_lt (by omega) hr) hpr_lt hpr
          omega
      · by_cases hrl : r = C.verts.length - 1
        · subst hrl
          have hnx_L : nextIdx C.verts.length (C.verts.length - 1) = 0 := by
            dsimp [nextIdx]; simp only [show ¬ (C.verts.length - 1 + 1 < C.verts.length) by omega, ↓reduceIte]
          rw [C.edgeLabel_congr φ (nextIdx_lt (by omega)) (by omega) hnx_L]
          have hnx_0 : nextIdx C.verts.length 0 = 1 := by
            dsimp [nextIdx]; simp only [show 0 + 1 < C.verts.length by omega, ↓reduceIte]
          dsimp [SimpleCycle.edgeLabel]
          rw [getElem_congr_idx (nextIdx_lt (by omega)) (by omega) hnx_0]
          omega
        · have hnx_r : nextIdx C.verts.length r = r + 1 := by
            dsimp [nextIdx]; simp only [show r + 1 < C.verts.length by omega, ↓reduceIte]
          have hnx_lt : r + 1 < C.verts.length := by omega
          have hf_n : f (r + 1) = C.edgeLabel φ (r + 1) hnx_lt := by simp [f, hnx_lt]
          have hle := hr_min (r + 1) (by omega) (by omega)
          rw [hf_r, hf_n] at hle
          have hne_i : r ≠ nextIdx C.verts.length r := by rw [hnx_r]; omega
          have hne_v : C.edgeLabel φ r hr ≠ C.edgeLabel φ (nextIdx C.verts.length r) (nextIdx_lt (by omega)) :=
            fun h => hne_i (C.edgeLabel_inj φ r _ hr _ h)
          have heq_n := C.edgeLabel_congr φ (nextIdx_lt (by omega)) hnx_lt hnx_r
          omega
  exact ⟨@edge_isG1_of_not_F1, fun C s b hs hsb hb hH hs_neg hs_lt hb_G1 =>
      min_in_H_to_G1 C s b hs hsb hb hH hs_neg (hs_lt _ _) hb_G1,
    min_V1_H_arc, min_V2_H_seg_first⟩

private theorem type2_case123 {n : Nat} (G H : SimpleGraph n) (inH : Fin n → Bool)
    (vtype : Fin n → Fin 3)
    (hswell : IsSwellWithoutC G H inH vtype)
    (φH : EdgeLabeling H) (hgoodH : IsGood H φH) (k : Int)
    (hdec : IsDecent H inH vtype φH k)
    (φ₁ : EdgeLabeling (G.induced (fun v => inG1 inH vtype v = true)))
    (hgood₁ : IsGood (G.induced (fun v => inG1 inH vtype v = true)) φ₁)
    (hblk : HasBlockInteriorMin G H inH vtype φH)
    (φ : EdgeLabeling G) (M_H M₁ s1 : Int)
    (classify : ∀ {a b : Fin n}, G.adj a b →
      isF1Edge inH vtype a b = true ∨
      (inG1 inH vtype a = true ∧ inG1 inH vtype b = true) ∨ H.adj a b)
    (hG1_bounds : ∀ u v, inG1 inH vtype u = true → inG1 inH vtype v = true →
      M_H + 1 ≤ φ.val u v ∧ φ.val u v ≤ M_H + M₁)
    (hG1_val : ∀ u v, inG1 inH vtype u = true → inG1 inH vtype v = true →
      φ.val u v = φ₁.val u v + s1)
    (hHm_bounds : ∀ u v, H.adj u v → φH.val u v < k → 1 ≤ φ.val u v ∧ φ.val u v ≤ M_H)
    (hHp_bounds : ∀ u v, H.adj u v → ¬ (φH.val u v < k) → M_H + M₁ + 1 ≤ φ.val u v)
    (hH_order : ∀ u v x y, H.adj u v → H.adj x y → (φH.val u v < φH.val x y ↔ φ.val u v < φ.val x y))
    (hF_lt_H : ∀ u v x y, isF1Edge inH vtype u v = true → H.adj x y → φ.val u v < φ.val x y)
    (hF_lt_G1 : ∀ u v x y, isF1Edge inH vtype u v = true →
      inG1 inH vtype x = true → inG1 inH vtype y = true → φ.val u v < φ.val x y)
    (C : SimpleCycle G)
    (hcase4 : ¬ (∀ v ∈ C.verts, inG1 inH vtype v = true) →
      ¬ (∀ i (hi : i < C.verts.length),
          H.adj (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge)))) →
      ¬ (∃ i, ∃ hi : i < C.verts.length,
          isF1Edge inH vtype (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true) →
      HasTwoLocalMin C φ) :
    HasTwoLocalMin C φ := by
  let G₁ := G.induced (fun v => inG1 inH vtype v = true)
  obtain ⟨edge_isG1_of_not_F1, min_in_H_to_G1, min_V1_H_arc, min_V2_H_seg_first⟩ :=
    type2_arc_helpers G H inH vtype hswell φH k hdec φ M_H M₁ classify hG1_bounds hHm_bounds hHp_bounds hH_order
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  by_cases hall_G1 : ∀ v ∈ C.verts, inG1 inH vtype v = true
  · -- Case 1: `C` lies entirely in `G₁`
    let C₁ : SimpleCycle G₁ :=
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
    · -- Case 2: `C` lies entirely in `H`
      let CH : SimpleCycle H :=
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
        exact ⟨(hH_order _ _ _ _ (hall_H i hi) (hall_H _ _)).mp hmi.1,
               (hH_order _ _ _ _ (hall_H i hi) (hall_H _ _)).mp hmi.2⟩
      · dsimp [SimpleCycle.IsLocalMin, SimpleCycle.edgeLabel] at hmj ⊢
        exact ⟨(hH_order _ _ _ _ (hall_H j hj) (hall_H _ _)).mp hmj.1,
               (hH_order _ _ _ _ (hall_H j hj) (hall_H _ _)).mp hmj.2⟩
    · by_cases hex_F1 : ∃ i, ∃ hi : i < C.verts.length,
          isF1Edge inH vtype (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt hL_pos)) = true
      · -- Case 3: `C` contains at least one `F₁`-edge
        -- First show NOT all edges of `C` can be `F₁`-edges (two consecutive `F₁`-edges must share a `V_ext` vertex, so three consecutive edges is impossible!).
        have h_not_all_F1 : ∃ i, ∃ hi : i < C.verts.length,
            isF1Edge inH vtype (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt hL_pos)) = false := by
          exact Classical.byContradiction fun hallF => by
            have h0 : isF1Edge inH vtype (C.verts[0]'(by omega)) (C.verts[1]'(by omega)) = true := by
              cases hf : isF1Edge inH vtype (C.verts[0]'(by omega)) (C.verts[1]'(by omega))
              · exfalso; refine hallF ⟨0, by omega, ?_⟩
                have hnx : nextIdx C.verts.length 0 = 1 := by
                  dsimp [nextIdx]; simp only [show (0 : Nat) + 1 < C.verts.length by omega, ↓reduceIte]
                rw [getElem_congr_idx (nextIdx_lt hL_pos) (by omega) hnx]; exact hf
              · rfl
            have h1 : isF1Edge inH vtype (C.verts[1]'(by omega)) (C.verts[2]'(by omega)) = true := by
              cases hf : isF1Edge inH vtype (C.verts[1]'(by omega)) (C.verts[2]'(by omega))
              · exfalso; refine hallF ⟨1, by omega, ?_⟩
                have hnx : nextIdx C.verts.length 1 = 2 := by
                  dsimp [nextIdx]; simp only [show (1 : Nat) + 1 < C.verts.length by omega, ↓reduceIte]
                rw [getElem_congr_idx (nextIdx_lt hL_pos) (by omega) hnx]; exact hf
              · rfl
            have h2 : isF1Edge inH vtype (C.verts[2]'(by omega)) (C.verts[nextIdx C.verts.length 2]'(nextIdx_lt hL_pos)) = true := by
              cases hf : isF1Edge inH vtype (C.verts[2]'(by omega)) (C.verts[nextIdx C.verts.length 2]'(nextIdx_lt hL_pos))
              · exfalso; exact hallF ⟨2, by omega, hf⟩
              · rfl
            -- From `isF1` on 0-1 and 1-2: if `verts[1] ∈ V₁`, then `verts[0] = verts[2]`, contradicting `C.nodup`!
            -- If `verts[1] ∉ V₁`, then `verts[1] ∈ V_ext`, so `verts[2] ∈ V₁`, AND `verts[2]` is adjacent to `verts[1]` and `verts[next 2]`, contradicting `C.nodup`!
            simp only [isF1Edge, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_true_eq] at h0 h1 h2
            rcases h0 with ⟨⟨h0f, h1t⟩, h1_1⟩ | ⟨⟨h1f, h0t⟩, h0_1⟩
            · rcases h1 with ⟨⟨h1f, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩
              · rw [h1t] at h1f; contradiction
              · have heq := hswell.t1_le1_ext (C.verts[1]'(by omega)) (C.verts[0]'(by omega)) (C.verts[2]'(by omega))
                  h1t h1_1 h0f (by assumption) (isAdjChain_get C.adjChain 0 (by omega)) (G.symm (isAdjChain_get C.adjChain 1 (by omega)))
                have := nodup_getElem_inj C.nodup (by omega) (by omega) heq; omega
            · rcases h1 with ⟨⟨_, h2t⟩, h2_1⟩ | ⟨⟨h2f, _⟩, _⟩
              · rcases h2 with ⟨⟨h2f, _⟩, _⟩ | ⟨⟨h3f, _⟩, _⟩
                · rw [h2t] at h2f; contradiction
                · have heq := hswell.t1_le1_ext (C.verts[2]'(by omega)) (C.verts[1]'(by omega)) (C.verts[nextIdx C.verts.length 2]'(nextIdx_lt hL_pos))
                    h2t h2_1 h1f h3f (isAdjChain_get C.adjChain 1 (by omega)) (G.symm (C.edge_adj 2 (by omega)))
                  have hinj := nodup_getElem_inj C.nodup (by omega) (nextIdx_lt hL_pos) heq
                  dsimp [nextIdx] at hinj; split at hinj <;> omega
              · rw [h1f] at *; contradiction
        -- Find an `F₁` edge `r₀` followed by a non-`F₁` edge `nextIdx r₀`
        obtain ⟨iF, hiF, hiF_true⟩ := hex_F1
        obtain ⟨iN, hiN, hiN_false⟩ := h_not_all_F1
        let C_rot0 := C.rotate iF hiF
        have hC_rot0_0 : isF1Edge inH vtype (C_rot0.verts[0]'(by rw [C.rotate_length]; exact hL_pos))
            (C_rot0.verts[nextIdx C_rot0.verts.length 0]'(nextIdx_lt (by rw [C.rotate_length]; exact hL_pos))) = true := by
          have := C.rotate_edgeLabel φ iF hiF 0 (by rw [C.rotate_length]; exact hL_pos)
          dsimp [C_rot0, SimpleCycle.rotate_getElem]
          rw [C.rotate_getElem iF hiF 0 (by rw [C.rotate_length]; exact hL_pos),
              C.rotate_getElem iF hiF (nextIdx C_rot0.verts.length 0) (nextIdx_lt (by rw [C.rotate_length]; exact hL_pos))]
          have hmod0 : (iF + 0) % C.verts.length = iF := by rw [Nat.add_zero, Nat.mod_eq_of_lt hiF]
          have hmod1 : (iF + nextIdx C_rot0.verts.length 0) % C.verts.length = nextIdx C.verts.length iF := by
            rw [C.rotate_length]
            have h := nextIdx_mod_add C.verts.length iF 0 (by omega) hiF hL_pos
            rw [hmod0] at h; exact h
          rw [getElem_congr_idx (Nat.mod_lt _ hL_pos) hiF hmod0,
              getElem_congr_idx (Nat.mod_lt _ hL_pos) (nextIdx_lt hL_pos) hmod1]
          exact hiF_true
        have hC_rot0_ex : ∃ t, ∃ ht : t < C_rot0.verts.length,
            isF1Edge inH vtype (C_rot0.verts[t]'ht)
              (C_rot0.verts[nextIdx C_rot0.verts.length t]'(nextIdx_lt (by rw [C.rotate_length]; exact hL_pos))) = false := by
          let t := (C.verts.length + iN - iF) % C.verts.length
          have ht : t < C_rot0.verts.length := by rw [C.rotate_length]; exact Nat.mod_lt _ hL_pos
          refine ⟨t, ht, ?_⟩
          rw [C.rotate_getElem iF hiF t ht,
              C.rotate_getElem iF hiF (nextIdx C_rot0.verts.length t) (nextIdx_lt (by rw [C.rotate_length]; exact hL_pos))]
          have hmod_t : (iF + t) % C.verts.length = iN := by
            dsimp [t]
            by_cases hle : iF ≤ iN
            · have : (C.verts.length + iN - iF) % C.verts.length = iN - iF := by
                rw [show C.verts.length + iN - iF = C.verts.length + (iN - iF) by omega,
                    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [this, show iF + (iN - iF) = iN by omega, Nat.mod_eq_of_lt hiN]
            · have : (C.verts.length + iN - iF) % C.verts.length = C.verts.length + iN - iF :=
                Nat.mod_eq_of_lt (by omega)
              rw [this, show iF + (C.verts.length + iN - iF) = C.verts.length + iN by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt hiN]
          have hmod_nt : (iF + nextIdx C_rot0.verts.length t) % C.verts.length = nextIdx C.verts.length iN := by
            rw [C.rotate_length]
            have h := nextIdx_mod_add C.verts.length iF t (by omega) hiF (by rw [C.rotate_length] at ht; exact ht)
            rw [h, hmod_t]
          rw [getElem_congr_idx (Nat.mod_lt _ hL_pos) hiN hmod_t,
              getElem_congr_idx (Nat.mod_lt _ hL_pos) (nextIdx_lt hL_pos) hmod_nt]
          exact hiN_false
        obtain ⟨tN, htN, htN_false⟩ := hC_rot0_ex
        have htN_pos : 0 < tN := Nat.pos_of_ne_zero fun h0 => by
          subst h0; rw [hC_rot0_0] at htN_false; contradiction
        obtain ⟨kN, hkN1, hkN2, hkN_f, hkN_min⟩ :=
          first_idx (fun j => if hj : j < C_rot0.verts.length then
            !(isF1Edge inH vtype (C_rot0.verts[j]'hj)
              (C_rot0.verts[nextIdx C_rot0.verts.length j]'(nextIdx_lt (by rw [C.rotate_length]; exact hL_pos))))
            else false) 1 tN htN_pos (by simp [htN, htN_false])
        have hkN_lt : kN < C_rot0.verts.length := by omega
        -- `kN - 1` is `F₁`, and `kN` is non-`F₁`!
        have hkN_prev_F : isF1Edge inH vtype (C_rot0.verts[kN - 1]'(by omega))
            (C_rot0.verts[nextIdx C_rot0.verts.length (kN - 1)]'(nextIdx_lt (by rw [C.rotate_length]; exact hL_pos))) = true := by
          rcases Nat.eq_or_lt_of_le hkN1 with h1 | hgt
          · have hkm1 : kN - 1 = 0 := by omega
            have hC0_pos' : 0 < C_rot0.verts.length := by rw [C.rotate_length]; exact hL_pos
            have hcongr : C_rot0.verts[kN - 1]'(by omega) = C_rot0.verts[0]'hC0_pos' :=
              getElem_congr_idx (by omega) hC0_pos' hkm1
            have hcongr2 : C_rot0.verts[nextIdx C_rot0.verts.length (kN - 1)]'(nextIdx_lt hC0_pos') =
                C_rot0.verts[nextIdx C_rot0.verts.length 0]'(nextIdx_lt hC0_pos') :=
              getElem_congr_idx (nextIdx_lt hC0_pos') (nextIdx_lt hC0_pos') (congrArg (nextIdx C_rot0.verts.length) hkm1)
            rw [hcongr, hcongr2]; exact hC_rot0_0
          · have hf := hkN_min (kN - 1) (by omega) (by omega)
            simp only [show kN - 1 < C_rot0.verts.length by omega, ↓reduceDIte, Bool.not_eq_false'] at hf; exact hf
        have hkN_notF : isF1Edge inH vtype (C_rot0.verts[kN]'hkN_lt)
            (C_rot0.verts[nextIdx C_rot0.verts.length kN]'(nextIdx_lt (by rw [C.rotate_length]; exact hL_pos))) = false := by
          simp only [hkN_lt, ↓reduceDIte, Bool.not_eq_true'] at hkN_f; exact hkN_f
        -- Rotate `C_rot0` by `kN` so `edge (L - 1)` is `F₁` and `edge 0` is non-`F₁`.
        let C₁ := C_rot0.rotate kN hkN_lt
        have hC1_eq : C₁.verts.length = C_rot0.verts.length := C_rot0.rotate_length kN hkN_lt
        have hL1 : C₁.verts.length = C.verts.length := by rw [hC1_eq, C.rotate_length]
        have hC1_len : 3 ≤ C₁.verts.length := C₁.len_ge
        have hC1_pos : 0 < C₁.verts.length := by omega
        have hC0_pos : 0 < C_rot0.verts.length := by rw [C.rotate_length]; exact hL_pos
        have h1_lt : C₁.verts.length - 1 < C_rot0.verts.length := by rw [← hC1_eq]; omega
        have hC1_lastF : isF1Edge inH vtype (C₁.verts[C₁.verts.length - 1]'(Nat.sub_lt hC1_pos Nat.one_pos))
            (C₁.verts[nextIdx C₁.verts.length (C₁.verts.length - 1)]'(nextIdx_lt hC1_pos)) = true := by
          rw [C_rot0.rotate_getElem kN hkN_lt (C₁.verts.length - 1) (Nat.sub_lt hC1_pos Nat.one_pos),
              C_rot0.rotate_getElem kN hkN_lt (nextIdx C₁.verts.length (C₁.verts.length - 1)) (nextIdx_lt hC1_pos)]
          have h1 : (kN + (C₁.verts.length - 1)) % C_rot0.verts.length = kN - 1 := by
            rw [hC1_eq]
            have : kN + (C_rot0.verts.length - 1) = C_rot0.verts.length + (kN - 1) := by
              rw [C.rotate_length]; omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by rw [C.rotate_length]; omega)]
          have h2 : (kN + nextIdx C₁.verts.length (C₁.verts.length - 1)) % C_rot0.verts.length =
              nextIdx C_rot0.verts.length (kN - 1) := by
            rw [hC1_eq]
            have h := nextIdx_mod_add C_rot0.verts.length kN (C_rot0.verts.length - 1)
              (by rw [C.rotate_length]; omega) hkN_lt (by rw [C.rotate_length]; omega)
            have h1' : (kN + (C_rot0.verts.length - 1)) % C_rot0.verts.length = kN - 1 := by
              calc (kN + (C_rot0.verts.length - 1)) % C_rot0.verts.length
                  = (kN + (C₁.verts.length - 1)) % C_rot0.verts.length := by rw [hC1_eq]
                _ = kN - 1 := h1
            rw [h1'] at h; exact h
          rw [getElem_congr_idx (Nat.mod_lt _ hC0_pos) (by omega) h1,
              getElem_congr_idx (Nat.mod_lt _ hC0_pos) (nextIdx_lt hC0_pos) h2]
          exact hkN_prev_F
        have hC1_0_notF : isF1Edge inH vtype (C₁.verts[0]'hC1_pos)
            (C₁.verts[nextIdx C₁.verts.length 0]'(nextIdx_lt hC1_pos)) = false := by
          have hn0_lt : nextIdx C₁.verts.length 0 < C_rot0.verts.length := by
            rw [← hC1_eq]; exact nextIdx_lt hC1_pos
          rw [C_rot0.rotate_getElem kN hkN_lt 0 hC1_pos,
              C_rot0.rotate_getElem kN hkN_lt (nextIdx C₁.verts.length 0) (nextIdx_lt hC1_pos)]
          have h1 : (kN + 0) % C_rot0.verts.length = kN := by rw [Nat.add_zero, Nat.mod_eq_of_lt hkN_lt]
          have h2 : (kN + nextIdx C₁.verts.length 0) % C_rot0.verts.length = nextIdx C_rot0.verts.length kN := by
            rw [hC1_eq]
            have h := nextIdx_mod_add C_rot0.verts.length kN 0 (by rw [C.rotate_length]; omega) hkN_lt hC0_pos
            rw [h1] at h; exact h
          rw [getElem_congr_idx (Nat.mod_lt _ hC0_pos) hkN_lt h1,
              getElem_congr_idx (Nat.mod_lt _ hC0_pos) (nextIdx_lt hC0_pos) h2]
          exact hkN_notF
        -- Orient `C₂` (either `C₁` or `C₁.reverse`) so `C₂.verts[L - 1] ∈ V_ext` and `C₂.verts[0] ∈ V₁`!
        suffices h_orient : ∀ (C₂ : SimpleCycle G), C₂.verts.length = C.verts.length →
            isF1Edge inH vtype (C₂.verts[C₂.verts.length - 1]'(by have := C₂.len_ge; omega))
              (C₂.verts[0]'(by have := C₂.len_ge; omega)) = true →
            inH (C₂.verts[C₂.verts.length - 1]'(by have := C₂.len_ge; omega)) = false →
            inH (C₂.verts[0]'(by have := C₂.len_ge; omega)) = true →
            vtype (C₂.verts[0]'(by have := C₂.len_ge; omega)) = 1 →
            HasTwoLocalMin C₂ φ by
          apply hasTwoLocalMin_of_rotate iF hiF
          apply hasTwoLocalMin_of_rotate kN hkN_lt
          have hnx_last : nextIdx C₁.verts.length (C₁.verts.length - 1) = 0 := by
            dsimp [nextIdx]; simp only [show ¬ (C₁.verts.length - 1 + 1 < C₁.verts.length) by omega, ↓reduceIte]
          have hlastF' : isF1Edge inH vtype (C₁.verts[C₁.verts.length - 1]'(by omega)) (C₁.verts[0]'hC1_pos) = true := by
            have e0 : C₁.verts[nextIdx C₁.verts.length (C₁.verts.length - 1)]'(nextIdx_lt hC1_pos) = C₁.verts[0]'hC1_pos :=
              getElem_congr_idx (nextIdx_lt hC1_pos) hC1_pos hnx_last
            rw [← e0]; exact hC1_lastF
          have hlastF_b := hlastF'
          simp only [isF1Edge, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hlastF_b
          rcases hlastF_b with ⟨⟨hLf, h0t⟩, h0_1⟩ | ⟨⟨h0f, hLt⟩, hL_1⟩
          · exact h_orient C₁ hL1 hlastF' hLf h0t h0_1
          · apply hasTwoLocalMin_of_reverse
            have hC2_eq : C₁.reverse.verts.length = C₁.verts.length := C₁.reverse_length
            have hL2 : C₁.reverse.verts.length = C.verts.length := by rw [hC2_eq, hL1]
            have hC2_len' : 3 ≤ C₁.reverse.verts.length := C₁.reverse.len_ge
            have hrev_len : C₁.verts.reverse.length = C₁.verts.length := List.length_reverse
            have hL2_last : C₁.reverse.verts[C₁.reverse.verts.length - 1]'(by omega) = C₁.verts[0]'hC1_pos := by
              change C₁.verts.reverse[C₁.reverse.verts.length - 1]'(by rw [hC2_eq, hrev_len]; omega) = _
              rw [List.getElem_reverse]; exact getElem_congr_idx (by omega) hC1_pos (by rw [hC2_eq]; omega)
            have hL2_0 : C₁.reverse.verts[0]'(by omega) = C₁.verts[C₁.verts.length - 1]'(by omega) := by
              change C₁.verts.reverse[0]'(by rw [hrev_len]; omega) = _
              rw [List.getElem_reverse]; exact getElem_congr_idx (by omega) (by omega) (by omega)
            refine h_orient C₁.reverse hL2 ?_ ?_ ?_ ?_
            · rw [hL2_last, hL2_0, isF1Edge_symm]; exact hlastF'
            · rw [hL2_last]; exact h0f
            · rw [hL2_0]; exact hLt
            · rw [hL2_0]; exact hL_1
        -- Prove `HasTwoLocalMin C₂ φ` in the canonical orientation (`verts[L - 1] ∈ V_ext`, `verts[0] ∈ V₁`):
        intro C₂ hL2 hF_last ha_out hw1_in hw1_t1
        have hC2_len : 3 ≤ C₂.verts.length := C₂.len_ge
        have hC2_pos : 0 < C₂.verts.length := by omega
        -- Notice `edge 0` of `C₂` MUST be in `E(H)` (not `F₁` because `verts[0]` already has ext neighbor `verts[L - 1]`, not `G₁` because `verts[0] ∈ V₁`).
        have hC2_0_notF : isF1Edge inH vtype (C₂.verts[0]'(by omega)) (C₂.verts[1]'(by omega)) = false := by
          cases hf0 : isF1Edge inH vtype (C₂.verts[0]'(by omega)) (C₂.verts[1]'(by omega))
          · rfl
          · exfalso
            have hf0' := hf0
            simp only [isF1Edge, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hf0'
            rcases hf0' with ⟨⟨h0f, _⟩, _⟩ | ⟨⟨h1f, _⟩, _⟩
            · rw [hw1_in] at h0f; contradiction
            · have heq := hswell.t1_le1_ext (C₂.verts[0]'(by omega)) (C₂.verts[C₂.verts.length - 1]'(by omega)) (C₂.verts[1]'(by omega))
                hw1_in hw1_t1 ha_out h1f (C₂.close_adj hC2_pos) (G.symm (isAdjChain_get C₂.adjChain 0 (by omega)))
              have := nodup_getElem_inj C₂.nodup (by omega) (by omega) heq; omega
        have hC2_0_H : H.adj (C₂.verts[0]'(by omega)) (C₂.verts[1]'(by omega)) := by
          rcases classify (isAdjChain_get C₂.adjChain 0 (by omega)) with hf | hg | hh
          · rw [hC2_0_notF] at hf; contradiction
          · exfalso; have := hg.1; simp only [inG1, hw1_in, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
            revert this hw1_t1; intro h2 h1; rw [h1] at h2; revert h2; decide
          · exact hh
        -- First local minimum lies in the terminal `F₁`-run (`{L - 1}` or `{L - 2, L - 1}`):
        have h_end_min : ∃ m₂, ∃ hm2 : m₂ < C₂.verts.length,
            (C₂.verts.length - 2 ≤ m₂) ∧
            (isF1Edge inH vtype (C₂.verts[C₂.verts.length - 2]'(by omega)) (C₂.verts[C₂.verts.length - 1]'(by omega)) = false →
              m₂ = C₂.verts.length - 1) ∧
            C₂.IsLocalMin φ m₂ hm2 := by
          have hnx_last : nextIdx C₂.verts.length (C₂.verts.length - 1) = 0 := by
            dsimp [nextIdx]; simp only [show ¬ (C₂.verts.length - 1 + 1 < C₂.verts.length) by omega, ↓reduceIte]
          have hnx_prev : nextIdx C₂.verts.length (C₂.verts.length - 2) = C₂.verts.length - 1 := by
            dsimp [nextIdx]; simp only [show C₂.verts.length - 2 + 1 < C₂.verts.length by omega, ↓reduceIte]; omega
          cases hf_prev : isF1Edge inH vtype (C₂.verts[C₂.verts.length - 2]'(by omega)) (C₂.verts[C₂.verts.length - 1]'(by omega))
          · -- `edge (L - 2)` is NOT `F₁`, so `L - 1` alone is a local minimum!
            refine ⟨C₂.verts.length - 1, by omega, by omega, fun _ => rfl, ?_, ?_⟩
            · have hp : prevIdx C₂.verts.length (C₂.verts.length - 1) = C₂.verts.length - 2 := by
                dsimp [prevIdx]; simp only [show C₂.verts.length - 1 ≠ 0 by omega, ↓reduceIte]; omega
              rw [C₂.edgeLabel_congr φ (prevIdx_lt hC2_pos (by omega)) (by omega) hp]
              dsimp [SimpleCycle.edgeLabel]
              rw [getElem_congr_idx (nextIdx_lt hC2_pos) hC2_pos hnx_last,
                  getElem_congr_idx (nextIdx_lt hC2_pos) (by omega) hnx_prev]
              have e21 : C₂.verts[C₂.verts.length - 2 + 1]'(by omega) =
                  C₂.verts[C₂.verts.length - 1]'(by omega) := getElem_congr_idx _ _ (by omega)
              rcases classify (isAdjChain_get C₂.adjChain (C₂.verts.length - 2) (by omega)) with hf | hg | hh
              · rw [e21] at hf; rw [hf_prev] at hf; contradiction
              · rw [e21] at hg; exact hF_lt_G1 _ _ _ _ hF_last hg.1 hg.2
              · rw [e21] at hh; exact hF_lt_H _ _ _ _ hF_last hh
            · rw [C₂.edgeLabel_congr φ (nextIdx_lt hC2_pos) hC2_pos hnx_last]
              have hnx_0 : nextIdx C₂.verts.length 0 = 1 := by
                dsimp [nextIdx]; simp only [show (0 : Nat) + 1 < C₂.verts.length by omega, ↓reduceIte]
              dsimp [SimpleCycle.edgeLabel]
              rw [getElem_congr_idx (nextIdx_lt hC2_pos) hC2_pos hnx_last,
                  getElem_congr_idx (nextIdx_lt hC2_pos) (by omega) hnx_0]
              exact hF_lt_H _ _ _ _ hF_last hC2_0_H
          · -- `edge (L - 2)` IS `F₁`, so `edge (L - 3)` is NOT `F₁` (`verts[L - 2] ∈ V₁`, `L ≥ 4` since `edge 0 ∈ E(H)`!).
            have hL4 : 4 ≤ C₂.verts.length := by
              rcases Nat.lt_or_ge C₂.verts.length 4 with hlt4 | hge4
              · exfalso
                have h3 : C₂.verts.length = 3 := by omega
                have h1_eq : C₂.verts[1]'(by omega) = C₂.verts[C₂.verts.length - 2]'(by omega) :=
                  getElem_congr_idx _ _ (by omega)
                have h2_eq : C₂.verts[2]'(by omega) = C₂.verts[C₂.verts.length - 1]'(by omega) :=
                  getElem_congr_idx _ _ (by omega)
                have hf_12 : isF1Edge inH vtype (C₂.verts[1]'(by omega)) (C₂.verts[2]'(by omega)) = true := by
                  rw [h1_eq, h2_eq]; exact hf_prev
                have ha_out2 : inH (C₂.verts[2]'(by omega)) = false := by rw [h2_eq]; exact ha_out
                simp only [isF1Edge, ha_out2, Bool.not_false, Bool.true_and,
                  Bool.and_false, Bool.false_and, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hf_12
                have hw01_ne : C₂.verts[0]'(by omega) ≠ C₂.verts[1]'(by omega) := fun h => by
                  have := nodup_getElem_inj C₂.nodup (by omega) (by omega) h; omega
                have hadj20 : G.adj (C₂.verts[2]'(by omega)) (C₂.verts[0]'(by omega)) := by
                  rw [h2_eq]; exact C₂.close_adj hC2_pos
                have hadj21 : G.adj (C₂.verts[2]'(by omega)) (C₂.verts[1]'(by omega)) := by
                  have h := G.symm (isAdjChain_get C₂.adjChain 1 (by omega))
                  exact getElem_congr_idx _ _ (by omega : 1 + 1 = 2) ▸ h
                let Q := [C₂.verts[0]'(by omega), C₂.verts[1]'(by omega)]
                have hQ : IsSimpleVPath H Q := by
                  refine ⟨Nat.le_refl _, ?_, ?_⟩
                  · exact List.nodup_cons.mpr ⟨fun h => hw01_ne (List.mem_singleton.mp h),
                      List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
                  · apply isAdjChain_of_get (List.cons_ne_nil _ _)
                    intro iq hiq
                    have hiq0 : iq = 0 := by change iq + 1 < 2 at hiq; omega
                    subst hiq0; exact hC2_0_H
                obtain ⟨i_q, hi_q, _⟩ :=
                  hblk (C₂.verts[2]'(by omega)) (C₂.verts[0]'(by omega)) (C₂.verts[1]'(by omega))
                    Q hQ (List.cons_ne_nil _ _) ha_out2 hw1_in hf_12.1 hw1_t1 hf_12.2 hw01_ne hadj20 hadj21 rfl rfl
                have hq_len : Q.length = 2 := rfl
                omega
              · exact hge4
            have hL3_notF : isF1Edge inH vtype (C₂.verts[C₂.verts.length - 3]'(by omega)) (C₂.verts[C₂.verts.length - 2]'(by omega)) = false := by
              cases hf3 : isF1Edge inH vtype (C₂.verts[C₂.verts.length - 3]'(by omega)) (C₂.verts[C₂.verts.length - 2]'(by omega))
              · rfl
              · exfalso
                have hf_prev' := hf_prev
                simp only [isF1Edge, ha_out, Bool.not_false, Bool.true_and,
                  Bool.and_false, Bool.false_and, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hf_prev'
                have hf3' := hf3
                simp only [isF1Edge, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hf3'
                have e21 : C₂.verts[C₂.verts.length - 2 + 1]'(by omega) =
                    C₂.verts[C₂.verts.length - 1]'(by omega) := getElem_congr_idx _ _ (by omega)
                have e32 : C₂.verts[C₂.verts.length - 3 + 1]'(by omega) =
                    C₂.verts[C₂.verts.length - 2]'(by omega) := getElem_congr_idx _ _ (by omega)
                rcases hf3' with ⟨⟨h3f, _⟩, _⟩ | ⟨⟨h2f, _⟩, _⟩
                · have hadj1 : G.adj (C₂.verts[C₂.verts.length - 1]'(by omega)) (C₂.verts[C₂.verts.length - 2]'(by omega)) := by
                    have h := isAdjChain_get C₂.adjChain (C₂.verts.length - 2) (by omega)
                    rw [e21] at h; exact G.symm h
                  have hadj2 : G.adj (C₂.verts[C₂.verts.length - 3]'(by omega)) (C₂.verts[C₂.verts.length - 2]'(by omega)) := by
                    have h := isAdjChain_get C₂.adjChain (C₂.verts.length - 3) (by omega)
                    rw [e32] at h; exact h
                  have heq := hswell.t1_le1_ext (C₂.verts[C₂.verts.length - 2]'(by omega))
                    (C₂.verts[C₂.verts.length - 1]'(by omega)) (C₂.verts[C₂.verts.length - 3]'(by omega))
                    hf_prev'.1 hf_prev'.2 ha_out h3f hadj1 hadj2
                  have := nodup_getElem_inj C₂.nodup (by omega) (by omega) heq; omega
                · rw [hf_prev'.1] at h2f; contradiction
            have hL3_nonF_lt : C₂.edgeLabel φ (C₂.verts.length - 2) (by omega) <
                C₂.edgeLabel φ (C₂.verts.length - 3) (by omega) ∧
                C₂.edgeLabel φ (C₂.verts.length - 1) (by omega) <
                C₂.edgeLabel φ (C₂.verts.length - 3) (by omega) := by
              have hnx3 : nextIdx C₂.verts.length (C₂.verts.length - 3) = C₂.verts.length - 2 := by
                have hlt3 : C₂.verts.length - 3 + 1 < C₂.verts.length := by
                  rw [sub_three_add_one hC2_len]; exact Nat.sub_lt hC2_pos (by decide)
                exact (nextIdx_of_lt hlt3).trans (sub_three_add_one hC2_len)
              rw [cycle_edgeLabel_eq_of_next C₂ φ (by omega) (by omega) hnx_prev,
                  cycle_edgeLabel_eq_of_next C₂ φ (by omega) hC2_pos hnx_last,
                  cycle_edgeLabel_eq_of_next C₂ φ (by omega) (by omega) hnx3]
              have e32 : C₂.verts[C₂.verts.length - 3 + 1]'(by omega) =
                  C₂.verts[C₂.verts.length - 2]'(by omega) := getElem_congr_idx _ _ (by omega)
              rcases classify (isAdjChain_get C₂.adjChain (C₂.verts.length - 3) (by omega)) with hf | hg | hh
              · rw [e32] at hf; rw [hL3_notF] at hf; contradiction
              · rw [e32] at hg
                exact ⟨hF_lt_G1 _ _ _ _ hf_prev hg.1 hg.2, hF_lt_G1 _ _ _ _ hF_last hg.1 hg.2⟩
              · rw [e32] at hh
                exact ⟨hF_lt_H _ _ _ _ hf_prev hh, hF_lt_H _ _ _ _ hF_last hh⟩
            have h_lt_0 : C₂.edgeLabel φ (C₂.verts.length - 1) (by omega) < C₂.edgeLabel φ 0 hC2_pos := by
              have hnx_0 : nextIdx C₂.verts.length 0 = 1 := by
                dsimp [nextIdx]; simp only [show (0 : Nat) + 1 < C₂.verts.length by omega, ↓reduceIte]
              dsimp [SimpleCycle.edgeLabel]
              rw [getElem_congr_idx (nextIdx_lt hC2_pos) hC2_pos hnx_last,
                  getElem_congr_idx (nextIdx_lt hC2_pos) (by omega) hnx_0]
              exact hF_lt_H _ _ _ _ hF_last hC2_0_H
            have hne_pair : C₂.edgeLabel φ (C₂.verts.length - 2) (by omega) ≠
                C₂.edgeLabel φ (C₂.verts.length - 1) (by omega) := fun h => by
              have heq := C₂.edgeLabel_inj φ (C₂.verts.length - 2) (C₂.verts.length - 1) (by omega) (by omega) h
              omega
            by_cases hcmp : C₂.edgeLabel φ (C₂.verts.length - 2) (by omega) <
                C₂.edgeLabel φ (C₂.verts.length - 1) (by omega)
            · refine ⟨C₂.verts.length - 2, by omega, by omega, fun h => False.elim (Bool.false_ne_true (h.symm.trans hf_prev)), ?_, ?_⟩
              · have hp : prevIdx C₂.verts.length (C₂.verts.length - 2) = C₂.verts.length - 3 := by
                  dsimp [prevIdx]; simp only [show C₂.verts.length - 2 ≠ 0 by omega, ↓reduceIte]; omega
                rw [C₂.edgeLabel_congr φ (prevIdx_lt hC2_pos (by omega)) (by omega) hp]; exact hL3_nonF_lt.1
              · rw [C₂.edgeLabel_congr φ (nextIdx_lt hC2_pos) (by omega) hnx_prev]; exact hcmp
            · refine ⟨C₂.verts.length - 1, by omega, by omega, fun h => False.elim (Bool.false_ne_true (h.symm.trans hf_prev)), ?_, ?_⟩
              · have hp : prevIdx C₂.verts.length (C₂.verts.length - 1) = C₂.verts.length - 2 := by
                  dsimp [prevIdx]; simp only [show C₂.verts.length - 1 ≠ 0 by omega, ↓reduceIte]; omega
                rw [C₂.edgeLabel_congr φ (prevIdx_lt hC2_pos (by omega)) (by omega) hp]; omega
              · rw [C₂.edgeLabel_congr φ (nextIdx_lt hC2_pos) hC2_pos hnx_last]; exact h_lt_0
        obtain ⟨m₂, hm2, hm2_ge, hm2_eq, hm2_loc⟩ := h_end_min
        -- Now find a SECOND local minimum `m₁ < m₂`!
        by_cases hex_earlier_F : ∃ j, ∃ hj : j < C₂.verts.length - 2,
            isF1Edge inH vtype (C₂.verts[j]'(by omega)) (C₂.verts[j + 1]'(by omega)) = true
        · obtain ⟨j₀, hj₀, hj₀_F⟩ := hex_earlier_F
          obtain ⟨j, hj1, hj2, hj_F, hj_min⟩ :=
            first_idx (fun idx => if hidx : idx + 1 < C₂.verts.length then
              isF1Edge inH vtype (C₂.verts[idx]'(Nat.lt_of_succ_lt hidx)) (C₂.verts[idx + 1]'hidx) else false)
              1 j₀ (by
                rcases Nat.eq_zero_or_pos j₀ with rfl | hpos
                · exfalso; rw [hC2_0_notF] at hj₀_F; contradiction
                · exact hpos)
              (by
                have hlt : j₀ + 1 < C₂.verts.length := by omega
                change (if hidx : j₀ + 1 < C₂.verts.length then
                  isF1Edge inH vtype (C₂.verts[j₀]'(Nat.lt_of_succ_lt hidx)) (C₂.verts[j₀ + 1]'hidx) else false) = true
                simp only [hlt, ↓reduceDIte]
                exact hj₀_F)
          have hj_lt : j < C₂.verts.length - 2 := by omega
          have hj_F' : isF1Edge inH vtype (C₂.verts[j]'(by omega)) (C₂.verts[j + 1]'(by omega)) = true := by
            simp only [show j + 1 < C₂.verts.length by omega, ↓reduceDIte] at hj_F; exact hj_F
          have hjm_notF : isF1Edge inH vtype (C₂.verts[j - 1]'(by omega)) (C₂.verts[j]'(by omega)) = false := by
            have ej : C₂.verts[j - 1 + 1]'(by omega) = C₂.verts[j]'(by omega) := getElem_congr_idx _ _ (by omega)
            rcases Nat.eq_or_lt_of_le hj1 with hj_1 | hj_gt
            · have e0 : C₂.verts[0]'(by omega) = C₂.verts[j - 1]'(by omega) := getElem_congr_idx _ _ (by omega)
              have e1 : C₂.verts[1]'(by omega) = C₂.verts[j]'(by omega) := getElem_congr_idx _ _ (by omega)
              rw [← e0, ← e1]; exact hC2_0_notF
            · have hf := hj_min (j - 1) (by omega) (by omega)
              simp only [show j - 1 + 1 < C₂.verts.length by omega, ↓reduceDIte] at hf
              rw [ej] at hf; exact hf
          have hjm_lt : C₂.edgeLabel φ j (by omega) < C₂.edgeLabel φ (j - 1) (by omega) := by
            have hnx_j : nextIdx C₂.verts.length j = j + 1 := by
              dsimp [nextIdx]; simp only [show j + 1 < C₂.verts.length by omega, ↓reduceIte]
            have hnx_jm : nextIdx C₂.verts.length (j - 1) = j := by
              dsimp [nextIdx]; simp only [show j - 1 + 1 < C₂.verts.length by omega, ↓reduceIte]; omega
            rw [cycle_edgeLabel_eq_of_next C₂ φ (by omega) (by omega) hnx_j,
                cycle_edgeLabel_eq_of_next C₂ φ (by omega) (by omega) hnx_jm]
            have ej : C₂.verts[j - 1 + 1]'(by omega) = C₂.verts[j]'(by omega) := getElem_congr_idx _ _ (by omega)
            rcases classify (isAdjChain_get C₂.adjChain (j - 1) (by omega)) with hf | hg | hh
            · rw [ej] at hf; rw [hjm_notF] at hf; contradiction
            · rw [ej] at hg; exact hF_lt_G1 _ _ _ _ hj_F' hg.1 hg.2
            · rw [ej] at hh; exact hF_lt_H _ _ _ _ hj_F' hh
          cases hj_nx_F : isF1Edge inH vtype (C₂.verts[j + 1]'(by omega)) (C₂.verts[j + 2]'(by omega))
          · -- `j + 1` is NOT `F₁`, so `j` is local min (`j < L - 2 ≤ m₂`)!
            have hj_nx_lt : C₂.edgeLabel φ j (by omega) < C₂.edgeLabel φ (j + 1) (by omega) := by
              have hnx_j : nextIdx C₂.verts.length j = j + 1 := by
                dsimp [nextIdx]; simp only [show j + 1 < C₂.verts.length by omega, ↓reduceIte]
              have hnx_jn : nextIdx C₂.verts.length (j + 1) = j + 2 := by
                dsimp [nextIdx]; simp only [show j + 1 + 1 < C₂.verts.length by omega, ↓reduceIte]
              rw [cycle_edgeLabel_eq_of_next C₂ φ (by omega) (by omega) hnx_j,
                  cycle_edgeLabel_eq_of_next C₂ φ (by omega) (by omega) hnx_jn]
              have ej2 : C₂.verts[j + 1 + 1]'(by omega) = C₂.verts[j + 2]'(by omega) := getElem_congr_idx _ _ (by omega)
              rcases classify (isAdjChain_get C₂.adjChain (j + 1) (by omega)) with hf | hg | hh
              · rw [ej2] at hf; rw [hj_nx_F] at hf; contradiction
              · rw [ej2] at hg; exact hF_lt_G1 _ _ _ _ hj_F' hg.1 hg.2
              · rw [ej2] at hh; exact hF_lt_H _ _ _ _ hj_F' hh
            refine ⟨j, m₂, by omega, hm2, by omega, ⟨?_, ?_⟩, hm2_loc⟩
            · have hp : prevIdx C₂.verts.length j = j - 1 := by
                dsimp [prevIdx]; simp only [show j ≠ 0 by omega, ↓reduceIte]
              rw [C₂.edgeLabel_congr φ (prevIdx_lt hC2_pos (by omega)) (by omega) hp]; exact hjm_lt
            · have hn : nextIdx C₂.verts.length j = j + 1 := by
                dsimp [nextIdx]; simp only [show j + 1 < C₂.verts.length by omega, ↓reduceIte]
              rw [C₂.edgeLabel_congr φ (nextIdx_lt hC2_pos) (by omega) hn]; exact hj_nx_lt
          · -- `j + 1` IS `F₁`: note `j + 1 < L - 2` (cannot hit `L - 2` because 3 consecutive `F₁` edges is impossible!)
            have hj1_lt : j + 1 < C₂.verts.length - 2 := by
              rcases Nat.lt_or_ge (j + 1) (C₂.verts.length - 2) with hlt | hge
              · exact hlt
              · exfalso
                have hj_eq : j + 1 = C₂.verts.length - 2 := by omega
                have hf_pre : isF1Edge inH vtype (C₂.verts[C₂.verts.length - 2]'(by omega))
                    (C₂.verts[C₂.verts.length - 1]'(by omega)) = true := by
                  have e1 : C₂.verts[C₂.verts.length - 2]'(by omega) = C₂.verts[j + 1]'(by omega) :=
                    getElem_congr_idx _ _ hj_eq.symm
                  have e2 : C₂.verts[C₂.verts.length - 1]'(by omega) = C₂.verts[j + 2]'(by omega) :=
                    getElem_congr_idx _ _ (by omega)
                  rw [e1, e2]; exact hj_nx_F
                have hf_pre' := hf_pre
                simp only [isF1Edge, ha_out, Bool.not_false, Bool.true_and,
                  Bool.and_false, Bool.false_and, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hf_pre'
                have hj_F'' := hj_F'
                simp only [isF1Edge, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hj_F''
                have e1 : C₂.verts[j + 1]'(by omega) = C₂.verts[C₂.verts.length - 2]'(by omega) :=
                  getElem_congr_idx _ _ hj_eq
                rcases hj_F'' with ⟨⟨hjf, h1t⟩, h1_1⟩ | ⟨⟨h1f, _⟩, _⟩
                · have hadj1 := isAdjChain_get C₂.adjChain j (by omega)
                  have hadj2 : G.adj (C₂.verts[C₂.verts.length - 1]'(by omega)) (C₂.verts[j + 1]'(by omega)) := by
                    have h := isAdjChain_get C₂.adjChain (C₂.verts.length - 2) (by omega)
                    rw [← e1] at h
                    have e2 : C₂.verts[C₂.verts.length - 2 + 1]'(by omega) = C₂.verts[C₂.verts.length - 1]'(by omega) :=
                      getElem_congr_idx _ _ (by omega)
                    rw [e2] at h; exact G.symm h
                  have heq := hswell.t1_le1_ext (C₂.verts[j + 1]'(by omega))
                    (C₂.verts[j]'(by omega)) (C₂.verts[C₂.verts.length - 1]'(by omega))
                    h1t h1_1 hjf ha_out hadj1 hadj2
                  have := nodup_getElem_inj C₂.nodup (by omega) (by omega) heq
                  omega
                · rw [e1, hf_pre'.1] at h1f; exact Bool.false_ne_true h1f.symm
            -- Also `j + 2` cannot be `F₁`, because `j, j + 1` already has `verts[j+1] ∈ V_ext` and `verts[j+2] ∈ V₁`!
            have hj2_notF : isF1Edge inH vtype (C₂.verts[j + 2]'(by omega)) (C₂.verts[j + 3]'(by omega)) = false := by
              cases hf2 : isF1Edge inH vtype (C₂.verts[j + 2]'(by omega)) (C₂.verts[j + 3]'(by omega))
              · rfl
              · exfalso
                have hjF1 := hj_F'; have hjF2 := hj_nx_F; have hjF3 := hf2
                simp only [isF1Edge, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hjF1 hjF2 hjF3
                rcases hjF2 with ⟨⟨h1f, h2t⟩, h2_1⟩ | ⟨⟨h2f, h1t⟩, h1_1⟩
                · rcases hjF3 with ⟨⟨h2f, _⟩, _⟩ | ⟨⟨h3f, _⟩, _⟩
                  · rw [h2t] at h2f; contradiction
                  · have heq := hswell.t1_le1_ext (C₂.verts[j + 2]'(by omega)) (C₂.verts[j + 1]'(by omega)) (C₂.verts[j + 3]'(by omega))
                      h2t h2_1 h1f h3f (isAdjChain_get C₂.adjChain (j + 1) (by omega)) (G.symm (isAdjChain_get C₂.adjChain (j + 2) (by omega)))
                    have := nodup_getElem_inj C₂.nodup (by omega) (by omega) heq; omega
                · rcases hjF1 with ⟨⟨hjf, _⟩, _⟩ | ⟨⟨h1f, _⟩, _⟩
                  · have heq := hswell.t1_le1_ext (C₂.verts[j + 1]'(by omega)) (C₂.verts[j]'(by omega)) (C₂.verts[j + 2]'(by omega))
                      h1t h1_1 hjf h2f (isAdjChain_get C₂.adjChain j (by omega)) (G.symm (isAdjChain_get C₂.adjChain (j + 1) (by omega)))
                    have := nodup_getElem_inj C₂.nodup (by omega) (by omega) heq; omega
                  · rw [h1t] at h1f; contradiction
            have hj2_lt_pair : C₂.edgeLabel φ j (by omega) < C₂.edgeLabel φ (j + 2) (by omega) ∧
                C₂.edgeLabel φ (j + 1) (by omega) < C₂.edgeLabel φ (j + 2) (by omega) := by
              have hnx_j : nextIdx C₂.verts.length j = j + 1 := by dsimp [nextIdx]; simp only [show j + 1 < C₂.verts.length by omega, ↓reduceIte]
              have hnx_j1 : nextIdx C₂.verts.length (j + 1) = j + 2 := by dsimp [nextIdx]; simp only [show j + 1 + 1 < C₂.verts.length by omega, ↓reduceIte]
              have hnx_j2 : nextIdx C₂.verts.length (j + 2) = j + 3 := by dsimp [nextIdx]; simp only [show j + 2 + 1 < C₂.verts.length by omega, ↓reduceIte]
              rw [cycle_edgeLabel_eq_of_next C₂ φ (by omega) (by omega) hnx_j,
                  cycle_edgeLabel_eq_of_next C₂ φ (by omega) (by omega) hnx_j1,
                  cycle_edgeLabel_eq_of_next C₂ φ (by omega) (by omega) hnx_j2]
              have ej3 : C₂.verts[j + 2 + 1]'(by omega) = C₂.verts[j + 3]'(by omega) := getElem_congr_idx _ _ (by omega)
              rcases classify (isAdjChain_get C₂.adjChain (j + 2) (by omega)) with hf | hg | hh
              · rw [ej3] at hf; rw [hj2_notF] at hf; contradiction
              · rw [ej3] at hg; exact ⟨hF_lt_G1 _ _ _ _ hj_F' hg.1 hg.2, hF_lt_G1 _ _ _ _ hj_nx_F hg.1 hg.2⟩
              · rw [ej3] at hh; exact ⟨hF_lt_H _ _ _ _ hj_F' hh, hF_lt_H _ _ _ _ hj_nx_F hh⟩
            have hj1_lt_jm : C₂.edgeLabel φ (j + 1) (by omega) < C₂.edgeLabel φ (j - 1) (by omega) := by
              have hnx_j1 : nextIdx C₂.verts.length (j + 1) = j + 2 := by dsimp [nextIdx]; simp only [show j + 1 + 1 < C₂.verts.length by omega, ↓reduceIte]
              have hnx_jm : nextIdx C₂.verts.length (j - 1) = j := by dsimp [nextIdx]; simp only [show j - 1 + 1 < C₂.verts.length by omega, ↓reduceIte]; omega
              rw [cycle_edgeLabel_eq_of_next C₂ φ (by omega) (by omega) hnx_j1,
                  cycle_edgeLabel_eq_of_next C₂ φ (by omega) (by omega) hnx_jm]
              have ej : C₂.verts[j - 1 + 1]'(by omega) = C₂.verts[j]'(by omega) := getElem_congr_idx _ _ (by omega)
              rcases classify (isAdjChain_get C₂.adjChain (j - 1) (by omega)) with hf | hg | hh
              · rw [ej] at hf; rw [hjm_notF] at hf; contradiction
              · rw [ej] at hg; exact hF_lt_G1 _ _ _ _ hj_nx_F hg.1 hg.2
              · rw [ej] at hh; exact hF_lt_H _ _ _ _ hj_nx_F hh
            have hne_j : C₂.edgeLabel φ j (by omega) ≠ C₂.edgeLabel φ (j + 1) (by omega) := fun h => by
              have heq := C₂.edgeLabel_inj φ j (j + 1) (by omega) (by omega) h; omega
            by_cases hcmp : C₂.edgeLabel φ j (by omega) < C₂.edgeLabel φ (j + 1) (by omega)
            · refine ⟨j, m₂, by omega, hm2, by omega, ⟨?_, ?_⟩, hm2_loc⟩
              · have hp : prevIdx C₂.verts.length j = j - 1 := by dsimp [prevIdx]; simp only [show j ≠ 0 by omega, ↓reduceIte]
                rw [C₂.edgeLabel_congr φ (prevIdx_lt hC2_pos (by omega)) (by omega) hp]; exact hjm_lt
              · have hn : nextIdx C₂.verts.length j = j + 1 := by dsimp [nextIdx]; simp only [show j + 1 < C₂.verts.length by omega, ↓reduceIte]
                rw [C₂.edgeLabel_congr φ (nextIdx_lt hC2_pos) (by omega) hn]; exact hcmp
            · refine ⟨j + 1, m₂, by omega, hm2, by omega, ⟨?_, ?_⟩, hm2_loc⟩
              · have hp : prevIdx C₂.verts.length (j + 1) = j := by dsimp [prevIdx]
                rw [C₂.edgeLabel_congr φ (prevIdx_lt hC2_pos (by omega)) (by omega) hp]; omega
              · have hn : nextIdx C₂.verts.length (j + 1) = j + 2 := by dsimp [nextIdx]; simp only [show j + 1 + 1 < C₂.verts.length by omega, ↓reduceIte]
                rw [C₂.edgeLabel_congr φ (nextIdx_lt hC2_pos) (by omega) hn]; exact hj2_lt_pair.2
        · -- No `F₁`-edge in `0 .. L - 3`!
          have h_no_F1_early : ∀ j (hj : j < C₂.verts.length - 2),
              isF1Edge inH vtype (C₂.verts[j]'(by omega)) (C₂.verts[j + 1]'(by omega)) = false := by
            intro j hj
            cases hf : isF1Edge inH vtype (C₂.verts[j]'(by omega)) (C₂.verts[j + 1]'(by omega))
            · rfl
            · exfalso; exact hex_earlier_F ⟨j, hj, hf⟩
          cases hf_prev : isF1Edge inH vtype (C₂.verts[C₂.verts.length - 2]'(by omega)) (C₂.verts[C₂.verts.length - 1]'(by omega))
          · -- Subcase: `edge (L - 2) ∉ F₁`, so `edge (L - 2) ∈ E(G₁)`! (`m₂ = L - 1`)
            have hm2_eq_L : m₂ = C₂.verts.length - 1 := hm2_eq hf_prev
            have hL2_G1 : inG1 inH vtype (C₂.verts[C₂.verts.length - 2]'(by omega)) = true ∧
                inG1 inH vtype (C₂.verts[nextIdx C₂.verts.length (C₂.verts.length - 2)]'(nextIdx_lt hC2_pos)) = true := by
              have hnx : nextIdx C₂.verts.length (C₂.verts.length - 2) = C₂.verts.length - 1 := by
                dsimp [nextIdx]; simp only [show C₂.verts.length - 2 + 1 < C₂.verts.length by omega, ↓reduceIte]; omega
              have hnotH : ¬ H.adj (C₂.verts[C₂.verts.length - 2]'(by omega)) (C₂.verts[C₂.verts.length - 1]'(by omega)) := fun h => by
                have := (hswell.h_sub _ _ h).2.1; rw [ha_out] at this; exact Bool.false_ne_true this
              exact edge_isG1_of_not_F1 (C₂.verts.length - 2) (by omega)
                (by rw [getElem_congr_idx (nextIdx_lt hC2_pos) (by omega) hnx, hf_prev]; exact Bool.false_ne_true)
                (by rw [getElem_congr_idx (nextIdx_lt hC2_pos) (by omega) hnx]; exact hnotH)
            have hL2_nonH : ¬ H.adj (C₂.verts[C₂.verts.length - 2]'(by omega)) (C₂.verts[C₂.verts.length - 1]'(by omega)) :=
              fun h => by have := (hswell.h_sub _ _ h).2.1; rw [ha_out] at this; exact Bool.false_ne_true this
            obtain ⟨b, hb1, hble, hb_nonH, hb_min⟩ :=
              first_idx (fun idx => if hidx : idx + 1 < C₂.verts.length then
                !(adjBool H (C₂.verts[idx]'(Nat.lt_of_succ_lt hidx)) (C₂.verts[idx + 1]'hidx)) else false)
                1 (C₂.verts.length - 2) (by omega)
                (by
                  have hlt : C₂.verts.length - 2 + 1 < C₂.verts.length := by omega
                  change (if hidx : C₂.verts.length - 2 + 1 < C₂.verts.length then
                    !(adjBool H (C₂.verts[C₂.verts.length - 2]'(Nat.lt_of_succ_lt hidx)) (C₂.verts[C₂.verts.length - 2 + 1]'hidx)) else false) = true
                  simp only [hlt, ↓reduceDIte, Bool.not_eq_true', adjBool_false]
                  have e21 : C₂.verts[C₂.verts.length - 2 + 1]'(by omega) = C₂.verts[C₂.verts.length - 1]'(by omega) :=
                    getElem_congr_idx _ _ (by omega)
                  rw [e21]; exact hL2_nonH)
            have hb_lt : b < C₂.verts.length := by omega
            have hb_H_prev : ∀ t (ht : t < b), H.adj (C₂.verts[t]'(by omega)) (C₂.verts[t + 1]'(by omega)) := by
              intro t ht
              rcases Nat.eq_zero_or_pos t with rfl | hpos
              · exact hC2_0_H
              · have hf := hb_min t hpos ht
                simp only [show t + 1 < C₂.verts.length by omega, ↓reduceDIte, Bool.not_eq_false',
                  adjBool_true] at hf; exact hf
            have hb_notH : ¬ H.adj (C₂.verts[b]'hb_lt) (C₂.verts[b + 1]'(by omega)) := by
              simp only [show b + 1 < C₂.verts.length by omega, ↓reduceDIte, Bool.not_eq_true',
                adjBool_false] at hb_nonH
              exact hb_nonH
            have hb_G1 : inG1 inH vtype (C₂.verts[b]'hb_lt) = true ∧
                inG1 inH vtype (C₂.verts[nextIdx C₂.verts.length b]'(nextIdx_lt hC2_pos)) = true := by
              have hnx : nextIdx C₂.verts.length b = b + 1 := by
                dsimp [nextIdx]; simp only [show b + 1 < C₂.verts.length by omega, ↓reduceIte]
              rcases Nat.lt_or_eq_of_le hble with hblt | rfl
              · exact edge_isG1_of_not_F1 b hb_lt
                  (by rw [getElem_congr_idx (nextIdx_lt hC2_pos) (by omega) hnx, h_no_F1_early b hblt]; exact Bool.false_ne_true)
                  (by rw [getElem_congr_idx (nextIdx_lt hC2_pos) (by omega) hnx]; exact hb_notH)
              · exact hL2_G1
            obtain ⟨r, hr, _, hrb, hrmin⟩ := min_V1_H_arc C₂ b hb1 hb_lt hw1_in hw1_t1 hb_H_prev hb_G1
            exact ⟨r, m₂, hr, hm2, by omega, hrmin, hm2_loc⟩
          · -- Subcase: `edge (L - 2) ∈ F₁`! Either `0 .. L - 3` are all `E(H)` (`HasBlockInteriorMin`), or first non-`H` edge `b < L - 2` is `E(G₁)` (`min_V1_H_arc`)!
            have hf_prev' := hf_prev
            simp only [isF1Edge, ha_out, Bool.not_false, Bool.true_and,
              Bool.and_false, Bool.false_and, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hf_prev'
            have hL4 : 4 ≤ C₂.verts.length := by
              rcases Nat.lt_or_ge C₂.verts.length 4 with hlt4 | hge4
              · exfalso
                have h3 : C₂.verts.length = 3 := by omega
                have h1_eq : C₂.verts[1]'(by omega) = C₂.verts[C₂.verts.length - 2]'(by omega) :=
                  getElem_congr_idx _ _ (by omega)
                have h2_eq : C₂.verts[2]'(by omega) = C₂.verts[C₂.verts.length - 1]'(by omega) :=
                  getElem_congr_idx _ _ (by omega)
                have hf_12 : isF1Edge inH vtype (C₂.verts[1]'(by omega)) (C₂.verts[2]'(by omega)) = true := by
                  rw [h1_eq, h2_eq]; exact hf_prev
                have ha_out2 : inH (C₂.verts[2]'(by omega)) = false := by rw [h2_eq]; exact ha_out
                simp only [isF1Edge, ha_out2, Bool.not_false, Bool.true_and,
                  Bool.and_false, Bool.false_and, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hf_12
                have hw01_ne : C₂.verts[0]'(by omega) ≠ C₂.verts[1]'(by omega) := fun h => by
                  have := nodup_getElem_inj C₂.nodup (by omega) (by omega) h; omega
                have hadj20 : G.adj (C₂.verts[2]'(by omega)) (C₂.verts[0]'(by omega)) := by
                  rw [h2_eq]; exact C₂.close_adj hC2_pos
                have hadj21 : G.adj (C₂.verts[2]'(by omega)) (C₂.verts[1]'(by omega)) := by
                  have h := G.symm (isAdjChain_get C₂.adjChain 1 (by omega))
                  exact getElem_congr_idx _ _ (by omega : 1 + 1 = 2) ▸ h
                let Q := [C₂.verts[0]'(by omega), C₂.verts[1]'(by omega)]
                have hQ : IsSimpleVPath H Q := by
                  refine ⟨Nat.le_refl _, ?_, ?_⟩
                  · exact List.nodup_cons.mpr ⟨fun h => hw01_ne (List.mem_singleton.mp h),
                      List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
                  · apply isAdjChain_of_get (List.cons_ne_nil _ _)
                    intro iq hiq
                    have hiq0 : iq = 0 := by change iq + 1 < 2 at hiq; omega
                    subst hiq0; exact hC2_0_H
                obtain ⟨i_q, hi_q, _⟩ :=
                  hblk (C₂.verts[2]'(by omega)) (C₂.verts[0]'(by omega)) (C₂.verts[1]'(by omega))
                    Q hQ (List.cons_ne_nil _ _) ha_out2 hw1_in hf_12.1 hw1_t1 hf_12.2 hw01_ne hadj20 hadj21 rfl rfl
                have hq_len : Q.length = 2 := rfl
                omega
              · exact hge4
            by_cases hall_H_early : ∀ t (ht : t < C₂.verts.length - 2),
                H.adj (C₂.verts[t]'(by omega)) (C₂.verts[t + 1]'(by omega))
            · -- Entire path `0 .. L - 2` lies in `H` between `w₁ ≠ w₂ ∈ B_a`: apply `HasBlockInteriorMin`!
              let Q := (C₂.verts.drop 0).take ((C₂.verts.length - 2) - 0 + 1)
              have hQ := sliceCycleVPath C₂ 0 (C₂.verts.length - 2) (by omega) (by omega)
                (fun i _ hi => hall_H_early i hi)
              have hQ_len : Q.length = C₂.verts.length - 1 := by
                have h := list_take_drop_length (L := C₂.verts)
                  (by omega : 0 ≤ C₂.verts.length - 2) (by omega : C₂.verts.length - 2 < C₂.verts.length)
                change Q.length = C₂.verts.length - 2 - 0 + 1 at h; omega
              have hQ_ne : Q ≠ [] := by intro h0; rw [h0] at hQ_len; change 0 = C₂.verts.length - 1 at hQ_len; omega
              have hQ_hd : Q.head hQ_ne = C₂.verts[0]'hC2_pos := by
                have h := list_take_drop_head (L := C₂.verts)
                  (by omega : 0 ≤ C₂.verts.length - 2) (by omega : C₂.verts.length - 2 < C₂.verts.length) hQ_ne
                exact h
              have hQ_lt : Q.getLast hQ_ne = C₂.verts[C₂.verts.length - 2]'(by omega) := by
                have h := list_take_drop_getLast (L := C₂.verts)
                  (by omega : 0 ≤ C₂.verts.length - 2) (by omega : C₂.verts.length - 2 < C₂.verts.length) hQ_ne
                exact h
              have hQ_get : ∀ q (hq : q < Q.length),
                  Q[q]'hq = C₂.verts[0 + q]'(by rw [hQ_len] at hq; omega) :=
                fun q hq => list_take_drop_getElem (by omega : 0 ≤ C₂.verts.length - 2) (by omega) hq
              have hne_w : C₂.verts[0]'hC2_pos ≠ C₂.verts[C₂.verts.length - 2]'(by omega) := fun h => by
                have := nodup_getElem_inj C₂.nodup hC2_pos (by omega) h; omega
              have hadj_a_w1 : G.adj (C₂.verts[C₂.verts.length - 1]'(by omega)) (C₂.verts[0]'hC2_pos) :=
                C₂.close_adj hC2_pos
              have hadj_a_w2 : G.adj (C₂.verts[C₂.verts.length - 1]'(by omega)) (C₂.verts[C₂.verts.length - 2]'(by omega)) := by
                have e21 : C₂.verts[C₂.verts.length - 2 + 1]'(by omega) = C₂.verts[C₂.verts.length - 1]'(by omega) :=
                  getElem_congr_idx _ _ (by omega)
                have h := isAdjChain_get C₂.adjChain (C₂.verts.length - 2) (by omega)
                rw [e21] at h; exact G.symm h
              obtain ⟨r, hr_int, hcmp1, hcmp2⟩ :=
                hblk (C₂.verts[C₂.verts.length - 1]'(by omega)) (C₂.verts[0]'hC2_pos)
                  (C₂.verts[C₂.verts.length - 2]'(by omega)) Q hQ hQ_ne ha_out hw1_in hf_prev'.1
                  hw1_t1 hf_prev'.2 hne_w hadj_a_w1 hadj_a_w2 hQ_hd hQ_lt
              have hr_lt : r < C₂.verts.length := by rw [hQ_len] at hr_int; omega
              have h_pel_eq : ∀ q (hq : q + 1 < Q.length),
                  pathEdgeLabel φH Q q hq = φH.val (C₂.verts[q]'(by rw [hQ_len] at hq; omega))
                    (C₂.verts[q + 1]'(by rw [hQ_len] at hq; omega)) := by
                intro q hq; dsimp [pathEdgeLabel]
                rw [hQ_get q (by omega), hQ_get (q + 1) hq]
                have e0 : C₂.verts[0 + q]'(by rw [hQ_len] at hq; omega) = C₂.verts[q]'(by rw [hQ_len] at hq; omega) :=
                  getElem_congr_idx _ _ (by omega)
                have e1 : C₂.verts[0 + (q + 1)]'(by rw [hQ_len] at hq; omega) = C₂.verts[q + 1]'(by rw [hQ_len] at hq; omega) :=
                  getElem_congr_idx _ _ (by omega)
                rw [e0, e1]
              have hr_L3 : r < C₂.verts.length - 2 := by rw [hQ_len] at hr_int; omega
              rw [h_pel_eq r (by rw [hQ_len]; omega), h_pel_eq (r - 1) (by rw [hQ_len]; omega)] at hcmp1
              rw [h_pel_eq r (by rw [hQ_len]; omega), h_pel_eq (r + 1) hr_int.2] at hcmp2
              refine ⟨r, m₂, hr_lt, hm2, by omega, ⟨?_, ?_⟩, hm2_loc⟩
              · have hp : prevIdx C₂.verts.length r = r - 1 := by
                  dsimp [prevIdx]; simp only [show r ≠ 0 by omega, ↓reduceIte]
                have hnx_r : nextIdx C₂.verts.length r = r + 1 := by
                  dsimp [nextIdx]; simp only [show r + 1 < C₂.verts.length by omega, ↓reduceIte]
                have hnx_p : nextIdx C₂.verts.length (r - 1) = r := by
                  dsimp [nextIdx]; simp only [show r - 1 + 1 < C₂.verts.length by omega, ↓reduceIte]; omega
                rw [C₂.edgeLabel_congr φ (prevIdx_lt hC2_pos hr_lt) (by omega) hp]
                rw [cycle_edgeLabel_eq_of_next C₂ φ hr_lt (by omega) hnx_r,
                    cycle_edgeLabel_eq_of_next C₂ φ (by omega) hr_lt hnx_p]
                have e_r1 : C₂.verts[r - 1 + 1]'(by omega) = C₂.verts[r]'hr_lt :=
                  getElem_congr_idx _ _ (by omega)
                have hadj_p : H.adj (C₂.verts[r - 1]'(by omega)) (C₂.verts[r]'hr_lt) := by
                  have h := hall_H_early (r - 1) (by omega)
                  rw [e_r1] at h; exact h
                rw [e_r1] at hcmp1
                exact (hH_order _ _ _ _ (hall_H_early r hr_L3) hadj_p).mp hcmp1
              · have hnx_r : nextIdx C₂.verts.length r = r + 1 := by
                  dsimp [nextIdx]; simp only [show r + 1 < C₂.verts.length by omega, ↓reduceIte]
                have hnx_n : nextIdx C₂.verts.length (r + 1) = r + 2 := by
                  dsimp [nextIdx]; simp only [show r + 1 + 1 < C₂.verts.length by omega, ↓reduceIte]
                rw [C₂.edgeLabel_congr φ (nextIdx_lt hC2_pos) (by omega) hnx_r]
                rw [cycle_edgeLabel_eq_of_next C₂ φ hr_lt (by omega) hnx_r,
                    cycle_edgeLabel_eq_of_next C₂ φ (by omega) (by omega) hnx_n]
                exact (hH_order _ _ _ _ (hall_H_early r hr_L3) (hall_H_early (r + 1) (by omega))).mp hcmp2
            · -- There exists a non-`H` edge `< L - 2` (which must be `E(G₁)` since no `F₁`-edge `< L - 2`)!
              have hex_nonH : ∃ j0, ∃ hj0 : j0 < C₂.verts.length - 2,
                  ¬ H.adj (C₂.verts[j0]'(by omega)) (C₂.verts[j0 + 1]'(by omega)) :=
                Classical.byContradiction fun hno =>
                  hall_H_early (fun t ht => Classical.byContradiction fun hn => hno ⟨t, ht, hn⟩)
              obtain ⟨j0, hj0, hj0_nH⟩ := hex_nonH
              have hj0_pos : 1 ≤ j0 := by
                rcases Nat.eq_zero_or_pos j0 with rfl | hpos
                · exfalso; exact hj0_nH hC2_0_H
                · exact hpos
              obtain ⟨b, hb1, hble, hb_nonH, hb_min⟩ :=
                first_idx (fun idx => if hidx : idx + 1 < C₂.verts.length then
                  !(adjBool H (C₂.verts[idx]'(Nat.lt_of_succ_lt hidx)) (C₂.verts[idx + 1]'hidx)) else false)
                  1 j0 hj0_pos
                  (by
                    have hlt : j0 + 1 < C₂.verts.length := by omega
                    change (if hidx : j0 + 1 < C₂.verts.length then
                      !(adjBool H (C₂.verts[j0]'(Nat.lt_of_succ_lt hidx)) (C₂.verts[j0 + 1]'hidx)) else false) = true
                    simp only [hlt, ↓reduceDIte, Bool.not_eq_true', adjBool_false]
                    exact hj0_nH)
              have hb_L2 : b < C₂.verts.length - 2 := by omega
              have hb_lt : b < C₂.verts.length := by omega
              have hb_H_prev : ∀ t (ht : t < b), H.adj (C₂.verts[t]'(by omega)) (C₂.verts[t + 1]'(by omega)) := by
                intro t ht
                rcases Nat.eq_zero_or_pos t with rfl | hpos
                · exact hC2_0_H
                · have hf := hb_min t hpos ht
                  simp only [show t + 1 < C₂.verts.length by omega, ↓reduceDIte, Bool.not_eq_false',
                    adjBool_true] at hf; exact hf
              have hb_notH : ¬ H.adj (C₂.verts[b]'hb_lt) (C₂.verts[b + 1]'(by omega)) := by
                simp only [show b + 1 < C₂.verts.length by omega, ↓reduceDIte, Bool.not_eq_true',
                  adjBool_false] at hb_nonH
                exact hb_nonH
              have hb_G1 : inG1 inH vtype (C₂.verts[b]'hb_lt) = true ∧
                  inG1 inH vtype (C₂.verts[nextIdx C₂.verts.length b]'(nextIdx_lt hC2_pos)) = true := by
                have hnx : nextIdx C₂.verts.length b = b + 1 := by
                  dsimp [nextIdx]; simp only [show b + 1 < C₂.verts.length by omega, ↓reduceIte]
                exact edge_isG1_of_not_F1 b hb_lt
                  (by rw [getElem_congr_idx (nextIdx_lt hC2_pos) (by omega) hnx, h_no_F1_early b hb_L2]; exact Bool.false_ne_true)
                  (by rw [getElem_congr_idx (nextIdx_lt hC2_pos) (by omega) hnx]; exact hb_notH)
              obtain ⟨r, hr, _, hrb, hrmin⟩ := min_V1_H_arc C₂ b hb1 hb_lt hw1_in hw1_t1 hb_H_prev hb_G1
              exact ⟨r, m₂, hr, hm2, by omega, hrmin, hm2_loc⟩
      · exact hcase4 hall_G1 hall_H hex_F1

private theorem type2_case4 {n : Nat} (G H : SimpleGraph n) (inH : Fin n → Bool)
    (vtype : Fin n → Fin 3)
    (hswell : IsSwellWithoutC G H inH vtype)
    (φH : EdgeLabeling H) (k : Int)
    (hdec : IsDecent H inH vtype φH k)
    (φ : EdgeLabeling G) (M_H M₁ : Int)
    (classify : ∀ {a b : Fin n}, G.adj a b →
      isF1Edge inH vtype a b = true ∨
      (inG1 inH vtype a = true ∧ inG1 inH vtype b = true) ∨ H.adj a b)
    (hG1_bounds : ∀ u v, inG1 inH vtype u = true → inG1 inH vtype v = true →
      M_H + 1 ≤ φ.val u v ∧ φ.val u v ≤ M_H + M₁)
    (hHm_bounds : ∀ u v, H.adj u v → φH.val u v < k → 1 ≤ φ.val u v ∧ φ.val u v ≤ M_H)
    (hHp_bounds : ∀ u v, H.adj u v → ¬ (φH.val u v < k) → M_H + M₁ + 1 ≤ φ.val u v)
    (hH_order : ∀ u v x y, H.adj u v → H.adj x y → (φH.val u v < φH.val x y ↔ φ.val u v < φ.val x y))
    (C : SimpleCycle G)
    (hall_G1 : ¬ (∀ v ∈ C.verts, inG1 inH vtype v = true))
    (hall_H : ¬ (∀ i (hi : i < C.verts.length),
        H.adj (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge)))))
    (hex_F1 : ¬ (∃ i, ∃ hi : i < C.verts.length,
        isF1Edge inH vtype (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt (Nat.lt_of_lt_of_le (by omega) C.len_ge))) = true)) :
    HasTwoLocalMin C φ := by
  obtain ⟨edge_isG1_of_not_F1, _, _, min_V2_H_seg_first⟩ :=
    type2_arc_helpers G H inH vtype hswell φH k hdec φ M_H M₁ classify hG1_bounds hHm_bounds hHp_bounds hH_order
  have hL : 3 ≤ C.verts.length := C.len_ge
  have hL_pos : 0 < C.verts.length := by omega
  -- Case 4: No `F₁`-edges in `C`, and `C` uses both `E(G₁)` and `E(H)`!
  have hnoF : ∀ i (hi : i < C.verts.length),
            isF1Edge inH vtype (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt hL_pos)) = false := by
          intro i hi
          cases hf : isF1Edge inH vtype (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt hL_pos))
          · rfl
          · exfalso; exact hex_F1 ⟨i, hi, hf⟩
  ·     have hex_H : ∃ i, ∃ hi : i < C.verts.length,
            H.adj (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt hL_pos)) :=
          Classical.byContradiction fun hno => hall_G1 fun v hv => by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
            exact (edge_isG1_of_not_F1 i hi (by rw [hnoF i hi]; exact Bool.false_ne_true)
              (fun hh => hno ⟨i, hi, hh⟩)).1
        have hex_G1 : ∃ i, ∃ hi : i < C.verts.length,
            ¬ H.adj (C.verts[i]'hi) (C.verts[nextIdx C.verts.length i]'(nextIdx_lt hL_pos)) :=
          Classical.byContradiction fun hno =>
            hall_H (fun i hi => Classical.byContradiction fun hh => hno ⟨i, hi, hh⟩)
        obtain ⟨iG, hiG, hiG_nH⟩ := hex_G1
        obtain ⟨iH, hiH, hiH_H⟩ := hex_H
        -- Rotate so index `0` is `E(G₁)` (then find first `E(H)` edge, so its predecessor is `E(G₁)` followed by `E(H)`!)
        let C0 := C.rotate iG hiG
        have hL0 : C0.verts.length = C.verts.length := C.rotate_length iG hiG
        have hC0_pos : 0 < C0.verts.length := by rw [hL0]; exact hL_pos
        have hC0_0_nH : ¬ H.adj (C0.verts[0]'hC0_pos) (C0.verts[nextIdx C0.verts.length 0]'(nextIdx_lt hC0_pos)) := by
          rw [C.rotate_getElem iG hiG 0 hC0_pos,
              C.rotate_getElem iG hiG (nextIdx C0.verts.length 0) (nextIdx_lt hC0_pos)]
          have h1 : (iG + 0) % C.verts.length = iG := by rw [Nat.add_zero, Nat.mod_eq_of_lt hiG]
          have h2 : (iG + nextIdx C0.verts.length 0) % C.verts.length = nextIdx C.verts.length iG := by
            rw [hL0]
            have h := nextIdx_mod_add C.verts.length iG 0 (by omega) hiG hL_pos
            rw [h1] at h; exact h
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
            rw [hL0]; have h := nextIdx_mod_add C.verts.length iG t (by omega) hiG htC
            rw [h, hmod_t]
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
        -- Rotate `C0` by `kH` -> `C₁`: `edge (L - 1)` is `E(G₁)`, `edge 0` is `E(H)`, and `C₁` has NO `F₁`-edges!
        let C₁ := C0.rotate kH hkH_lt
        have hC1_eq : C₁.verts.length = C0.verts.length := C0.rotate_length kH hkH_lt
        have hL1 : C₁.verts.length = C.verts.length := by rw [hC1_eq, hL0]
        have hC1_len : 3 ≤ C₁.verts.length := C₁.len_ge
        have hC1_pos : 0 < C₁.verts.length := by omega
        have hC1_noF : ∀ i (hi : i < C₁.verts.length),
            isF1Edge inH vtype (C₁.verts[i]'hi) (C₁.verts[nextIdx C₁.verts.length i]'(nextIdx_lt hC1_pos)) = false := by
          intro i hi
          have hiC0 : i < C0.verts.length := by rw [← hC1_eq]; exact hi
          rw [C0.rotate_getElem kH hkH_lt i hi,
              C0.rotate_getElem kH hkH_lt (nextIdx C₁.verts.length i) (nextIdx_lt hC1_pos)]
          have hi0 : (kH + i) % C0.verts.length < C0.verts.length := Nat.mod_lt _ hC0_pos
          have hni0 : (kH + nextIdx C₁.verts.length i) % C0.verts.length =
              nextIdx C0.verts.length ((kH + i) % C0.verts.length) := by
            rw [hC1_eq]
            exact nextIdx_mod_add C0.verts.length kH i (by rw [hL0]; omega) hkH_lt hiC0
          rw [getElem_congr_idx (Nat.mod_lt _ hC0_pos) (nextIdx_lt hC0_pos) hni0]
          let j := (kH + i) % C0.verts.length
          have hjC : j < C.verts.length := by rw [← hL0]; exact hi0
          rw [C.rotate_getElem iG hiG j hi0,
              C.rotate_getElem iG hiG (nextIdx C0.verts.length j) (nextIdx_lt hC0_pos)]
          have hniG : (iG + nextIdx C0.verts.length j) % C.verts.length =
              nextIdx C.verts.length ((iG + j) % C.verts.length) := by
            rw [hL0]; exact nextIdx_mod_add C.verts.length iG j (by omega) hiG hjC
          rw [getElem_congr_idx (Nat.mod_lt _ hL_pos) (nextIdx_lt hL_pos) hniG]
          exact hnoF _ (Nat.mod_lt _ hL_pos)
        have hC1_0_H : H.adj (C₁.verts[0]'hC1_pos) (C₁.verts[nextIdx C₁.verts.length 0]'(nextIdx_lt hC1_pos)) := by
          rw [C0.rotate_getElem kH hkH_lt 0 hC1_pos,
              C0.rotate_getElem kH hkH_lt (nextIdx C₁.verts.length 0) (nextIdx_lt hC1_pos)]
          have h1 : (kH + 0) % C0.verts.length = kH := by rw [Nat.add_zero, Nat.mod_eq_of_lt hkH_lt]
          have h2 : (kH + nextIdx C₁.verts.length 0) % C0.verts.length = nextIdx C0.verts.length kH := by
            rw [hC1_eq]
            have h := nextIdx_mod_add C0.verts.length kH 0 (by rw [hL0]; omega) hkH_lt hC0_pos
            rw [h1] at h; exact h
          rw [getElem_congr_idx (Nat.mod_lt _ hC0_pos) hkH_lt h1,
              getElem_congr_idx (Nat.mod_lt _ hC0_pos) (nextIdx_lt hC0_pos) h2]
          simp only [hkH_lt, ↓reduceDIte, adjBool_true] at hkH_p; exact hkH_p
        have hC1_last_G1 : inG1 inH vtype (C₁.verts[C₁.verts.length - 1]'(by omega)) = true ∧
            inG1 inH vtype (C₁.verts[0]'hC1_pos) = true := by
          have hnx : nextIdx C₁.verts.length (C₁.verts.length - 1) = 0 := by
            dsimp [nextIdx]; simp only [show ¬ (C₁.verts.length - 1 + 1 < C₁.verts.length) by omega, ↓reduceIte]
          have hnH : ¬ H.adj (C₁.verts[C₁.verts.length - 1]'(by omega)) (C₁.verts[0]'hC1_pos) := by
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
          have hG := edge_isG1_of_not_F1 (C := C₁) (C₁.verts.length - 1) (by omega)
            (by rw [hC1_noF (C₁.verts.length - 1) (by omega)]; exact Bool.false_ne_true)
            (by rw [getElem_congr_idx (nextIdx_lt hC1_pos) hC1_pos hnx]; exact hnH)
          exact ⟨hG.1, getElem_congr_idx (nextIdx_lt hC1_pos) hC1_pos hnx ▸ hG.2⟩
        -- Helper: any `E(H)`-edge `eH` in `C₁` (where `noF` holds) gives a `SimpleCycle` rotation starting an `E(H)`-arc,
        -- whose first `V₂`-to-`V₂` segment has a `C₁.IsLocalMin φ` in `[eH .. b - 1]` (or two if the whole `C₁` has 1 arc!).
        -- Find first `G₁` edge `b` (`1 ≤ b ≤ L - 1`) in `C₁`
        have hC1_last_nH : ¬ H.adj (C₁.verts[C₁.verts.length - 1]'(by omega))
            (C₁.verts[nextIdx C₁.verts.length (C₁.verts.length - 1)]'(nextIdx_lt hC1_pos)) := by
          have hnx : nextIdx C₁.verts.length (C₁.verts.length - 1) = 0 := by
            dsimp [nextIdx]; simp only [show ¬ (C₁.verts.length - 1 + 1 < C₁.verts.length) by omega, ↓reduceIte]
          rw [getElem_congr_idx (nextIdx_lt hC1_pos) hC1_pos hnx]
          intro hH_adj
          have h0_in := (hswell.h_sub _ _ hH_adj).1
          have h1_in := (hswell.h_sub _ _ hH_adj).2.1
          have hg1 := hC1_last_G1.1
          have hg2 := hC1_last_G1.2
          simp only [inG1, h0_in, h1_in, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg1 hg2
          exact hdec.no_t2_t2 _ _ h0_in h1_in hg1 hg2 hH_adj
        obtain ⟨b, hb1, hble, hb_p, hb_min⟩ :=
          first_idx (fun idx => if hidx : idx < C₁.verts.length then
            !(adjBool H (C₁.verts[idx]'hidx) (C₁.verts[nextIdx C₁.verts.length idx]'(nextIdx_lt hC1_pos)))
            else false) 1 (C₁.verts.length - 1) (by omega)
            (by
              have hlt : C₁.verts.length - 1 < C₁.verts.length := by omega
              simp only [hlt, ↓reduceDIte, Bool.not_eq_true', adjBool_false]
              exact hC1_last_nH)
        have hb_lt : b < C₁.verts.length := by omega
        have hb_H_prev : ∀ t (ht : t < b), H.adj (C₁.verts[t]'(by omega)) (C₁.verts[t + 1]'(by omega)) := by
          intro t ht
          have hnx : nextIdx C₁.verts.length t = t + 1 := by
            dsimp [nextIdx]; simp only [show t + 1 < C₁.verts.length by omega, ↓reduceIte]
          rcases Nat.eq_zero_or_pos t with rfl | hpos
          · have e1 : C₁.verts[nextIdx C₁.verts.length 0]'(nextIdx_lt hC1_pos) = C₁.verts[0 + 1]'(by omega) :=
              getElem_congr_idx (nextIdx_lt hC1_pos) (by omega) hnx
            rw [← e1]; exact hC1_0_H
          · have hf := hb_min t hpos ht
            simp only [show t < C₁.verts.length by omega, ↓reduceDIte, Bool.not_eq_false'] at hf
            have hf' : H.adj (C₁.verts[t]'(by omega)) (C₁.verts[nextIdx C₁.verts.length t]'(nextIdx_lt hC1_pos)) :=
              adjBool_true.mp hf
            have e1 : C₁.verts[nextIdx C₁.verts.length t]'(nextIdx_lt hC1_pos) = C₁.verts[t + 1]'(by omega) :=
              getElem_congr_idx (nextIdx_lt hC1_pos) (by omega) hnx
            rw [← e1]; exact hf'
        have hb_G1 : inG1 inH vtype (C₁.verts[b]'hb_lt) = true ∧
            inG1 inH vtype (C₁.verts[nextIdx C₁.verts.length b]'(nextIdx_lt hC1_pos)) = true := by
          have hb_nH : ¬ H.adj (C₁.verts[b]'hb_lt) (C₁.verts[nextIdx C₁.verts.length b]'(nextIdx_lt hC1_pos)) := by
            simp only [hb_lt, ↓reduceDIte, Bool.not_eq_true', adjBool_false] at hb_p
            exact hb_p
          exact edge_isG1_of_not_F1 b hb_lt
            (by rw [hC1_noF b hb_lt]; exact Bool.false_ne_true) hb_nH
        obtain ⟨t₁, ht1_ge3, ht1_le, _, _, ht1_t2, ⟨m₁, hm1, hm1_lt_t1, hm1_loc⟩, hsingle_arc⟩ :=
          min_V2_H_seg_first C₁ b hb1 hb_lt hC1_last_G1 hb_H_prev hb_G1
        apply hasTwoLocalMin_of_rotate iG hiG
        apply hasTwoLocalMin_of_rotate kH hkH_lt
        by_cases h_more_H : ∃ j', ∃ hj'1 : b ≤ j', ∃ hj'2 : j' < C₁.verts.length,
            H.adj (C₁.verts[j']'hj'2) (C₁.verts[nextIdx C₁.verts.length j']'(nextIdx_lt hC1_pos))
        · -- There is ANOTHER `E(H)`-arc starting at some `k₂` with `b < k₂ < C₁.verts.length`!
          obtain ⟨j', hj'1, hj'2, hj'_H⟩ := h_more_H
          have hj'_gt : b < j' := by
            rcases Nat.eq_or_lt_of_le hj'1 with rfl | hgt
            · exfalso
              have h0_in := (hswell.h_sub _ _ hj'_H).1
              have h1_in := (hswell.h_sub _ _ hj'_H).2.1
              have hg1 := hb_G1.1; have hg2 := hb_G1.2
              simp only [inG1, h0_in, h1_in, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg1 hg2
              exact hdec.no_t2_t2 _ _ h0_in h1_in hg1 hg2 hj'_H
            · exact hgt
          obtain ⟨k₂, hk2_ge, hk2_le, hk2_H, hk2_min⟩ :=
            first_idx (fun idx => if hidx : idx < C₁.verts.length then
              adjBool H (C₁.verts[idx]'hidx) (C₁.verts[nextIdx C₁.verts.length idx]'(nextIdx_lt hC1_pos))
              else false) (b + 1) j' hj'_gt (by simp only [hj'2, ↓reduceDIte, adjBool_true]; exact hj'_H)
          have hk2_lt : k₂ < C₁.verts.length := by omega
          -- Rotate `C₁` by `k₂` -> `C₂` (`E(G₁)` at `L - 1`, `E(H)` at `0`)
          let C₂ := C₁.rotate k₂ hk2_lt
          have hL2 : C₂.verts.length = C₁.verts.length := C₁.rotate_length k₂ hk2_lt
          have hC2_len : 3 ≤ C₂.verts.length := C₂.len_ge
          have hC2_pos : 0 < C₂.verts.length := by omega
          have hC2_last_G1 : inG1 inH vtype (C₂.verts[C₂.verts.length - 1]'(by omega)) = true ∧
              inG1 inH vtype (C₂.verts[0]'hC2_pos) = true := by
            have hnx : nextIdx C₂.verts.length (C₂.verts.length - 1) = 0 := by
              dsimp [nextIdx]; simp only [show ¬ (C₂.verts.length - 1 + 1 < C₂.verts.length) by omega, ↓reduceIte]
            have h1 : (k₂ + (C₂.verts.length - 1)) % C₁.verts.length = k₂ - 1 := by
              rw [hL2, show k₂ + (C₁.verts.length - 1) = C₁.verts.length + (k₂ - 1) by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            have h2 : (k₂ + 0) % C₁.verts.length = k₂ := by rw [Nat.add_zero, Nat.mod_eq_of_lt hk2_lt]
            have hnH : ¬ H.adj (C₂.verts[C₂.verts.length - 1]'(by omega)) (C₂.verts[0]'hC2_pos) := by
              rw [C₁.rotate_getElem k₂ hk2_lt (C₂.verts.length - 1) (Nat.sub_lt hC2_pos Nat.one_pos),
                  C₁.rotate_getElem k₂ hk2_lt 0 hC2_pos,
                  getElem_congr_idx (Nat.mod_lt _ hC1_pos) (by omega) h1,
                  getElem_congr_idx (Nat.mod_lt _ hC1_pos) hk2_lt h2]
              have hnx_p : nextIdx C₁.verts.length (k₂ - 1) = k₂ := by
                dsimp [nextIdx]; simp only [show k₂ - 1 + 1 < C₁.verts.length by omega, ↓reduceIte]; omega
              have ep : C₁.verts[nextIdx C₁.verts.length (k₂ - 1)]'(nextIdx_lt hC1_pos) = C₁.verts[k₂]'hk2_lt :=
                getElem_congr_idx (nextIdx_lt hC1_pos) hk2_lt hnx_p
              rw [← ep]
              rcases Nat.eq_or_lt_of_le hk2_ge with hbeq | hgt
              · have hkm1 : k₂ - 1 = b := by omega
                rw [getElem_congr_idx (by omega) hb_lt hkm1,
                    getElem_congr_idx (nextIdx_lt hC1_pos) (nextIdx_lt hC1_pos) (congrArg (nextIdx C₁.verts.length) hkm1)]
                simp only [hb_lt, ↓reduceDIte, Bool.not_eq_true', adjBool_false] at hb_p
                exact hb_p
              · have hf := hk2_min (k₂ - 1) (by omega) (by omega)
                simp only [show k₂ - 1 < C₁.verts.length by omega, ↓reduceDIte, adjBool_false] at hf; exact hf
            have hnotF : isF1Edge inH vtype (C₂.verts[C₂.verts.length - 1]'(by omega)) (C₂.verts[0]'hC2_pos) = false := by
              rw [C₁.rotate_getElem k₂ hk2_lt (C₂.verts.length - 1) (Nat.sub_lt hC2_pos Nat.one_pos),
                  C₁.rotate_getElem k₂ hk2_lt 0 hC2_pos,
                  getElem_congr_idx (Nat.mod_lt _ hC1_pos) (by omega) h1,
                  getElem_congr_idx (Nat.mod_lt _ hC1_pos) hk2_lt h2]
              have hnx_p : nextIdx C₁.verts.length (k₂ - 1) = k₂ := by
                dsimp [nextIdx]; simp only [show k₂ - 1 + 1 < C₁.verts.length by omega, ↓reduceIte]; omega
              have ep : C₁.verts[nextIdx C₁.verts.length (k₂ - 1)]'(nextIdx_lt hC1_pos) = C₁.verts[k₂]'hk2_lt :=
                getElem_congr_idx (nextIdx_lt hC1_pos) hk2_lt hnx_p
              rw [← ep]
              exact hC1_noF (k₂ - 1) (by omega)
            have e0 : C₂.verts[nextIdx C₂.verts.length (C₂.verts.length - 1)]'(nextIdx_lt hC2_pos) = C₂.verts[0]'hC2_pos :=
              getElem_congr_idx (nextIdx_lt hC2_pos) hC2_pos hnx
            rcases classify (C₂.edge_adj (C₂.verts.length - 1) (by omega)) with hf | hg | hh
            · rw [e0, hnotF] at hf; contradiction
            · rw [e0] at hg; exact hg
            · rw [e0] at hh; exact absurd hh hnH
          -- Find end `b₂` (`1 ≤ b₂ ≤ C₂.verts.length - k₂`!) of this 2nd `E(H)`-arc before wrapping back to `0`
          have hC2_last_nH : ¬ H.adj (C₂.verts[C₂.verts.length - 1]'(by omega))
              (C₂.verts[nextIdx C₂.verts.length (C₂.verts.length - 1)]'(nextIdx_lt hC2_pos)) := by
            have hnx : nextIdx C₂.verts.length (C₂.verts.length - 1) = 0 := by
              dsimp [nextIdx]; simp only [show ¬ (C₂.verts.length - 1 + 1 < C₂.verts.length) by omega, ↓reduceIte]
            rw [getElem_congr_idx (nextIdx_lt hC2_pos) hC2_pos hnx]; intro hH_adj
            have h0_in := (hswell.h_sub _ _ hH_adj).1; have h1_in := (hswell.h_sub _ _ hH_adj).2.1
            have hg1 := hC2_last_G1.1; have hg2 := hC2_last_G1.2
            simp only [inG1, h0_in, h1_in, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hg1 hg2
            exact hdec.no_t2_t2 _ _ h0_in h1_in hg1 hg2 hH_adj
          have hC2_Lk2_nH : ¬ H.adj (C₂.verts[C₁.verts.length - 1 - k₂]'(by omega))
              (C₂.verts[nextIdx C₂.verts.length (C₁.verts.length - 1 - k₂)]'(nextIdx_lt hC2_pos)) := by
            have hLk2_lt2 : C₁.verts.length - 1 - k₂ < C₂.verts.length := by rw [hL2]; omega
            rw [C₁.rotate_getElem k₂ hk2_lt (C₁.verts.length - 1 - k₂) hLk2_lt2,
                C₁.rotate_getElem k₂ hk2_lt (nextIdx C₂.verts.length (C₁.verts.length - 1 - k₂)) (nextIdx_lt hC2_pos)]
            have h1 : (k₂ + (C₁.verts.length - 1 - k₂)) % C₁.verts.length = C₁.verts.length - 1 := by
              rw [show k₂ + (C₁.verts.length - 1 - k₂) = C₁.verts.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]
            have h2 : (k₂ + nextIdx C₂.verts.length (C₁.verts.length - 1 - k₂)) % C₁.verts.length =
                nextIdx C₁.verts.length (C₁.verts.length - 1) := by
              rw [hL2]
              have h := nextIdx_mod_add C₁.verts.length k₂ (C₁.verts.length - 1 - k₂) (by omega) hk2_lt (by omega)
              rw [h, h1]
            rw [getElem_congr_idx (Nat.mod_lt _ hC1_pos) (by omega) h1,
                getElem_congr_idx (Nat.mod_lt _ hC1_pos) (nextIdx_lt hC1_pos) h2]
            exact hC1_last_nH
          have hC2_0_H : H.adj (C₂.verts[0]'hC2_pos) (C₂.verts[nextIdx C₂.verts.length 0]'(nextIdx_lt hC2_pos)) := by
            rw [C₁.rotate_getElem k₂ hk2_lt 0 hC2_pos,
                C₁.rotate_getElem k₂ hk2_lt (nextIdx C₂.verts.length 0) (nextIdx_lt hC2_pos)]
            have h1 : (k₂ + 0) % C₁.verts.length = k₂ := by rw [Nat.add_zero, Nat.mod_eq_of_lt hk2_lt]
            have h2 : (k₂ + nextIdx C₂.verts.length 0) % C₁.verts.length = nextIdx C₁.verts.length k₂ := by
              rw [hL2]; have h := nextIdx_mod_add C₁.verts.length k₂ 0 (by omega) hk2_lt hC1_pos
              rw [h1] at h; exact h
            rw [getElem_congr_idx (Nat.mod_lt _ hC1_pos) hk2_lt h1,
                getElem_congr_idx (Nat.mod_lt _ hC1_pos) (nextIdx_lt hC1_pos) h2]
            simp only [hk2_lt, ↓reduceDIte, adjBool_true] at hk2_H; exact hk2_H
          have hLk2_pos : 1 ≤ C₁.verts.length - 1 - k₂ := by
            rcases Nat.eq_zero_or_pos (C₁.verts.length - 1 - k₂) with h0 | hpos
            · exfalso
              have he1 : C₂.verts[C₁.verts.length - 1 - k₂]'(by omega) = C₂.verts[0]'hC2_pos :=
                getElem_congr_idx (by omega) hC2_pos h0
              have he2 : C₂.verts[nextIdx C₂.verts.length (C₁.verts.length - 1 - k₂)]'(nextIdx_lt hC2_pos) =
                  C₂.verts[nextIdx C₂.verts.length 0]'(nextIdx_lt hC2_pos) :=
                getElem_congr_idx (nextIdx_lt hC2_pos) (nextIdx_lt hC2_pos) (congrArg (nextIdx C₂.verts.length) h0)
              rw [he1, he2] at hC2_Lk2_nH; exact hC2_Lk2_nH hC2_0_H
            · exact hpos
          obtain ⟨b₂, hb2_ge, hb2_le, hb2_p, hb2_min⟩ :=
            first_idx (fun idx => if hidx : idx < C₂.verts.length then
              !(adjBool H (C₂.verts[idx]'hidx) (C₂.verts[nextIdx C₂.verts.length idx]'(nextIdx_lt hC2_pos)))
              else false) 1 (C₁.verts.length - 1 - k₂) hLk2_pos
              (by
                have hlt : C₁.verts.length - 1 - k₂ < C₂.verts.length := by omega
                simp only [hlt, ↓reduceDIte, Bool.not_eq_true', adjBool_false]
                exact hC2_Lk2_nH)
          have hb2_lt : b₂ < C₂.verts.length := by omega
          have hb2_H_prev : ∀ t (ht : t < b₂), H.adj (C₂.verts[t]'(by omega)) (C₂.verts[t + 1]'(by omega)) := by
            intro t ht
            have hnx : nextIdx C₂.verts.length t = t + 1 := by
              dsimp [nextIdx]; simp only [show t + 1 < C₂.verts.length by omega, ↓reduceIte]
            rcases Nat.eq_zero_or_pos t with rfl | hpos
            · have e1 : C₂.verts[nextIdx C₂.verts.length 0]'(nextIdx_lt hC2_pos) = C₂.verts[0 + 1]'(by omega) :=
                getElem_congr_idx (nextIdx_lt hC2_pos) (by omega) hnx
              rw [← e1]; exact hC2_0_H
            · have hf := hb2_min t hpos ht
              simp only [show t < C₂.verts.length by omega, ↓reduceDIte, Bool.not_eq_false'] at hf
              have hf' : H.adj (C₂.verts[t]'(by omega)) (C₂.verts[nextIdx C₂.verts.length t]'(nextIdx_lt hC2_pos)) :=
                adjBool_true.mp hf
              have e1 : C₂.verts[nextIdx C₂.verts.length t]'(nextIdx_lt hC2_pos) = C₂.verts[t + 1]'(by omega) :=
                getElem_congr_idx (nextIdx_lt hC2_pos) (by omega) hnx
              rw [← e1]; exact hf'
          have hb2_G1 : inG1 inH vtype (C₂.verts[b₂]'hb2_lt) = true ∧
              inG1 inH vtype (C₂.verts[nextIdx C₂.verts.length b₂]'(nextIdx_lt hC2_pos)) = true := by
            have hb2_nH : ¬ H.adj (C₂.verts[b₂]'hb2_lt) (C₂.verts[nextIdx C₂.verts.length b₂]'(nextIdx_lt hC2_pos)) := by
              simp only [hb2_lt, ↓reduceDIte, Bool.not_eq_true', adjBool_false] at hb2_p
              exact hb2_p
            have hnotF : isF1Edge inH vtype (C₂.verts[b₂]'hb2_lt) (C₂.verts[nextIdx C₂.verts.length b₂]'(nextIdx_lt hC2_pos)) = false := by
              have hb2_C1 : b₂ < C₁.verts.length := by rw [← hL2]; exact hb2_lt
              rw [C₁.rotate_getElem k₂ hk2_lt b₂ hb2_lt,
                  C₁.rotate_getElem k₂ hk2_lt (nextIdx C₂.verts.length b₂) (nextIdx_lt hC2_pos)]
              have h1 : (k₂ + b₂) % C₁.verts.length = k₂ + b₂ := Nat.mod_eq_of_lt (by omega)
              have h2 : (k₂ + nextIdx C₂.verts.length b₂) % C₁.verts.length = nextIdx C₁.verts.length (k₂ + b₂) := by
                rw [hL2]
                have h := nextIdx_mod_add C₁.verts.length k₂ b₂ (by omega) hk2_lt hb2_C1
                rw [h, h1]
              rw [getElem_congr_idx (Nat.mod_lt _ hC1_pos) (by omega) h1,
                  getElem_congr_idx (Nat.mod_lt _ hC1_pos) (nextIdx_lt hC1_pos) h2]
              exact hC1_noF (k₂ + b₂) (by omega)
            exact edge_isG1_of_not_F1 b₂ hb2_lt (by rw [hnotF]; exact Bool.false_ne_true) hb2_nH
          obtain ⟨_, _, _, _, _, _, ⟨m₂, hm2, hm2_lt_t2, hm2_loc⟩, _⟩ :=
            min_V2_H_seg_first C₂ b₂ hb2_ge hb2_lt hC2_last_G1 hb2_H_prev hb2_G1
          -- Lift `m₂` from `C₂ = C₁.rotate k₂` back to `k₂ + m₂` in `C₁` (`m₁ < b < k₂ ≤ k₂ + m₂`)!
          have hm2_rot : C₁.IsLocalMin φ ((k₂ + m₂) % C₁.verts.length)
              (Nat.mod_lt _ hC1_pos) := (C₁.rotate_isLocalMin φ k₂ hk2_lt m₂ hm2).mp hm2_loc
          have hmod_m2 : (k₂ + m₂) % C₁.verts.length = k₂ + m₂ := by
            apply Nat.mod_eq_of_lt; omega
          refine ⟨m₁, (k₂ + m₂) % C₁.verts.length, hm1, Nat.mod_lt _ hC1_pos, ?_, hm1_loc, hm2_rot⟩
          rw [hmod_m2]; omega
        · -- No `E(H)` edges in `[b .. L - 1]`!
          have htail_G1 : ∀ j, b ≤ j → ∀ (hjL : j < C₁.verts.length),
              inG1 inH vtype (C₁.verts[j]'hjL) = true ∧
              inG1 inH vtype (C₁.verts[nextIdx C₁.verts.length j]'(nextIdx_lt hC1_pos)) = true := by
            intro j hjb hjL
            have hnH : ¬ H.adj (C₁.verts[j]'hjL) (C₁.verts[nextIdx C₁.verts.length j]'(nextIdx_lt hC1_pos)) :=
              fun h => h_more_H ⟨j, hjb, hjL, h⟩
            exact edge_isG1_of_not_F1 j hjL (by rw [hC1_noF j hjL]; exact Bool.false_ne_true) hnH
          by_cases ht1_eq : t₁ = b
          · exact hsingle_arc ⟨ht1_eq, htail_G1⟩
          · -- `t₁ < b`, so take the LAST `V₂`-to-`V₂` segment via `C_rev := (C₁.rotate b_next).reverse`!
            let b_next := (b + 1) % C₁.verts.length
            have hb_next : b_next < C₁.verts.length := Nat.mod_lt _ hC1_pos
            let R₀ := C₁.rotate b_next hb_next
            let C_rev := R₀.reverse
            have hL_rev : C_rev.verts.length = C₁.verts.length := by rw [R₀.reverse_length, C₁.rotate_length]
            have hC_rev_pos : 0 < C_rev.verts.length := by omega
            have hR0_len : R₀.verts.length = C₁.verts.length := C₁.rotate_length b_next hb_next
            have hR0_rev_len : R₀.verts.reverse.length = C₁.verts.length := by rw [List.length_reverse, hR0_len]
            have hC_rev_vert : ∀ x (hx : x ≤ b),
                C_rev.verts[x]'(by omega) = C₁.verts[b - x]'(by omega) := by
              intro x hx
              change R₀.verts.reverse[x]'(by rw [hR0_rev_len]; omega) = _
              rw [List.getElem_reverse]
              rw [C₁.rotate_getElem b_next hb_next _ (by rw [hR0_len]; omega)]
              have hmod : (b_next + (R₀.verts.length - 1 - x)) % C₁.verts.length = b - x := by
                rw [hR0_len]
                dsimp [b_next]
                by_cases hbl : b + 1 < C₁.verts.length
                · rw [Nat.mod_eq_of_lt hbl,
                      show (b + 1) + (C₁.verts.length - 1 - x) = C₁.verts.length + (b - x) by omega,
                      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                · have hbeq : b = C₁.verts.length - 1 := by omega
                  have hmod0 : (b + 1) % C₁.verts.length = 0 := by
                    rw [show b + 1 = C₁.verts.length by omega, Nat.mod_self]
                  rw [hmod0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
                  omega
              exact getElem_congr_idx (Nat.mod_lt _ hC1_pos) (by omega) hmod
            have hC_rev_vert_bnext : C_rev.verts[C_rev.verts.length - 1]'(by omega) = C₁.verts[b_next]'hb_next := by
              change R₀.verts.reverse[C_rev.verts.length - 1]'(by rw [hR0_rev_len]; omega) = _
              rw [List.getElem_reverse]
              rw [C₁.rotate_getElem b_next hb_next _ (by rw [hR0_len]; omega)]
              have hmod : (b_next + (R₀.verts.length - 1 - (C_rev.verts.length - 1))) % C₁.verts.length = b_next := by
                rw [hR0_len, hL_rev]
                rw [show C₁.verts.length - 1 - (C₁.verts.length - 1) = 0 by omega, Nat.add_zero,
                    Nat.mod_eq_of_lt hb_next]
              exact getElem_congr_idx (Nat.mod_lt _ hC1_pos) hb_next hmod
            have h_nx_b : nextIdx C₁.verts.length b = b_next := by
              dsimp [nextIdx, b_next]
              by_cases hbl : b + 1 < C₁.verts.length
              · simp only [hbl, ↓reduceIte, Nat.mod_eq_of_lt hbl]
              · simp only [hbl, ↓reduceIte]
                rw [show b + 1 = C₁.verts.length by omega, Nat.mod_self]
            have hC_rev_last_G1 : inG1 inH vtype (C_rev.verts[C_rev.verts.length - 1]'(by omega)) = true ∧
                inG1 inH vtype (C_rev.verts[0]'hC_rev_pos) = true := by
              rw [hC_rev_vert_bnext, hC_rev_vert 0 (Nat.zero_le _)]
              have e_b0 : C₁.verts[b - 0]'(by omega) = C₁.verts[b]'hb_lt := getElem_congr_idx _ _ (by omega)
              have e_bnx : C₁.verts[nextIdx C₁.verts.length b]'(nextIdx_lt hC1_pos) = C₁.verts[b_next]'hb_next :=
                getElem_congr_idx (nextIdx_lt hC1_pos) hb_next h_nx_b
              rw [e_b0, ← e_bnx]
              exact ⟨hb_G1.2, hb_G1.1⟩
            have hC_rev_H : ∀ t (ht : t < b), H.adj (C_rev.verts[t]'(by omega)) (C_rev.verts[t + 1]'(by omega)) := by
              intro t ht
              rw [hC_rev_vert t (by omega), hC_rev_vert (t + 1) (by omega)]
              have h1 : C₁.verts[b - (t + 1)]'(by omega) = C₁.verts[b - 1 - t]'(by omega) :=
                getElem_congr_idx _ _ (by omega)
              have h2 : C₁.verts[b - t]'(by omega) = C₁.verts[(b - 1 - t) + 1]'(by omega) :=
                getElem_congr_idx _ _ (by omega)
              rw [h1, h2]
              exact H.symm (hb_H_prev (b - 1 - t) (by omega))
            have hC_rev_b_G1 : inG1 inH vtype (C_rev.verts[b]' (by omega)) = true ∧
                inG1 inH vtype (C_rev.verts[nextIdx C_rev.verts.length b]'(nextIdx_lt hC_rev_pos)) = true := by
              rw [hC_rev_vert b (Nat.le_refl _)]
              have e_bb : C₁.verts[b - b]'(by omega) = C₁.verts[0]'hC1_pos := getElem_congr_idx _ _ (by omega)
              have hnx_rev : C_rev.verts[nextIdx C_rev.verts.length b]'(nextIdx_lt hC_rev_pos) =
                  C₁.verts[C₁.verts.length - 1]'(by omega) := by
                dsimp [nextIdx]
                by_cases hbl : b + 1 < C₁.verts.length
                · have hbl_rev : b + 1 < C_rev.verts.length := by rw [hL_rev]; exact hbl
                  simp only [hbl_rev, ↓reduceIte]
                  change R₀.verts.reverse[b + 1]'(by rw [hR0_rev_len]; omega) = _
                  rw [List.getElem_reverse]
                  rw [C₁.rotate_getElem b_next hb_next _ (by rw [hR0_len]; omega)]
                  have hmod : (b_next + (R₀.verts.length - 1 - (b + 1))) % C₁.verts.length = C₁.verts.length - 1 := by
                    rw [hR0_len]
                    dsimp [b_next]; rw [Nat.mod_eq_of_lt hbl]
                    rw [show (b + 1) + (C₁.verts.length - 1 - (b + 1)) = C₁.verts.length - 1 by omega,
                        Nat.mod_eq_of_lt (by omega)]
                  exact getElem_congr_idx (Nat.mod_lt _ hC1_pos) (by omega) hmod
                · have hbeq : b = C₁.verts.length - 1 := by omega
                  have hnbl_rev : ¬ (b + 1 < C_rev.verts.length) := by rw [hL_rev]; exact hbl
                  simp only [hnbl_rev, ↓reduceIte]
                  rw [hC_rev_vert 0 (Nat.zero_le _)]
                  exact getElem_congr_idx _ _ (by omega)
              rw [e_bb, hnx_rev]
              exact ⟨hC1_last_G1.2, hC1_last_G1.1⟩
            obtain ⟨t_rev, _, ht_rev_le, htrev_int_ne2, _, _, ⟨m_rev, hm_rev, hm_rev_lt_trev, hm_rev_loc⟩, _⟩ :=
              min_V2_H_seg_first C_rev b hb1 (by omega) hC_rev_last_G1 hC_rev_H hC_rev_b_G1
            have htrev_le_bt1 : t_rev ≤ b - t₁ := by
              rcases Nat.lt_or_ge (b - t₁) t_rev with hlt | hle
              · exfalso
                have hne2 := htrev_int_ne2 (b - t₁) (by omega) hlt
                rw [hC_rev_vert (b - t₁) (by omega)] at hne2
                have h1 : C₁.verts[b - (b - t₁)]'(by omega) = C₁.verts[t₁]'(by omega) :=
                  getElem_congr_idx _ _ (by omega)
                rw [h1] at hne2; exact hne2 ht1_t2
              · exact hle
            have hm_rev_R0 : R₀.IsLocalMin φ (revEdgeIdx R₀.verts.length m_rev)
                (revEdgeIdx_lt R₀.len_ge (by rw [hL_rev] at hm_rev; rw [hR0_len]; exact hm_rev)) :=
              (R₀.reverse_isLocalMin φ m_rev hm_rev).mp hm_rev_loc
            have hm_rev_C1 : C₁.IsLocalMin φ ((b_next + revEdgeIdx R₀.verts.length m_rev) % C₁.verts.length)
                (Nat.mod_lt _ hC1_pos) :=
              (C₁.rotate_isLocalMin φ b_next hb_next _ _).mp hm_rev_R0
            have hidx_eq : (b_next + revEdgeIdx R₀.verts.length m_rev) % C₁.verts.length = b - 1 - m_rev := by
              rw [hR0_len]
              have hml : m_rev + 1 < C₁.verts.length := by omega
              dsimp [revEdgeIdx]; simp only [hml, ↓reduceIte]
              dsimp [b_next]
              by_cases hbl : b + 1 < C₁.verts.length
              · rw [Nat.mod_eq_of_lt hbl,
                    show (b + 1) + (C₁.verts.length - 2 - m_rev) = C₁.verts.length + (b - 1 - m_rev) by omega,
                    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              · have hbeq : b = C₁.verts.length - 1 := by omega
                rw [show b + 1 = C₁.verts.length by omega, Nat.mod_self, Nat.zero_add,
                    Nat.mod_eq_of_lt (by omega)]; omega
            refine ⟨m₁, (b_next + revEdgeIdx R₀.verts.length m_rev) % C₁.verts.length, hm1,
              Nat.mod_lt _ hC1_pos, ?_, hm1_loc, hm_rev_C1⟩
            rw [hidx_eq]; omega

private theorem type2_cycles_two_minima {n : Nat} (G H : SimpleGraph n) (inH : Fin n → Bool)
    (vtype : Fin n → Fin 3)
    (hswell : IsSwellWithoutC G H inH vtype)
    (φH : EdgeLabeling H) (hgoodH : IsGood H φH) (k : Int)
    (hdec : IsDecent H inH vtype φH k)
    (φ₁ : EdgeLabeling (G.induced (fun v => inG1 inH vtype v = true)))
    (hgood₁ : IsGood (G.induced (fun v => inG1 inH vtype v = true)) φ₁)
    (hblk : HasBlockInteriorMin G H inH vtype φH)
    (φ : EdgeLabeling G) (M_H M₁ s1 : Int)
    (classify : ∀ {a b : Fin n}, G.adj a b →
      isF1Edge inH vtype a b = true ∨
      (inG1 inH vtype a = true ∧ inG1 inH vtype b = true) ∨ H.adj a b)
    (_excl_F_G1 : ∀ {a b : Fin n}, isF1Edge inH vtype a b = true →
      ¬ (inG1 inH vtype a = true ∧ inG1 inH vtype b = true))
    (_excl_F_H : ∀ {a b : Fin n}, isF1Edge inH vtype a b = true → ¬ H.adj a b)
    (_excl_G1_H : ∀ {a b : Fin n}, inG1 inH vtype a = true → inG1 inH vtype b = true → ¬ H.adj a b)
    (hG1_bounds : ∀ u v, inG1 inH vtype u = true → inG1 inH vtype v = true →
      M_H + 1 ≤ φ.val u v ∧ φ.val u v ≤ M_H + M₁)
    (hG1_val : ∀ u v, inG1 inH vtype u = true → inG1 inH vtype v = true →
      φ.val u v = φ₁.val u v + s1)
    (hHm_bounds : ∀ u v, H.adj u v → φH.val u v < k → 1 ≤ φ.val u v ∧ φ.val u v ≤ M_H)
    (hHp_bounds : ∀ u v, H.adj u v → ¬ (φH.val u v < k) → M_H + M₁ + 1 ≤ φ.val u v)
    (hH_order : ∀ u v x y, H.adj u v → H.adj x y → (φH.val u v < φH.val x y ↔ φ.val u v < φ.val x y))
    (hF_lt_H : ∀ u v x y, isF1Edge inH vtype u v = true → H.adj x y → φ.val u v < φ.val x y)
    (hF_lt_G1 : ∀ u v x y, isF1Edge inH vtype u v = true →
      inG1 inH vtype x = true → inG1 inH vtype y = true → φ.val u v < φ.val x y) :
    ∀ C : SimpleCycle G, HasTwoLocalMin C φ := fun C =>
  type2_case123 G H inH vtype hswell φH hgoodH k hdec φ₁ hgood₁ hblk φ M_H M₁ s1
    classify hG1_bounds hG1_val hHm_bounds hHp_bounds hH_order hF_lt_H hF_lt_G1 C
    (fun h1 h2 h3 =>
      type2_case4 G H inH vtype hswell φH k hdec φ M_H M₁
        classify hG1_bounds hHm_bounds hHp_bounds hH_order C h1 h2 h3)

/-- **Theorem C (Type-2 Absorption — Unified BFT11 + Lemma 3)**:
    Let `H ⊆ G` be a typed subgraph (`inH`, `vtype : Fin n → Fin 3`) satisfying
    `IsSwellWithoutC` (including the audited induced hypothesis on `(V₀ ∪ V₁) × V(H)`),
    with a decent edge-labeling `(φH, k)` on `H`, a good edge-labeling `φ₁` on
    `G₁ = G - (V₀ ∪ V₁)`, and the Lemma 3 interior-local-minimum condition on every
    `H`-path between distinct type-1 neighbors of the same external vertex (`HasBlockInteriorMin`).
    Then `G` admits a good edge-labeling (`type2Labeling`). -/
theorem type2_absorption {n : Nat} (G H : SimpleGraph n) (inH : Fin n → Bool)
    (vtype : Fin n → Fin 3)
    (hswell : IsSwellWithoutC G H inH vtype)
    (φH : EdgeLabeling H) (hgoodH : IsGood H φH) (k : Int)
    (hdec : IsDecent H inH vtype φH k)
    (φ₁ : EdgeLabeling (G.induced (fun v => inG1 inH vtype v = true)))
    (hgood₁ : IsGood (G.induced (fun v => inG1 inH vtype v = true)) φ₁)
    (hblk : HasBlockInteriorMin G H inH vtype φH) :
    HasGoodLabeling G := by
  let φ := type2Labeling G H inH vtype hswell hdec.no_t2_t2 φ₁ φH k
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
  have hF_neg : ∀ u v, isF1Edge inH vtype u v = true → φ.val u v ≤ -1 := fun u v hf => by
    have hlt := edgeCode_lt_bound n u v
    dsimp only [φ, type2Labeling]; simp only [hf, ↓reduceIte]; omega
  have hG1_bounds : ∀ u v, inG1 inH vtype u = true → inG1 inH vtype v = true →
      M_H + 1 ≤ φ.val u v ∧ φ.val u v ≤ M_H + M₁ := fun u v hu hv => by
    have hf : ¬ (isF1Edge inH vtype u v = true) := fun h => excl_F_G1 h ⟨hu, hv⟩
    have b1 := φ₁.normalize_bounds u v
    dsimp only [φ, type2Labeling, M_H, M₁]
    simp only [hf, hu, hv, and_self, Bool.false_eq_true, ↓reduceIte]; omega
  have hG1_val : ∀ u v, inG1 inH vtype u = true → inG1 inH vtype v = true →
      φ.val u v = φ₁.val u v + (boundAbs φ₁ + 1 + M_H) := fun u v hu hv => by
    have hf : ¬ (isF1Edge inH vtype u v = true) := fun h => excl_F_G1 h ⟨hu, hv⟩
    dsimp only [φ, type2Labeling, M_H, EdgeLabeling.normalize, EdgeLabeling.shift]
    simp only [hf, hu, hv, and_self, Bool.false_eq_true, ↓reduceIte]; omega
  have hHm_bounds : ∀ u v, H.adj u v → φH.val u v < k →
      1 ≤ φ.val u v ∧ φ.val u v ≤ M_H := fun u v hadj hk => by
    have hf : ¬ (isF1Edge inH vtype u v = true) := fun h => excl_F_H h hadj
    have hg : ¬ (inG1 inH vtype u = true ∧ inG1 inH vtype v = true) :=
      fun h => excl_G1_H h.1 h.2 hadj
    have bH := φH.normalize_bounds u v
    dsimp only [φ, type2Labeling, M_H]
    simp only [hf, hg, hk, Bool.false_eq_true, ↓reduceIte]; omega
  have hHp_bounds : ∀ u v, H.adj u v → ¬ (φH.val u v < k) →
      M_H + M₁ + 1 ≤ φ.val u v := fun u v hadj hnk => by
    have hf : ¬ (isF1Edge inH vtype u v = true) := fun h => excl_F_H h hadj
    have hg : ¬ (inG1 inH vtype u = true ∧ inG1 inH vtype v = true) :=
      fun h => excl_G1_H h.1 h.2 hadj
    have bH := φH.normalize_bounds u v
    dsimp only [φ, type2Labeling, M_H, M₁]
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
    dsimp only [φ, type2Labeling, M_H, M₁, EdgeLabeling.normalize, EdgeLabeling.shift]
    simp only [hfu, hgu, hfx, hgx, Bool.false_eq_true, ↓reduceIte]
    by_cases hku : φH.val u v < k <;> by_cases hkx : φH.val x y < k
    · simp only [hku, hkx, ↓reduceIte]; omega
    · simp only [hku, hkx, ↓reduceIte]; constructor <;> intro <;> omega
    · simp only [hku, hkx, ↓reduceIte]; constructor <;> intro <;> omega
    · simp only [hku, hkx, ↓reduceIte]; omega
  have hF_lt_H : ∀ u v x y, isF1Edge inH vtype u v = true → H.adj x y → φ.val u v < φ.val x y := by
    intro u v x y hf hx
    have := hF_neg u v hf
    by_cases hk : φH.val x y < k
    · have := hHm_bounds x y hx hk; omega
    · have := hHp_bounds x y hx hk; omega
  have hF_lt_G1 : ∀ u v x y, isF1Edge inH vtype u v = true →
      inG1 inH vtype x = true → inG1 inH vtype y = true → φ.val u v < φ.val x y := by
    intro u v x y hf hx hy
    have := hF_neg u v hf
    have := hG1_bounds x y hx hy; omega
  exact type2_cycles_two_minima G H inH vtype hswell φH hgoodH k hdec φ₁ hgood₁ hblk
    φ M_H M₁ (boundAbs φ₁ + 1 + M_H) classify excl_F_G1 excl_F_H excl_G1_H
    hG1_bounds hG1_val hHm_bounds hHp_bounds hH_order hF_lt_H hF_lt_G1

/-! ## Counterexample: Necessity of the `V₁(H) × V₂(H)` Induced Hypothesis -/

/-- Exhaustive case split on `Fin 4`. -/
private theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ x : Fin 4, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

/-- Counterexample graph `G_ce` on 4 vertices (`{0,1,2,3}`): `K₄` minus edge `0-3`.
    Has a triangle `0-1-2` because of the missing induced `V₁ × V₂` chord `1-2`. -/
def G_ce : SimpleGraph 4 where
  adj u v := u ≠ v ∧ ¬ (u = 0 ∧ v = 3) ∧ ¬ (u = 3 ∧ v = 0)
  symm h := ⟨h.1.symm, fun h03 => h.2.2 ⟨h03.2, h03.1⟩, fun h30 => h.2.1 ⟨h30.2, h30.1⟩⟩
  loopless _ h := h.1 rfl

/-- Typed subgraph `H_ce` on `{1, 2, 3}` with edges `{1-3, 3-2}` (`P₃` without chord `1-2`). -/
def H_ce : SimpleGraph 4 where
  adj u v := (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 3)
  symm h := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  loopless _ h := by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> revert h <;> decide

def inH_ce : Fin 4 → Bool := fun x => x != 0

def vtype_ce : Fin 4 → Fin 3 := fun x => if x = 1 then 1 else if x = 2 then 2 else 0

def φH_ce : EdgeLabeling H_ce where
  val u v := if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then 2
    else if (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 3) then 0 else -1
  symm := by
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;> decide
  adj_inj {u v x y} huv hxy heq := by
    have aux : ∀ u v x y : Fin 4, H_ce.adj u v → H_ce.adj x y →
        (if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then (2 : Int)
          else if (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 3) then 0 else -1) =
        (if (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) then 2
          else if (x = 3 ∧ y = 2) ∨ (x = 2 ∧ y = 3) then 0 else -1) →
        (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
      refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
        refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
        simp [H_ce] <;> decide
    exact aux u v x y huv hxy heq

def φ1_ce : EdgeLabeling (G_ce.induced (fun v => inG1 inH_ce vtype_ce v = true)) where
  val _ _ := 1
  symm _ _ := rfl
  adj_inj {u v x y} huv hxy _ := by
    have aux : ∀ u v x y : Fin 4,
        (G_ce.induced (fun v => inG1 inH_ce vtype_ce v = true)).adj u v →
        (G_ce.induced (fun v => inG1 inH_ce vtype_ce v = true)).adj x y →
        (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
      refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
        refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
        simp [SimpleGraph.induced, inG1, inH_ce, vtype_ce, G_ce] <;> decide
    exact aux u v x y huv hxy

/-- **Necessity Counterexample**: Every hypothesis of `type2_absorption` EXCEPT the
    `V₁(H) × V₂(H)` induced condition holds on `(G_ce, H_ce, inH_ce, vtype_ce)`, yet
    `¬ HasGoodLabeling G_ce`. -/
theorem not_type2_absorption_without_induced :
    (∀ u v, H_ce.adj u v → inH_ce u = true ∧ inH_ce v = true ∧ G_ce.adj u v) ∧
    (∀ u v, inH_ce u = true → inH_ce v = true →
      (vtype_ce u = 0 ∨ vtype_ce v = 0 ∨ (vtype_ce u = 1 ∧ vtype_ce v = 1)) →
      G_ce.adj u v → H_ce.adj u v) ∧
    (∀ v a, inH_ce v = true → vtype_ce v = 0 → inH_ce a = false → ¬ G_ce.adj a v) ∧
    (∀ v a₁ a₂, inH_ce v = true → vtype_ce v = 1 →
      inH_ce a₁ = false → inH_ce a₂ = false → G_ce.adj a₁ v → G_ce.adj a₂ v → a₁ = a₂) ∧
    IsGood H_ce φH_ce ∧
    IsDecent H_ce inH_ce vtype_ce φH_ce 1 ∧
    IsGood (G_ce.induced (fun v => inG1 inH_ce vtype_ce v = true)) φ1_ce ∧
    HasBlockInteriorMin G_ce H_ce inH_ce vtype_ce φH_ce ∧
    ¬ HasGoodLabeling G_ce := by
  have hsub : ∀ u v, H_ce.adj u v → inH_ce u = true ∧ inH_ce v = true ∧ G_ce.adj u v := by
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      simp [H_ce, inH_ce, G_ce] <;> decide
  have hind01 : ∀ u v, inH_ce u = true → inH_ce v = true →
      (vtype_ce u = 0 ∨ vtype_ce v = 0 ∨ (vtype_ce u = 1 ∧ vtype_ce v = 1)) →
      G_ce.adj u v → H_ce.adj u v := by
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      simp [inH_ce, vtype_ce, G_ce, H_ce] <;> decide
  have ht0 : ∀ v a, inH_ce v = true → vtype_ce v = 0 → inH_ce a = false → ¬ G_ce.adj a v := by
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      simp [inH_ce, vtype_ce, G_ce] <;> decide
  have ht1 : ∀ v a₁ a₂, inH_ce v = true → vtype_ce v = 1 →
      inH_ce a₁ = false → inH_ce a₂ = false → G_ce.adj a₁ v → G_ce.adj a₂ v → a₁ = a₂ := by
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [inH_ce, vtype_ce, G_ce] <;> decide
  have hgoodH : IsGood H_ce φH_ce := by
    apply good_of_cycles_two_minima
    intro C; exfalso
    have hlen := C.len_ge
    have h01 := isAdjChain_get C.adjChain 0 (by omega)
    have h12 := isAdjChain_get C.adjChain 1 (by omega)
    have h23 := C.edge_adj 2 (by omega)
    have hnod02 : C.verts[0]'(by omega) ≠ C.verts[2]'(by omega) := fun h => by
      have := nodup_getElem_inj C.nodup (by omega) (by omega) h; omega
    have hnod13 : C.verts[1]'(by omega) ≠ C.verts[nextIdx C.verts.length 2]'(nextIdx_lt (by omega)) := fun h => by
      have := nodup_getElem_inj C.nodup (by omega) (nextIdx_lt (by omega)) h
      dsimp [nextIdx] at this; split at this <;> omega
    have hnod12 : C.verts[1]'(by omega) ≠ C.verts[2]'(by omega) := fun h => by
      have := nodup_getElem_inj C.nodup (by omega) (by omega) h; omega
    have h_mid3 : ∀ a b c : Fin 4, H_ce.adj a b → H_ce.adj b c → a ≠ c → b = 3 := by
      refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
        refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [H_ce] <;> decide
    have hb1 := h_mid3 _ _ _ h01 h12 hnod02
    have hb2 := h_mid3 _ _ _ h12 h23 hnod13
    exact hnod12 (hb1.trans hb2.symm)
  have hdec : IsDecent H_ce inH_ce vtype_ce φH_ce 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
        simp [inH_ce, vtype_ce, H_ce] <;> decide
    · refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
        refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [inH_ce, vtype_ce, H_ce] <;> decide
    · refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
        simp [inH_ce, vtype_ce, H_ce] <;> decide
    · intro s hs hne hlen hhu hhv htu htv _
      exfalso
      have hhd_eq : s.head hne = s[0]'(by omega) := (@List.getElem_zero _ _ (by omega)).symm
      have hlt_eq : s.getLast hne = s[s.length - 1]'(by omega) := List.getLast_eq_getElem _
      rw [hhd_eq] at htu; rw [hlt_eq] at htv
      have h_eq2 : ∀ x : Fin 4, vtype_ce x = 2 → x = 2 := by
        refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [vtype_ce] <;> decide
      have h0L := nodup_getElem_inj hs.2.1 (by omega) (by omega) ((h_eq2 _ htu).trans (h_eq2 _ htv).symm)
      omega
    · intro s hs hne hlen hhu hhv htu htv hint
      have hhd_eq : s.head hne = s[0]'(by omega) := (@List.getElem_zero _ _ (by omega)).symm
      have hlt_eq : s.getLast hne = s[s.length - 1]'(by omega) := List.getLast_eq_getElem _
      have h_eq1 : ∀ x : Fin 4, vtype_ce x = 1 → x = 1 := by
        refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [vtype_ce] <;> decide
      have h_eq2 : ∀ x : Fin 4, vtype_ce x = 2 → x = 2 := by
        refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [vtype_ce] <;> decide
      have h_eq0 : ∀ x : Fin 4, inH_ce x = true → vtype_ce x = 0 → x = 3 := by
        refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [inH_ce, vtype_ce] <;> decide
      have hs0 : s[0]'(by omega) = 1 := h_eq1 _ (by rw [← hhd_eq]; exact htu)
      have hsL : s[s.length - 1]'(by omega) = 2 := h_eq2 _ (by rw [← hlt_eq]; exact htv)
      have hs1 : s[1]'(by omega) = 3 :=
        h_eq0 _ (hint 1 ⟨by omega, by omega⟩).1 (hint 1 ⟨by omega, by omega⟩).2
      have hadj12 := isAdjChain_get hs.2.2 1 (by omega)
      rw [hs1] at hadj12
      have h3_nbr : ∀ z : Fin 4, H_ce.adj 3 z → z = 1 ∨ z = 2 := by
        refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [H_ce] <;> decide
      have hs2_2 : s[2]'(by omega) = 1 ∨ s[2]'(by omega) = 2 := h3_nbr _ hadj12
      have hs2_ne1 : s[2]'(by omega) ≠ 1 := fun h => by
        have := nodup_getElem_inj hs.2.1 (by omega : 2 < s.length) (by omega : 0 < s.length) (h.trans hs0.symm)
        omega
      have hs2 : s[2]'(by omega) = 2 := hs2_2.resolve_left hs2_ne1
      have hlen_eq : s.length = 3 := by
        have := nodup_getElem_inj hs.2.1 (by omega : 2 < s.length) (by omega : s.length - 1 < s.length) (hs2.trans hsL.symm)
        omega
      refine ⟨1, by omega, by omega, ⟨?_, ?_⟩, Or.inr ?_⟩
      · intro _
        have h0' : s[0]'(by omega) = 1 := hs0
        have h1' : s[1]'(by omega) = 3 := hs1
        have h2' : s[2]'(by omega) = 2 := hs2
        simp only [pathEdgeLabel, Nat.sub_self, Nat.zero_add, h0', h1', h2']
        dsimp [φH_ce]; decide
      · intro hbad; omega
      · have h1' : s[1]'(by omega) = 3 := hs1
        have h2' : s[2]'(by omega) = 2 := hs2
        simp only [pathEdgeLabel, h1', h2']
        dsimp [φH_ce]; decide
  have hgood1 : IsGood (G_ce.induced (fun v => inG1 inH_ce vtype_ce v = true)) φ1_ce := by
    apply good_of_cycles_two_minima
    intro C; exfalso
    have hlen := C.len_ge
    have hg0 : inG1 inH_ce vtype_ce (C.verts[0]'(by omega)) = true := (isAdjChain_get C.adjChain 0 (by omega)).1
    have hg1 : inG1 inH_ce vtype_ce (C.verts[1]'(by omega)) = true := (isAdjChain_get C.adjChain 0 (by omega)).2.1
    have hg2 : inG1 inH_ce vtype_ce (C.verts[2]'(by omega)) = true := (isAdjChain_get C.adjChain 1 (by omega)).2.1
    have h01 : C.verts[0]'(by omega) ≠ C.verts[1]'(by omega) := fun h => by
      have := nodup_getElem_inj C.nodup (by omega) (by omega) h; omega
    have h02 : C.verts[0]'(by omega) ≠ C.verts[2]'(by omega) := fun h => by
      have := nodup_getElem_inj C.nodup (by omega) (by omega) h; omega
    have h12 : C.verts[1]'(by omega) ≠ C.verts[2]'(by omega) := fun h => by
      have := nodup_getElem_inj C.nodup (by omega) (by omega) h; omega
    have h_only2 : ∀ a b c : Fin 4,
        inG1 inH_ce vtype_ce a = true → inG1 inH_ce vtype_ce b = true → inG1 inH_ce vtype_ce c = true →
        a ≠ b → a ≠ c → b ≠ c → False := by
      refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
        refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [inG1, inH_ce, vtype_ce] <;> decide
    exact h_only2 _ _ _ hg0 hg1 hg2 h01 h02 h12
  have hblk : HasBlockInteriorMin G_ce H_ce inH_ce vtype_ce φH_ce := by
    intro a w₁ w₂ s hs hne _ hw1_in hw2_in hw1_t hw2_t hne_w
    exfalso
    have h_eq1 : ∀ x : Fin 4, inH_ce x = true → vtype_ce x = 1 → x = 1 := by
      refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [inH_ce, vtype_ce] <;> decide
    exact hne_w ((h_eq1 w₁ hw1_in hw1_t).trans (h_eq1 w₂ hw2_in hw2_t).symm)
  have hnot_good : ¬ HasGoodLabeling G_ce := by
    rintro ⟨φ, hgood⟩
    let C : SimpleCycle G_ce :=
      { verts := [0, 1, 2]
        len_ge := by decide
        nodup := by decide
        adjChain := by
          apply isAdjChain_of_get (by decide)
          intro i hi
          have hlen3 : ([0, 1, 2] : List (Fin 4)).length = 3 := rfl
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · show G_ce.adj 0 1; dsimp [G_ce]; decide
          · show G_ce.adj 1 2; dsimp [G_ce]; decide
        close_adj := fun _ => by show G_ce.adj 2 0; dsimp [G_ce]; decide }
    obtain ⟨i, j, hi, hj, hne, hmi, hmj⟩ := cycles_two_minima_of_good hgood C
    have hlen : C.verts.length = 3 := rfl
    have hm0 : C.IsLocalMin φ 0 (by decide) → φ.val 0 1 < φ.val 2 0 ∧ φ.val 0 1 < φ.val 1 2 := id
    have hm1 : C.IsLocalMin φ 1 (by decide) → φ.val 1 2 < φ.val 0 1 ∧ φ.val 1 2 < φ.val 2 0 := id
    have hm2 : C.IsLocalMin φ 2 (by decide) → φ.val 2 0 < φ.val 1 2 ∧ φ.val 2 0 < φ.val 0 1 := id
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact absurd rfl hne
    · have hi' := hm0 hmi; have hj' := hm1 hmj; omega
    · have hi' := hm0 hmi; have hj' := hm2 hmj; omega
    · have hi' := hm1 hmi; have hj' := hm0 hmj; omega
    · exact absurd rfl hne
    · have hi' := hm1 hmi; have hj' := hm2 hmj; omega
    · have hi' := hm2 hmi; have hj' := hm0 hmj; omega
    · have hi' := hm2 hmi; have hj' := hm1 hmj; omega
    · exact absurd rfl hne
  exact ⟨hsub, hind01, ht0, ht1, hgoodH, hdec, hgood1, hblk, hnot_good⟩

end Problem14

/-! ## Axiom Audits for All Five Theorems + Counterexample -/

#print axioms Problem14.lemma3_star_separated_cut
#print axioms Problem14.leaf_boundary_island_lemma
#print axioms Problem14.lemma3B_edge_split
#print axioms Problem14.lemma3C_post_F_escape
#print axioms Problem14.type2_absorption
#print axioms Problem14.not_type2_absorption_without_induced

