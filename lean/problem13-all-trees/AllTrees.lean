/-
AllTrees.lean: Formalization of the 5-statement simultaneous strong induction
for all trees on n ≥ 2 vertices:
  (P1) Fs(T, u) + Fs(T, v) ≥ α(T) for every edge uv
  (P2) ∀ r, ∃ w ∈ N(r), Fs(T, r) + Fs(T, w) ≥ α(T) + 1
  (P3) 2 * Fs(T, r) ≥ α(T) - 1
  (D2) 2 * Fs(T, {u, v}) ≥ α(T) - 1
  (D3) Fs(T, v) + Fs(T, {u, v}) ≥ α(T)
and Corollary (L1): α(T) = α(T - r) + 1 → 2 * Fs(T, r) ≥ α(T).
Zero sorry, zero native_decide, standard axioms only.
-/

import Graph
import TreeDecomp
import Gadgets

namespace Problem13

open SimpleGraph

/-! ## Simultaneous Induction Statement -/

/-- Bundle of the five simultaneous inductive claims `(P1)`, `(P2)`, `(P3)`, `(D2)`, `(D3)`. -/
structure AllFiveClaims {n : Nat} (G : SimpleGraph n) : Prop where
  P1 : ∀ u v : Fin n, G.adj u v → Fs1 G u + Fs1 G v ≥ alpha G
  P2 : ∀ r : Fin n, ∃ w : Fin n, G.adj r w ∧ Fs1 G r + Fs1 G w ≥ alpha G + 1
  P3 : ∀ r : Fin n, 2 * Fs1 G r ≥ alpha G - 1
  D2 : ∀ u v : Fin n, G.adj u v → 2 * Fs2 G u v ≥ alpha G - 1
  D3 : ∀ u v : Fin n, G.adj u v → Fs1 G v + Fs2 G u v ≥ alpha G

/-! ## List, Neighbor-Partition, and Alpha Helpers -/

private theorem sumNat_map_add_one {α : Type} (l : List α) (f : α → Nat) :
    sumNat (l.map (fun x => f x + 1)) = sumNat (l.map f) + l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, sumNat_cons, List.length_cons]
    omega

private theorem sumNat_append_map {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    sumNat ((l₁ ++ l₂).map f) = sumNat (l₁.map f) + sumNat (l₂.map f) := by
  rw [List.map_append, sumNat_append]

private theorem exists_eq_singleton_of_len_one {α : Type} :
    ∀ {l : List α}, l.length = 1 → ∃ x, l = [x]
  | [x], _ => ⟨x, rfl⟩

private theorem exists_two_of_len_ge_two {α : Type} :
    ∀ {l : List α}, 2 ≤ l.length → ∃ x y rest, l = x :: y :: rest
  | x :: y :: rest, _ => ⟨x, y, rest, rfl⟩

private theorem exists_three_of_len_ge_three {α : Type} :
    ∀ {l : List α}, 3 ≤ l.length → ∃ x y z rest, l = x :: y :: z :: rest
  | x :: y :: z :: rest, _ => ⟨x, y, z, rest, rfl⟩

private theorem deg_pos_of_connected {n : Nat} {G : SimpleGraph n}
    (hconn : Connected G) (hn : 2 ≤ n) (r : Fin n) : 1 ≤ G.deg r := by
  have hex : ∃ w : Fin n, w ≠ r := by
    by_cases hr0 : r.val = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have := congrArg Fin.val h; simp [hr0] at this
    · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
      have := congrArg Fin.val h; simp at this; exact hr0 this.symm
  obtain ⟨w, hw⟩ := hex
  obtain ⟨p⟩ := hconn r w
  cases p with
  | nil => exact absurd rfl hw
  | cons h _ => exact deg_pos_of_adj h

private theorem length_neighbors_eq_leaf_add_nontriv {n : Nat} {G : SimpleGraph n} (r : Fin n) :
    (leafNeighbors G r).length + (nontrivNeighbors G r).length = G.deg r := by
  rw [G.deg_eq_neighbors_length]
  dsimp [leafNeighbors, nontrivNeighbors]
  simp only [← List.countP_eq_length_filter]
  have hdisj : ∀ c ∈ G.neighbors r,
      ¬ (decide (G.deg c = 1) = true ∧ decide (2 ≤ G.deg c) = true) := by
    intro c _ ⟨h1, h2⟩
    simp at h1 h2; omega
  have hsp := countP_disjoint_or (fun c => decide (G.deg c = 1))
    (fun c => decide (2 ≤ G.deg c)) (fun _ => true) (G.neighbors r) hdisj
  have h1 : (G.neighbors r).countP (fun c => decide (G.deg c = 1) && true) =
      (G.neighbors r).countP (fun c => decide (G.deg c = 1)) := by
    apply countP_congr; intro c _; simp
  have h2 : (G.neighbors r).countP (fun c => decide (2 ≤ G.deg c) && true) =
      (G.neighbors r).countP (fun c => decide (2 ≤ G.deg c)) := by
    apply countP_congr; intro c _; simp
  have hall : (G.neighbors r).countP (fun c => (decide (G.deg c = 1) || decide (2 ≤ G.deg c)) && true) =
      (G.neighbors r).length := by
    have heq : (G.neighbors r).countP (fun c => (decide (G.deg c = 1) || decide (2 ≤ G.deg c)) && true) =
        (G.neighbors r).countP (fun _ => true) := by
      apply countP_congr
      intro c hc
      have hdc := deg_pos_of_adj (G.symm ((G.mem_neighbors).mp hc))
      by_cases h : G.deg c = 1
      · simp [h]
      · have h2le : 2 ≤ G.deg c := by omega
        simp [h2le]
    rw [heq, List.countP_true]
  omega

private theorem leafNeighbors_add_nontriv_pos {n : Nat} {G : SimpleGraph n}
    (hT : IsTree G) (hn : 2 ≤ n) (r : Fin n) :
    1 ≤ (leafNeighbors G r).length + (nontrivNeighbors G r).length := by
  rw [length_neighbors_eq_leaf_add_nontriv]
  exact deg_pos_of_connected hT.connected hn r

private theorem leaf_and_nontriv_edge_partition {n : Nat} {G : SimpleGraph n}
    {u v : Fin n} (huv : G.adj u v) :
    (leafNeighborsEdge G u v).length + (nontrivNeighborsEdge G u v).length + 1 = G.deg u := by
  have hv_mem : v ∈ G.neighbors u := (G.mem_neighbors).mpr huv
  rw [G.deg_eq_neighbors_length]
  dsimp [leafNeighborsEdge, nontrivNeighborsEdge, leafNeighbors, nontrivNeighbors]
  simp only [List.filter_filter, ← List.countP_eq_length_filter]
  have hdisj : ∀ c ∈ G.neighbors u,
      ¬ ((decide (G.deg c = 1) && decide (c ≠ v)) = true ∧
         (decide (2 ≤ G.deg c) && decide (c ≠ v)) = true) := by
    intro c _ ⟨h1, h2⟩
    simp at h1 h2; omega
  have hsp := countP_disjoint_or
    (fun c => decide (G.deg c = 1) && decide (c ≠ v))
    (fun c => decide (2 ≤ G.deg c) && decide (c ≠ v))
    (fun _ => true) (G.neighbors u) hdisj
  have hdisj2 : ∀ c ∈ G.neighbors u,
      ¬ (((decide (G.deg c = 1) && decide (c ≠ v)) ||
          (decide (2 ≤ G.deg c) && decide (c ≠ v))) = true ∧
         decide (c = v) = true) := by
    intro c _ ⟨h1, h2⟩
    simp at h1 h2
    rcases h1 with ⟨_, hne⟩ | ⟨_, hne⟩ <;> exact hne h2
  have hsp2 := countP_disjoint_or
    (fun c => (decide (G.deg c = 1) && decide (c ≠ v)) ||
              (decide (2 ≤ G.deg c) && decide (c ≠ v)))
    (fun c => decide (c = v))
    (fun _ => true) (G.neighbors u) hdisj2
  have hall : (G.neighbors u).countP (fun c =>
      (((decide (G.deg c = 1) && decide (c ≠ v)) ||
        (decide (2 ≤ G.deg c) && decide (c ≠ v))) || decide (c = v)) && true) =
      (G.neighbors u).length := by
    have heq : (G.neighbors u).countP (fun c =>
        (((decide (G.deg c = 1) && decide (c ≠ v)) ||
          (decide (2 ≤ G.deg c) && decide (c ≠ v))) || decide (c = v)) && true) =
        (G.neighbors u).countP (fun _ => true) := by
      apply countP_congr
      intro c hc
      by_cases hcv : c = v
      · subst hcv; simp
      · have hdc := deg_pos_of_adj (G.symm ((G.mem_neighbors).mp hc))
        by_cases h1 : G.deg c = 1
        · simp [h1, hcv]
        · have h2le : 2 ≤ G.deg c := by omega
          simp [h2le, hcv]
    rw [heq, List.countP_true]
  have hv_cnt : (G.neighbors u).countP (fun c => decide (c = v) && true) = 1 := by
    have hnd := G.nodup_neighbors u
    have h1 : (G.neighbors u).countP (fun c => decide (c = v) && true) =
        ((G.neighbors u).filter (fun c => decide (c = v))).length := by
      rw [← List.countP_eq_length_filter]
      apply countP_congr; intro c _; simp
    rw [h1]
    have hndf := hnd.filter (fun c => decide (c = v))
    have hmemf : v ∈ (G.neighbors u).filter (fun c => decide (c = v)) := by
      simp [List.mem_filter, hv_mem]
    cases hf : (G.neighbors u).filter (fun c => decide (c = v)) with
    | nil => rw [hf] at hmemf; simp at hmemf
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons b _ =>
        rw [hf] at hndf
        have ha : a = v := by
          have := List.mem_filter.mp (hf ▸ List.mem_cons_self); simpa using this.2
        have hb : b = v := by
          have := List.mem_filter.mp (hf ▸ List.mem_cons_of_mem _ List.mem_cons_self); simpa using this.2
        exact absurd (ha.trans hb.symm)
          (fun heq => (List.nodup_cons.mp hndf).1 (heq ▸ List.mem_cons_self))
  have hl_eq : (G.neighbors u).countP (fun a => decide ¬a = v && decide (G.deg a = 1)) =
      (G.neighbors u).countP (fun c => (decide (G.deg c = 1) && decide (c ≠ v)) && true) := by
    apply countP_congr; intro c _; simp [Bool.and_comm]
  have hn_eq : (G.neighbors u).countP (fun a => decide ¬a = v && decide (2 ≤ G.deg a)) =
      (G.neighbors u).countP (fun c => (decide (2 ≤ G.deg c) && decide (c ≠ v)) && true) := by
    apply countP_congr; intro c _; simp [Bool.and_comm]
  omega

private theorem leafNeighborsEdge_add_nontriv_pos {n : Nat} {G : SimpleGraph n}
    {u v : Fin n} (huv : G.adj u v) (hdeg : 2 ≤ G.deg u) :
    1 ≤ (leafNeighborsEdge G u v).length + (nontrivNeighborsEdge G u v).length := by
  have h := leaf_and_nontriv_edge_partition huv
  omega

private theorem countP_any_disjoint_aux {n : Nat} {α : Type}
    (l : List α) (hnd : l.Nodup) (f : α → Fin n → Bool)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ v, ¬ (f a v = true ∧ f b v = true))
    (S : Fin n → Bool) :
    (List.finRange n).countP (fun v => l.any (fun a => f a v) && S v) =
      sumNat (l.map (fun a => (List.finRange n).countP (fun v => f a v && S v))) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have hna : a ∉ t := (List.nodup_cons.mp hnd).1
    have hdisj_t : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ∀ v, ¬ (f x v = true ∧ f y v = true) :=
      fun x hx y hy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    have hdisj_at : ∀ v ∈ List.finRange n,
        ¬ (f a v = true ∧ t.any (fun b => f b v) = true) := by
      intro v _ ⟨hfa, hft⟩
      simp only [List.any_eq_true] at hft
      obtain ⟨b, hb, hfb⟩ := hft
      have hne : a ≠ b := fun h => hna (h ▸ hb)
      exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hne v ⟨hfa, hfb⟩
    have hsp := countP_disjoint_or (f a) (fun v => t.any (fun b => f b v)) S (List.finRange n) hdisj_at
    have heq : (List.finRange n).countP (fun v => (a :: t).any (fun x => f x v) && S v) =
        (List.finRange n).countP (fun v => (f a v || t.any (fun x => f x v)) && S v) := by
      apply countP_congr; intro v _; simp [List.any_cons]
    rw [heq, hsp, ih hnd_t hdisj_t]
    simp

private theorem countP_leafList_eq_aux {n : Nat} (l : List (Fin n)) (hnd : l.Nodup) :
    (List.finRange n).countP (fun v => decide (v ∈ l)) = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have hna : a ∉ t := (List.nodup_cons.mp hnd).1
    have hdisj : ∀ v ∈ List.finRange n,
        ¬ (decide (v = a) = true ∧ decide (v ∈ t) = true) := by
      intro v _ ⟨h1, h2⟩
      simp at h1 h2; subst h1; exact hna h2
    have heq : (List.finRange n).countP (fun v => decide (v ∈ a :: t)) =
        (List.finRange n).countP (fun v => (decide (v = a) || decide (v ∈ t)) && true) := by
      apply countP_congr; intro v _; simp [List.mem_cons]
    have h1 : (List.finRange n).countP (fun v => decide (v = a) && true) = 1 := by
      simpa using countP_singleton_eq_one a
    have h2 : (List.finRange n).countP (fun v => decide (v ∈ t) && true) = t.length := by
      simpa using ih hnd_t
    rw [heq, countP_disjoint_or _ _ _ _ hdisj, h1, h2]
    simp; omega

private theorem countP_comp_le_alpha_aux {n : Nat} (G : SimpleGraph n)
    (U I : Fin n → Bool) (hI : IsIndep G I) :
    (List.finRange n).countP (fun v => U v && I v) ≤ alpha (induceGraph G U) := by
  let e := induceEmb G U
  have hpull : (List.finRange n).countP (fun v => U v && I v) = card (e.pull I) := by
    rw [e.card_pull_eq]
    apply countP_congr; intro v _; rw [induceEmb_inSet]
  rw [hpull]
  exact le_alpha_of_indep (e.isIndep_pull hI)

private theorem sumNat_map_le_aux {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumNat (l.map f) ≤ sumNat (l.map g) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, sumNat_cons]
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem Tu_partition_bound_aux {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v) {J : Fin n → Bool}
    (hJ : IsIndep G J) (hJsub : ∀ x, J x = true → comp G v u x = true) :
    card J ≤ (if J u then 1 else 0) +
      (leafNeighborsEdge G u v).length +
      sumNat ((nontrivNeighborsEdge G u v).map (fun c => alpha (induceGraph G (comp G u c)))) := by
  let isU : Fin n → Bool := fun x => decide (x = u)
  let isLeaf : Fin n → Bool := fun x => decide (x ∈ leafNeighborsEdge G u v)
  let isNT : Fin n → Bool := fun x => (nontrivNeighborsEdge G u v).any (fun c => comp G u c x)
  have hcover : ∀ x, comp G v u x = true → ((isU x || isLeaf x) || isNT x) = true := by
    intro x hxTu
    by_cases hxu : x = u
    · subst hxu; simp [isU]
    · obtain ⟨c, huc, hcx⟩ := comp_cover hT hxu
      have hcv : c ≠ v := by
        intro heq; subst heq
        exact comp_edge_disjoint hT huv x ⟨hxTu, hcx⟩
      have hdeg := deg_pos_of_adj (G.symm huc)
      by_cases hd1 : G.deg c = 1
      · have hxc := comp_eq_singleton_of_deg_one huc hd1 x hcx
        subst hxc
        simp [isLeaf, mem_leafNeighborsEdge.mpr ⟨huc, hd1, hcv⟩]
      · have hd2 : 2 ≤ G.deg c := by omega
        simp only [isNT, Bool.or_eq_true, List.any_eq_true]
        right; exact ⟨c, mem_nontrivNeighborsEdge.mpr ⟨huc, hd2, hcv⟩, hcx⟩
  have heq : card J = (List.finRange n).countP (fun x => ((isU x || isLeaf x) || isNT x) && J x) := by
    apply countP_congr; intro x _
    cases hJx : J x
    · simp
    · simp [hcover x (hJsub x hJx)]
  have hdisj_UL : ∀ x ∈ List.finRange n, ¬ (isU x = true ∧ isLeaf x = true) := by
    intro x _ ⟨h1, h2⟩
    simp [isU, isLeaf, mem_leafNeighborsEdge] at h1 h2
    subst h1; exact G.loopless x h2.1
  have hdisj_UL_NT : ∀ x ∈ List.finRange n, ¬ ((isU x || isLeaf x) = true ∧ isNT x = true) := by
    intro x _ ⟨h1, h2⟩
    simp only [isNT, List.any_eq_true] at h2
    obtain ⟨c, hc, hcx⟩ := h2
    have huc := (mem_nontrivNeighborsEdge.mp hc).1
    rcases Bool.or_eq_true _ _ |>.mp h1 with hU | hL
    · simp [isU] at hU; subst hU; rw [comp_r_false] at hcx; exact Bool.noConfusion hcx
    · simp only [isLeaf, decide_eq_true_eq, mem_leafNeighborsEdge] at hL
      have hxc := comp_unique_neighbor hT huc hcx hL.1
      subst hxc; have hc2 := (mem_nontrivNeighborsEdge.mp hc).2.1; omega
  have h1 := countP_disjoint_or (fun x => isU x || isLeaf x) isNT J (List.finRange n) hdisj_UL_NT
  have h2 := countP_disjoint_or isU isLeaf J (List.finRange n) hdisj_UL
  have hU_cnt : (List.finRange n).countP (fun x => isU x && J x) = if J u then 1 else 0 := by
    cases hJu : J u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [countP_eq_zero_iff]; intro x _
      by_cases hxu : x = u <;> simp_all [isU]
    · simp only [↓reduceIte]
      have hcon : (List.finRange n).countP (fun x => isU x && J x) =
          (List.finRange n).countP (fun x => decide (x = u)) := by
        apply countP_congr; intro x _; by_cases hxu : x = u <;> simp_all [isU]
      rw [hcon, countP_singleton_eq_one]
  have hL_cnt : (List.finRange n).countP (fun x => isLeaf x && J x) ≤ (leafNeighborsEdge G u v).length := by
    rw [← countP_leafList_eq_aux (leafNeighborsEdge G u v) (nodup_leafNeighborsEdge G u v)]
    exact countP_mono (fun x _ hx => by cases h : isLeaf x <;> simp_all [isLeaf])
  have hNT_cnt : (List.finRange n).countP (fun x => isNT x && J x) ≤
      sumNat ((nontrivNeighborsEdge G u v).map (fun c => alpha (induceGraph G (comp G u c)))) := by
    rw [countP_any_disjoint_aux (nontrivNeighborsEdge G u v) (nodup_nontrivNeighborsEdge G u v) (comp G u)]
    · exact sumNat_map_le_aux _ _ _ (fun c _ => countP_comp_le_alpha_aux G (comp G u c) J hJ)
    · intro c₁ hc₁ c₂ hc₂ hne x ⟨hx1, hx2⟩
      exact hne (comp_unique hT (mem_nontrivNeighborsEdge.mp hc₁).1
        (mem_nontrivNeighborsEdge.mp hc₂).1 hx1 hx2)
  omega

/-- Upper bound on `α(T_u)` at an edge `uv`, matching `alpha_le_at_vertex` on `T_u`. -/
theorem alpha_Tu_le {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v) :
    alpha (induceGraph G (comp G v u)) ≤
      (leafNeighborsEdge G u v).length +
      (if (leafNeighborsEdge G u v).length = 0 then 1 else 0) +
      sumNat ((nontrivNeighborsEdge G u v).map (fun c => alpha (induceGraph G (comp G u c)))) := by
  let e := induceEmb G (comp G v u)
  obtain ⟨I₀, hI₀, hcard₀⟩ := exists_indep_of_alpha (induceGraph G (comp G v u))
  let I : Fin n → Bool := e.put I₀ (fun _ => false)
  have hI_indep : IsIndep G I := by
    apply e.isIndep_put hI₀
    · intro _ _ _ _ _ ⟨ha, _⟩; exact Bool.noConfusion ha
    · intro _ _ _ ha _ _; exact Bool.noConfusion ha
  have hI_card : card I = alpha (induceGraph G (comp G v u)) := by
    dsimp [I]; rw [← hcard₀, e.card_put]
    have h0 : (List.finRange n).countP (fun x => !e.inSet x && false) = 0 := by simp
    omega
  have hI_sub : ∀ x, I x = true → comp G v u x = true := by
    intro x hx
    cases hxTu : comp G v u x
    · exfalso
      have hin : e.inSet x = false := by simp [e, induceEmb_inSet, hxTu]
      dsimp [I] at hx
      rw [e.put_outside I₀ _ hin] at hx
      exact Bool.noConfusion hx
    · rfl
  cases hIu : I u
  · have hb := Tu_partition_bound_aux hT huv hI_indep hI_sub
    rw [hIu] at hb
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hb
    omega
  · by_cases hs : (leafNeighborsEdge G u v).length = 0
    · have hb := Tu_partition_bound_aux hT huv hI_indep hI_sub
      rw [hIu] at hb
      simp only [hs, ↓reduceIte] at hb ⊢
      omega
    · have hex : ∃ l, l ∈ leafNeighborsEdge G u v := by
        cases hln : leafNeighborsEdge G u v with
        | nil => rw [hln] at hs; exact absurd rfl hs
        | cons l _ => exact ⟨l, List.mem_cons_self⟩
      obtain ⟨l, hl_mem⟩ := hex
      have hl_info := mem_leafNeighborsEdge.mp hl_mem
      have hul : G.adj u l := hl_info.1
      have hdeg : G.deg l = 1 := hl_info.2.1
      have hlv : l ≠ v := hl_info.2.2
      have hl_ne_u : l ≠ u := (G.ne_of_adj hul).symm
      let I' : Fin n → Bool := fun x => if x = u then false else if x = l then true else I x
      have hI'_indep : IsIndep G I' := by
        intro x y hxy ⟨hx, hy⟩
        by_cases hxu : x = u
        · subst hxu; simp [I'] at hx
        · by_cases hyu : y = u
          · subst hyu; simp [I'] at hy
          · by_cases hxl : x = l
            · subst hxl
              obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff x).mp hdeg
              exact hyu ((huniq y hxy).trans (huniq u (G.symm hul)).symm)
            · by_cases hyl : y = l
              · subst hyl
                obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff y).mp hdeg
                exact hxu ((huniq x (G.symm hxy)).trans (huniq u (G.symm hul)).symm)
              · simp [I', hxu, hxl] at hx
                simp [I', hyu, hyl] at hy
                exact hI_indep x y hxy ⟨hx, hy⟩
      have hI'_sub : ∀ x, I' x = true → comp G v u x = true := by
        intro x hx
        by_cases hxu : x = u
        · subst hxu; simp [I'] at hx
        · by_cases hxl : x = l
          · subst hxl
            exact comp_walkOn_mem (comp_self (G.symm huv))
              (.cons (by simp [G.ne_of_adj huv]) hul (.nil (by simp [hlv])))
          · simp [I', hxu, hxl] at hx
            exact hI_sub x hx
      have hI'_card : card I ≤ card I' := by
        have hIl : I l = false := by
          cases hIl' : I l
          · rfl
          · exfalso; exact hI_indep u l hul ⟨hIu, hIl'⟩
        have hsp := card_split (fun x => decide (x = u ∨ x = l)) I
        have hsp' := card_split (fun x => decide (x = u ∨ x = l)) I'
        have hout : (List.finRange n).countP (fun x => !decide (x = u ∨ x = l) && I' x) =
            (List.finRange n).countP (fun x => !decide (x = u ∨ x = l) && I x) := by
          apply countP_congr; intro x _
          by_cases hx : x = u ∨ x = l
          · simp [hx]
          · have hxu : x ≠ u := fun h => hx (Or.inl h)
            have hxl : x ≠ l := fun h => hx (Or.inr h)
            simp [I', hxu, hxl]
        have hdisj : ∀ x ∈ List.finRange n, ¬ (decide (x = u) = true ∧ decide (x = l) = true) := by
          intro x _ ⟨h1, h2⟩; simp at h1 h2; exact hl_ne_u (h2.symm.trans h1)
        have heq_in (f : Fin n → Bool) :
            (List.finRange n).countP (fun x => decide (x = u ∨ x = l) && f x) =
            (List.finRange n).countP (fun x => decide (x = u) && f x) +
            (List.finRange n).countP (fun x => decide (x = l) && f x) := by
          have hc : (List.finRange n).countP (fun x => decide (x = u ∨ x = l) && f x) =
              (List.finRange n).countP (fun x => (decide (x = u) || decide (x = l)) && f x) := by
            apply countP_congr; intro x _; simp
          rw [hc]
          exact countP_disjoint_or (fun x => decide (x = u)) (fun x => decide (x = l)) f _ hdisj
        have hcnt_u : (List.finRange n).countP (fun x => decide (x = u) && I x) = 1 := by
          have hc : (List.finRange n).countP (fun x => decide (x = u) && I x) =
              (List.finRange n).countP (fun x => decide (x = u)) := by
            apply countP_congr; intro x _; by_cases h : x = u <;> simp_all
          rw [hc, countP_singleton_eq_one]
        have hcnt_l : (List.finRange n).countP (fun x => decide (x = l) && I x) = 0 := by
          rw [countP_eq_zero_iff]; intro x _; by_cases h : x = l <;> simp_all
        have hcnt_u' : (List.finRange n).countP (fun x => decide (x = u) && I' x) = 0 := by
          rw [countP_eq_zero_iff]; intro x _; by_cases h : x = u <;> simp_all [I']
        have hcnt_l' : (List.finRange n).countP (fun x => decide (x = l) && I' x) = 1 := by
          have hc : (List.finRange n).countP (fun x => decide (x = l) && I' x) =
              (List.finRange n).countP (fun x => decide (x = l)) := by
            apply countP_congr; intro x _
            by_cases h : x = l
            · subst h; simp [I', hl_ne_u]
            · simp [h]
          rw [hc, countP_singleton_eq_one]
        rw [heq_in I, hcnt_u, hcnt_l] at hsp
        rw [heq_in I', hcnt_u', hcnt_l'] at hsp'
        omega
      have hI'u : I' u = false := by simp [I']
      have hb := Tu_partition_bound_aux hT huv hI'_indep hI'_sub
      rw [hI'u] at hb
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      omega

/-- Degree-2 chain bound on `T_u`: when `u` has no leaves in `T_u` and a unique
    nontrivial neighbor `a₁ ≠ v` in `T_u`, `α(T_u) ≤ 1 + s₁ + ∑ α(D_k)`. -/
theorem alpha_Tu_deg2_le {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v a₁ : Fin n} (huv : G.adj u v) (hua1 : G.adj u a₁)
    (hsu : leafNeighborsEdge G u v = []) (hntu : nontrivNeighborsEdge G u v = [a₁]) :
    alpha (induceGraph G (comp G v u)) ≤
      1 + (leafNeighborsEdge G a₁ u).length +
      sumNat ((nontrivNeighborsEdge G a₁ u).map (fun d => alpha (induceGraph G (comp G a₁ d)))) := by
  let e := induceEmb G (comp G v u)
  obtain ⟨I₀, hI₀, hcard₀⟩ := exists_indep_of_alpha (induceGraph G (comp G v u))
  let I : Fin n → Bool := e.put I₀ (fun _ => false)
  have hI_indep : IsIndep G I := by
    apply e.isIndep_put hI₀
    · intro _ _ _ _ _ ⟨ha, _⟩; exact Bool.noConfusion ha
    · intro _ _ _ ha _ _; exact Bool.noConfusion ha
  have hI_card : card I = alpha (induceGraph G (comp G v u)) := by
    dsimp [I]; rw [← hcard₀, e.card_put]
    have h0 : (List.finRange n).countP (fun x => !e.inSet x && false) = 0 := by simp
    omega
  have hI_sub : ∀ x, I x = true → comp G v u x = true := by
    intro x hx
    cases hxTu : comp G v u x
    · exfalso
      have hin : e.inSet x = false := by simp [e, induceEmb_inSet, hxTu]
      dsimp [I] at hx
      rw [e.put_outside I₀ _ hin] at hx
      exact Bool.noConfusion hx
    · rfl
  cases hIu : I u
  · have hb := Tu_partition_bound_aux hT huv hI_indep hI_sub
    rw [hIu, hsu, hntu] at hb
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, List.map_cons, List.map_nil,
      sumNat_cons, sumNat_nil, Nat.zero_add, Nat.add_zero] at hb
    have ha1_le := alpha_Tu_le hT (G.symm hua1)
    by_cases hs1 : (leafNeighborsEdge G a₁ u).length = 0 <;> simp [hs1] at ha1_le <;> omega
  · have hIa1 : I a₁ = false := by
      cases h : I a₁
      · rfl
      · exfalso; exact hI_indep u a₁ hua1 ⟨hIu, h⟩
    let I' : Fin n → Bool := fun x => if x = u then false else I x
    have hI'_indep : IsIndep G I' :=
      hI_indep.mono (fun x hx => by by_cases h : x = u <;> simp_all [I'])
    have hI'_sub : ∀ x, I' x = true → comp G u a₁ x = true := by
      intro x hx
      by_cases hxu : x = u
      · subst hxu; simp [I'] at hx
      · simp [I', hxu] at hx
        have hxTu := hI_sub x hx
        obtain ⟨c, huc, hcx⟩ := comp_cover hT hxu
        have hcv : c ≠ v := fun heq => comp_edge_disjoint hT huv x ⟨hxTu, heq ▸ hcx⟩
        have hc_eq : c = a₁ := by
          have hdc := deg_pos_of_adj (G.symm huc)
          by_cases hd1 : G.deg c = 1
          · have hmem : c ∈ leafNeighborsEdge G u v := mem_leafNeighborsEdge.mpr ⟨huc, hd1, hcv⟩
            rw [hsu] at hmem; simp at hmem
          · have hd2 : 2 ≤ G.deg c := by omega
            have hmem : c ∈ nontrivNeighborsEdge G u v := mem_nontrivNeighborsEdge.mpr ⟨huc, hd2, hcv⟩
            rw [hntu] at hmem; exact List.mem_singleton.mp hmem
        subst hc_eq; exact hcx
    have hI'a1 : I' a₁ = false := by
      have ha1_ne_u : a₁ ≠ u := (G.ne_of_adj hua1).symm
      simp [I', ha1_ne_u, hIa1]
    have hb := Tu_partition_bound_aux hT (G.symm hua1) hI'_indep hI'_sub
    rw [hI'a1] at hb
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hb
    have hcard_split : card I = 1 + card I' := by
      have hsp := card_split (fun x => decide (x = u)) I
      have hsp' := card_split (fun x => decide (x = u)) I'
      have h1 : (List.finRange n).countP (fun x => decide (x = u) && I x) = 1 := by
        have hc : (List.finRange n).countP (fun x => decide (x = u) && I x) =
            (List.finRange n).countP (fun x => decide (x = u)) := by
          apply countP_congr; intro x _; by_cases h : x = u <;> simp_all
        rw [hc, countP_singleton_eq_one]
      have h1' : (List.finRange n).countP (fun x => decide (x = u) && I' x) = 0 := by
        rw [countP_eq_zero_iff]; intro x _; by_cases h : x = u <;> simp_all [I']
      have hout : (List.finRange n).countP (fun x => !decide (x = u) && I' x) =
          (List.finRange n).countP (fun x => !decide (x = u) && I x) := by
        apply countP_congr; intro x _; by_cases h : x = u <;> simp [I', h]
      omega
    omega

/-- Degree-1 vertex bound: when `r` has `leafNeighbors G r = []` and `nontrivNeighbors G r = [c₁]`,
    `α(G) ≤ 1 + s₁ + ∑ α(D_k)`. -/
theorem alpha_deg1_vertex_le {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r c₁ : Fin n} (hrc1 : G.adj r c₁)
    (hsr : leafNeighbors G r = []) (hntr : nontrivNeighbors G r = [c₁]) :
    alpha G ≤ 1 + (leafNeighborsEdge G c₁ r).length +
      sumNat ((nontrivNeighborsEdge G c₁ r).map (fun d => alpha (induceGraph G (comp G c₁ d)))) := by
  obtain ⟨I, hI, hcard⟩ := exists_indep_of_alpha G
  cases hIr : I r
  · have hb := alpha_le_at_vertex_of_false hT r hI hIr
    rw [hsr, hntr] at hb
    simp only [List.length_nil, List.map_cons, List.map_nil, sumNat_cons, sumNat_nil,
      Nat.zero_add, Nat.add_zero] at hb
    have hc1_le := alpha_Tu_le hT (G.symm hrc1)
    by_cases hs1 : (leafNeighborsEdge G c₁ r).length = 0 <;> simp [hs1] at hc1_le <;> omega
  · have hIc1 : I c₁ = false := by
      cases h : I c₁
      · rfl
      · exfalso; exact hI r c₁ hrc1 ⟨hIr, h⟩
    let I' : Fin n → Bool := fun x => if x = r then false else I x
    have hI'_indep : IsIndep G I' :=
      hI.mono (fun x hx => by by_cases h : x = r <;> simp_all [I'])
    have hI'_sub : ∀ x, I' x = true → comp G r c₁ x = true := by
      intro x hx
      by_cases hxr : x = r
      · subst hxr; simp [I'] at hx
      · simp [I', hxr] at hx
        obtain ⟨c, hrc, hcx⟩ := comp_cover hT hxr
        have hc_eq : c = c₁ := by
          have hdc := deg_pos_of_adj (G.symm hrc)
          by_cases hd1 : G.deg c = 1
          · have hmem : c ∈ leafNeighbors G r := mem_leafNeighbors.mpr ⟨hrc, hd1⟩
            rw [hsr] at hmem; simp at hmem
          · have hd2 : 2 ≤ G.deg c := by omega
            have hmem : c ∈ nontrivNeighbors G r := mem_nontrivNeighbors.mpr ⟨hrc, hd2⟩
            rw [hntr] at hmem; exact List.mem_singleton.mp hmem
        subst hc_eq; exact hcx
    have hI'c1 : I' c₁ = false := by
      have hc1_ne_r : c₁ ≠ r := (G.ne_of_adj hrc1).symm
      simp [I', hc1_ne_r, hIc1]
    have hb := Tu_partition_bound_aux hT (G.symm hrc1) hI'_indep hI'_sub
    rw [hI'c1] at hb
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hb
    have hcard_split : card I = 1 + card I' := by
      have hsp := card_split (fun x => decide (x = r)) I
      have hsp' := card_split (fun x => decide (x = r)) I'
      have h1 : (List.finRange n).countP (fun x => decide (x = r) && I x) = 1 := by
        have hc : (List.finRange n).countP (fun x => decide (x = r) && I x) =
            (List.finRange n).countP (fun x => decide (x = r)) := by
          apply countP_congr; intro x _; by_cases h : x = r <;> simp_all
        rw [hc, countP_singleton_eq_one]
      have h1' : (List.finRange n).countP (fun x => decide (x = r) && I' x) = 0 := by
        rw [countP_eq_zero_iff]; intro x _; by_cases h : x = r <;> simp_all [I']
      have hout : (List.finRange n).countP (fun x => !decide (x = r) && I' x) =
          (List.finRange n).countP (fun x => !decide (x = r) && I x) := by
        apply countP_congr; intro x _; by_cases h : x = r <;> simp [I', h]
      omega
    omega

/-! ## Component-List Validity and IH Extraction Helpers -/

theorem CompListValid_cons_comp {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r c : Fin n} (hrc : G.adj r c)
    {d : CompData G} (hd_set : ∀ v, d.emb.inSet v = comp G r c v)
    {cs : List (Fin n)} {rest : List (CompData G)}
    (hrest : CompListValid rest)
    (hrest_set : ∀ v, inAnyComp rest v = inComps G r cs v)
    (hnotin : c ∉ cs) (hcs : ∀ c' ∈ cs, G.adj r c') :
    CompListValid (d :: rest) := by
  apply CompListValid.cons
  · intro v hv
    rw [hd_set] at hv
    rw [hrest_set v, Bool.eq_false_iff]
    intro hin
    obtain ⟨c', hc', hvc'⟩ := (inComps_iff G r cs v).mp hin
    have heq := comp_unique hT hrc (hcs c' hc') hv hvc'
    exact hnotin (heq ▸ hc')
  · intro u v hu hv
    rw [hd_set] at hu
    rw [hrest_set v] at hv
    obtain ⟨c', hc', hvc'⟩ := (inComps_iff G r cs v).mp hv
    have hne : c ≠ c' := fun h => hnotin (h ▸ hc')
    exact comp_no_edge hT hrc (hcs c' hc') hne hu hvc'
  · exact hrest

theorem CompListValid_edge_append {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v)
    {compsA compsB : List (CompData G)}
    (hvA : CompListValid compsA) (hvB : CompListValid compsB)
    (hA : ∀ x, inAnyComp compsA x = true → comp G v u x = true ∧ x ≠ u)
    (hB : ∀ x, inAnyComp compsB x = true → comp G u v x = true ∧ x ≠ v) :
    CompListValid (compsA ++ compsB) := by
  apply CompListValid.append hvA hvB
  · intro x hx
    rw [Bool.eq_false_iff]; intro hy
    exact comp_edge_disjoint hT huv x ⟨(hA x hx).1, (hB x hy).1⟩
  · intro x y hx hy hxy
    have hpair := comp_edge_only_edge hT huv (hA x hx).1 (hB y hy).1 hxy
    exact (hA x hx).2 hpair.1

/-- Extract `AllFiveClaims` for a smaller component `comp G r c` from strong IH. -/
theorem ihClaimsComp {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    {r c : Fin n} (hrc : G.adj r c) (hdc : 2 ≤ G.deg c) :
    AllFiveClaims (induceGraph G (comp G r c)) :=
  ih (vertsOf (comp G r c)).length
    (two_le_comp_length_of_two_le_deg hrc hdc)
    (comp_length_lt G r c)
    (induceGraph G (comp G r c))
    (comp_isTree hT hrc)

/-- Build `PairedComp G r c` from strong IH. -/
noncomputable def ihPairedComp {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    {r c : Fin n} (hrc : G.adj r c) (hdc : 2 ≤ G.deg c) :
    PairedComp G r c :=
  mkPairedComp hT hrc (ihClaimsComp hT ih hrc hdc).P2

/-- Build `PairedComp` family for all `c ∈ cs`. -/
noncomputable def ihPairedList {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    {r : Fin n} {cs : List (Fin n)} (hcs : ∀ c ∈ cs, G.adj r c ∧ 2 ≤ G.deg c) :
    ∀ c ∈ cs, PairedComp G r c :=
  fun c hc => ihPairedComp hT ih (hcs c hc).1 (hcs c hc).2

/-! ## Base Cases (`n = 2` and `n = 3`) -/

private theorem base_n2 (G : SimpleGraph 2) (hT : IsTree G) : AllFiveClaims G := by
  have hadj01 : G.adj 0 1 := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    obtain ⟨c, h0c, _⟩ := comp_cover hT hne
    have hc0 : c ≠ 0 := (G.ne_of_adj h0c).symm
    have hc1 : c = 1 := Fin.ext (show c.val = 1 by omega)
    rwa [hc1] at h0c
  have card_fin2 : ∀ S : Fin 2 → Bool,
      card S = (if S 0 then 1 else 0) + (if S 1 then 1 else 0) := by
    intro S
    have hfr : List.finRange 2 = [0, 1] := by decide
    dsimp [card]; rw [hfr]
    simp only [List.countP_cons, List.countP_nil]
    cases S 0 <;> cases S 1 <;> simp <;> omega
  have halpha_le : alpha G ≤ 1 := by
    apply alpha_le_of_forall
    intro I hI
    rw [card_fin2 I]
    by_cases h0 : I 0 = true
    · have h1 : I 1 = false := by
        cases h : I 1
        · rfl
        · exfalso; exact hI 0 1 hadj01 ⟨h0, h⟩
      simp [h0, h1]
    · simp [h0]
      cases I 1 <;> simp
  have halpha_ge : 1 ≤ alpha G := by
    let I : Fin 2 → Bool := fun v => decide (v = 0)
    have hI : IsIndep G I := by
      intro u v huv ⟨hu, hv⟩
      simp [I] at hu hv
      subst hu hv
      exact G.loopless _ huv
    have hc : card I = 1 := by rw [card_fin2]; simp [I]
    rw [← hc]
    exact le_alpha_of_indep hI
  have halpha : alpha G = 1 := Nat.le_antisymm halpha_le halpha_ge
  have hFs1 : ∀ r : Fin 2, 1 ≤ Fs1 G r := by
    intro r
    let S := initCfg (singleton r)
    have hS : IsIndep G S := by
      intro u v huv ⟨hu, hv⟩
      have hne : u ≠ v := G.ne_of_adj huv
      have hur : u ≠ r := fun h => by
        dsimp only [S] at hu; rw [h, initCfg_eq_false (singleton_self r)] at hu; exact Bool.noConfusion hu
      have hvr : v ≠ r := fun h => by
        dsimp only [S] at hv; rw [h, initCfg_eq_false (singleton_self r)] at hv; exact Bool.noConfusion hv
      have hu_lt := u.isLt; have hv_lt := v.isLt; have hr_lt := r.isLt
      have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
      have hur_val : u.val ≠ r.val := fun h => hur (Fin.ext h)
      have hvr_val : v.val ≠ r.val := fun h => hvr (Fin.ext h)
      omega
    have hc : card S = 1 := by
      rw [card_fin2]
      by_cases hr0 : r = 0
      · subst hr0; simp [S, initCfg, singleton]
      · have hr1 : r = 1 := Fin.ext (by have := r.isLt; have h0 : r.val ≠ 0 := fun h => hr0 (Fin.ext h); omega)
        subst hr1; simp [S, initCfg, singleton]
    rw [← hc]
    exact le_Fs1_of_reach_indep (Reach.refl S) hS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v _
    have hu := hFs1 u; have hv := hFs1 v; omega
  · intro r
    have hex : ∃ w : Fin 2, G.adj r w :=
      exists_adj_of_deg_pos (deg_pos_of_connected hT.connected (by omega) r)
    obtain ⟨w, hrw⟩ := hex
    have hr := hFs1 r; have hw := hFs1 w
    exact ⟨w, hrw, by omega⟩
  · intro r; have hr := hFs1 r; omega
  · intro u v _; omega
  · intro u v _; have hv := hFs1 v; omega

private theorem base_n3 (G : SimpleGraph 3) (hT : IsTree G) : AllFiveClaims G := by
  obtain ⟨a, ha_deg⟩ := hT.exists_leaf (by omega)
  obtain ⟨b, hab, ha_uniq⟩ := (G.deg_eq_one_iff a).mp ha_deg
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hex_c : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
    by_cases h0a : (0 : Fin 3) ≠ a ∧ (0 : Fin 3) ≠ b
    · exact ⟨0, h0a⟩
    · by_cases h1a : (1 : Fin 3) ≠ a ∧ (1 : Fin 3) ≠ b
      · exact ⟨1, h1a⟩
      · refine ⟨2, ?_, ?_⟩ <;> omega
  obtain ⟨c, hca, hcb⟩ := hex_c
  have hbc : G.adj b c := by
    obtain ⟨d, hbd, hdc⟩ := comp_cover hT hcb
    have hda : d ≠ a := by
      intro heq; subst heq
      have hc_eq := comp_eq_singleton_of_deg_one (G.symm hab) ha_deg c hdc
      exact hca hc_eq
    have hdb : d ≠ b := (G.ne_of_adj hbd).symm
    have hdc_eq : d = c := by omega
    rwa [← hdc_eq]
  have hnac : ¬ G.adj a c := fun h => hcb (ha_uniq c h)
  have hcard3 : ∀ S : Fin 3 → Bool,
      card S = (if S a then 1 else 0) + (if S b then 1 else 0) + (if S c then 1 else 0) := by
    intro S
    have hsp1 := card_split (fun v => decide (v = a)) S
    have hsp2 := countP_split (fun v => decide (v = b)) (fun v => !decide (v = a) && S v) (List.finRange 3)
    have hcnt (x : Fin 3) : (List.finRange 3).countP (fun v => decide (v = x) && S v) =
        if S x then 1 else 0 := by
      cases hx : S x
      · rw [countP_eq_zero_iff.mpr (fun v _ => by by_cases h : v = x <;> simp_all)]; rfl
      · have heq : (List.finRange 3).countP (fun v => decide (v = x) && S v) =
            (List.finRange 3).countP (fun v => decide (v = x)) := by
          apply countP_congr; intro v _; by_cases h : v = x <;> simp_all
        rw [heq, countP_singleton_eq_one]; rfl
    have hb_eq : (List.finRange 3).countP (fun v => decide (v = b) && (!decide (v = a) && S v)) =
        (List.finRange 3).countP (fun v => decide (v = b) && S v) := by
      apply countP_congr; intro v _; by_cases h : v = b
      · subst h; simp [hab_ne.symm]
      · simp [h]
    have hc_eq : (List.finRange 3).countP (fun v => !decide (v = b) && (!decide (v = a) && S v)) =
        (List.finRange 3).countP (fun v => decide (v = c) && S v) := by
      apply countP_congr; intro v _
      by_cases hvc : v = c
      · subst hvc; simp [hca, hcb]
      · by_cases hva : v = a
        · subst hva; simp [hvc]
        · by_cases hvb : v = b
          · subst hvb; simp [hvc]
          · exfalso; omega
    rw [hsp1, hsp2, hb_eq, hc_eq, hcnt a, hcnt b, hcnt c]
    omega
  have halpha_le : alpha G ≤ 2 := by
    apply alpha_le_of_forall
    intro I hI
    rw [hcard3 I]
    cases hIa : I a <;> cases hIb : I b <;> cases hIc : I c
    · simp
    · simp
    · simp
    · exfalso; exact hI b c hbc ⟨hIb, hIc⟩
    · simp
    · simp
    · exfalso; exact hI a b hab ⟨hIa, hIb⟩
    · exfalso; exact hI a b hab ⟨hIa, hIb⟩
  have hIac : IsIndep G (fun v => decide (v = a ∨ v = c)) := by
    intro u v huv ⟨hu, hv⟩
    simp at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact G.loopless _ huv
    · exact hnac huv
    · exact hnac (G.symm huv)
    · exact G.loopless _ huv
  have hIac_card : card (fun v => decide (v = a ∨ v = c)) = 2 := by
    rw [hcard3]; simp [hab_ne.symm, hca.symm, hcb.symm]
  have halpha : alpha G = 2 :=
    Nat.le_antisymm halpha_le (hIac_card ▸ le_alpha_of_indep hIac)
  have hFs_b : 2 ≤ Fs1 G b := by
    have heq : initCfg (singleton b) = (fun v => decide (v = a ∨ v = c)) := by
      funext v
      by_cases hva : v = a
      · subst hva; simp [initCfg, singleton, hab_ne]
      · by_cases hvb : v = b
        · subst hvb; simp [initCfg, singleton, hab_ne.symm, hcb.symm]
        · have hvc : v = c := Fin.ext (show v.val = c.val by omega)
          subst hvc; simp [initCfg, singleton, hcb]
    rw [← hIac_card]
    exact le_Fs1_of_reach_indep (by rw [heq]; exact Reach.refl _) hIac
  have hFs_a : 1 ≤ Fs1 G a := by
    let S₀ := initCfg (singleton a)
    have hSc : S₀ c = true := by simp [S₀, initCfg, singleton, hca]
    have hSb : S₀ b = true := by simp [S₀, initCfg, singleton, hab_ne.symm]
    have hSa : S₀ a = false := by simp [S₀, initCfg, singleton]
    have hr := (Reach.refl S₀).move c b a (G.symm hbc) (G.symm hab) hSc hSb hSa
    have hind : IsIndep G (moveCfg S₀ c b a) := by
      intro u v huv ⟨hu, hv⟩
      have hne : u ≠ v := G.ne_of_adj huv
      have hmb : moveCfg S₀ c b a b = false := moveCfg_y S₀ hcb
      have hmc : moveCfg S₀ c b a c = false := moveCfg_x S₀ c b a
      have hua : u = a := by
        by_cases hu' : u = a
        · exact hu'
        · exfalso
          have : u = b ∨ u = c := by
            have := u.isLt; have := a.isLt; have := b.isLt; have := c.isLt
            have h1 : a.val ≠ b.val := fun h => hab_ne (Fin.ext h)
            have h2 : c.val ≠ a.val := fun h => hca (Fin.ext h)
            have h3 : c.val ≠ b.val := fun h => hcb (Fin.ext h)
            have h4 : u.val ≠ a.val := fun h => hu' (Fin.ext h)
            rcases (show u.val = b.val ∨ u.val = c.val by omega) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases this with rfl | rfl <;> simp_all
      have hva : v = a := by
        by_cases hv' : v = a
        · exact hv'
        · exfalso
          have : v = b ∨ v = c := by
            have := v.isLt; have := a.isLt; have := b.isLt; have := c.isLt
            have h1 : a.val ≠ b.val := fun h => hab_ne (Fin.ext h)
            have h2 : c.val ≠ a.val := fun h => hca (Fin.ext h)
            have h3 : c.val ≠ b.val := fun h => hcb (Fin.ext h)
            have h4 : v.val ≠ a.val := fun h => hv' (Fin.ext h)
            rcases (show v.val = b.val ∨ v.val = c.val by omega) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases this with rfl | rfl <;> simp_all
      exact hne (hua.trans hva.symm)
    have hcard1 : card (moveCfg S₀ c b a) = 1 := by
      rw [hcard3]
      rw [moveCfg_z S₀ hca hab_ne.symm, moveCfg_y S₀ hcb, moveCfg_x S₀]
      simp
    rw [← hcard1]
    exact le_Fs1_of_reach_indep hr hind
  have hFs_c : 1 ≤ Fs1 G c := by
    let S₀ := initCfg (singleton c)
    have hSa : S₀ a = true := by simp [S₀, initCfg, singleton, hca.symm]
    have hSb : S₀ b = true := by simp [S₀, initCfg, singleton, hcb.symm]
    have hSc : S₀ c = false := by simp [S₀, initCfg, singleton]
    have hr := (Reach.refl S₀).move a b c hab hbc hSa hSb hSc
    have hind : IsIndep G (moveCfg S₀ a b c) := by
      intro u v huv ⟨hu, hv⟩
      have hne : u ≠ v := G.ne_of_adj huv
      have hma : moveCfg S₀ a b c a = false := moveCfg_x S₀ a b c
      have hmb : moveCfg S₀ a b c b = false := moveCfg_y S₀ hab_ne
      have huc : u = c := by
        by_cases hu' : u = c
        · exact hu'
        · exfalso
          have : u = a ∨ u = b := by
            have := u.isLt; have := a.isLt; have := b.isLt; have := c.isLt
            have h1 : a.val ≠ b.val := fun h => hab_ne (Fin.ext h)
            have h2 : c.val ≠ a.val := fun h => hca (Fin.ext h)
            have h3 : c.val ≠ b.val := fun h => hcb (Fin.ext h)
            have h4 : u.val ≠ c.val := fun h => hu' (Fin.ext h)
            rcases (show u.val = a.val ∨ u.val = b.val by omega) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases this with rfl | rfl <;> simp_all
      have hvc : v = c := by
        by_cases hv' : v = c
        · exact hv'
        · exfalso
          have : v = a ∨ v = b := by
            have := v.isLt; have := a.isLt; have := b.isLt; have := c.isLt
            have h1 : a.val ≠ b.val := fun h => hab_ne (Fin.ext h)
            have h2 : c.val ≠ a.val := fun h => hca (Fin.ext h)
            have h3 : c.val ≠ b.val := fun h => hcb (Fin.ext h)
            have h4 : v.val ≠ c.val := fun h => hv' (Fin.ext h)
            rcases (show v.val = a.val ∨ v.val = b.val by omega) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases this with rfl | rfl <;> simp_all
      exact hne (huc.trans hvc.symm)
    have hcard1 : card (moveCfg S₀ a b c) = 1 := by
      rw [hcard3]
      rw [moveCfg_x S₀, moveCfg_y S₀ hab_ne, moveCfg_z S₀ hca.symm hcb.symm]
      simp
    rw [← hcard1]
    exact le_Fs1_of_reach_indep hr hind
  have hFs2 : ∀ u v : Fin 3, G.adj u v → 1 ≤ Fs2 G u v := by
    intro u v huv
    have huv_ne : u ≠ v := G.ne_of_adj huv
    let S₀ := initCfg (pair u v)
    have hind : IsIndep G S₀ := by
      intro x y hxy ⟨hx, hy⟩
      have hne : x ≠ y := G.ne_of_adj hxy
      have hxu : x ≠ u := fun h => by
        dsimp only [S₀] at hx; rw [h, initCfg_eq_false (pair_left u v)] at hx; exact Bool.noConfusion hx
      have hxv : x ≠ v := fun h => by
        dsimp only [S₀] at hx; rw [h, initCfg_eq_false (pair_right u v)] at hx; exact Bool.noConfusion hx
      have hyu : y ≠ u := fun h => by
        dsimp only [S₀] at hy; rw [h, initCfg_eq_false (pair_left u v)] at hy; exact Bool.noConfusion hy
      have hyv : y ≠ v := fun h => by
        dsimp only [S₀] at hy; rw [h, initCfg_eq_false (pair_right u v)] at hy; exact Bool.noConfusion hy
      have := x.isLt; have := y.isLt; have := u.isLt; have := v.isLt
      have h1 : x.val ≠ y.val := fun h => hne (Fin.ext h)
      have h2 : u.val ≠ v.val := fun h => huv_ne (Fin.ext h)
      have h3 : x.val ≠ u.val := fun h => hxu (Fin.ext h)
      have h4 : x.val ≠ v.val := fun h => hxv (Fin.ext h)
      have h5 : y.val ≠ u.val := fun h => hyu (Fin.ext h)
      have h6 : y.val ≠ v.val := fun h => hyv (Fin.ext h)
      omega
    have hex_w : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
      by_cases h0 : (0 : Fin 3) ≠ u ∧ (0 : Fin 3) ≠ v
      · exact ⟨0, h0⟩
      · by_cases h1 : (1 : Fin 3) ≠ u ∧ (1 : Fin 3) ≠ v
        · exact ⟨1, h1⟩
        · refine ⟨2, ?_, ?_⟩ <;> omega
    obtain ⟨w, hwu, hwv⟩ := hex_w
    have hw_true : S₀ w = true := initCfg_eq_true (pair_ne hwu hwv)
    have h1_le : 1 ≤ card S₀ := by
      have := countP_ge_length_of_subset S₀ [w] (by simp) (fun x hx => by simp at hx; subst hx; exact hw_true)
      simpa [card] using this
    exact Nat.le_trans h1_le (le_Fs2_of_reach_indep (Reach.refl S₀) hind)
  have hFs1_all : ∀ r : Fin 3, 1 ≤ Fs1 G r := by
    intro r
    by_cases hra : r = a
    · subst hra; exact hFs_a
    · by_cases hrb : r = b
      · subst hrb; exact by omega
      · have hrc : r = c := by omega
        subst hrc; exact hFs_c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    have hu1 := hFs1_all u; have hv1 := hFs1_all v
    by_cases hub : u = b
    · subst hub; omega
    · by_cases hvb : v = b
      · subst hvb; omega
      · exfalso
        have hua : u = a ∨ u = c := by omega
        have hva : v = a ∨ v = c := by omega
        rcases hua with rfl | rfl <;> rcases hva with rfl | rfl
        · exact G.loopless _ huv
        · exact hnac huv
        · exact hnac (G.symm huv)
        · exact G.loopless _ huv
  · intro r
    by_cases hra : r = a
    · subst hra; exact ⟨b, hab, by omega⟩
    · by_cases hrb : r = b
      · subst hrb; exact ⟨a, G.symm hab, by omega⟩
      · have hrc : r = c := by omega
        subst hrc; exact ⟨b, G.symm hbc, by omega⟩
  · intro r; have := hFs1_all r; omega
  · intro u v huv; have := hFs2 u v huv; omega
  · intro u v huv; have hv := hFs1_all v; have huv2 := hFs2 u v huv; omega

/-! ## Master Component-Combination Helpers for `n ≥ 4` -/

/-- Apply G2 on `(u, v; b₁, b₂)` (swapping `b₁ ↔ b₂` between runs) and pair `rest` at `v`. -/
private theorem apply_G2_even_tail {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    {u v b₁ b₂ : Fin n} {rest : List (Fin n)}
    (huv : G.adj u v) (hnd : (b₁ :: b₂ :: rest).Nodup) (heven : rest.length % 2 = 0)
    (hcs : ∀ b ∈ b₁ :: b₂ :: rest, G.adj v b ∧ 2 ≤ G.deg b)
    (S₀ : Fin n → Bool) (hSu : S₀ u = false) (hSv : S₀ v = true)
    (hSfull : ∀ b ∈ b₁ :: b₂ :: rest, ∀ x, comp G v b x = true → S₀ x = true) :
    ∃ (S_A S_B : Fin n → Bool) (comps_A comps_B : List (CompData G)),
      Reach G S₀ S_A ∧ Reach G S₀ S_B ∧
      S_A v = false ∧ S_B v = false ∧
      (∀ x, x ≠ v → inComps G v (b₁ :: b₂ :: rest) x = false → S_A x = S₀ x ∧ S_B x = S₀ x) ∧
      (∀ x, inAnyComp comps_A x = inComps G v (b₁ :: b₂ :: rest) x) ∧
      (∀ x, inAnyComp comps_B x = inComps G v (b₁ :: b₂ :: rest) x) ∧
      CompListValid comps_A ∧ CompListValid comps_B ∧
      (∀ d ∈ comps_A, ∀ a : Fin d.m, S_A (d.emb.toFun a) = !(d.hole a)) ∧
      (∀ d ∈ comps_B, ∀ a : Fin d.m, S_B (d.emb.toFun a) = !(d.hole a)) ∧
      sumNat (comps_A.map (fun d => card d.target)) +
        sumNat (comps_B.map (fun d => card d.target)) ≥
        sumNat ((b₁ :: b₂ :: rest).map (fun b => alpha (induceGraph G (comp G v b)) + 1)) := by
  have hnd1 : b₁ ∉ b₂ :: rest := (List.nodup_cons.mp hnd).1
  have hnd2 : b₂ ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have hnd_rest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
  have hne12 : b₁ ≠ b₂ := fun h => hnd1 (h ▸ List.mem_cons_self)
  have hb1_info := hcs b₁ List.mem_cons_self
  have hb2_info := hcs b₂ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hcs_rest : ∀ b ∈ rest, G.adj v b ∧ 2 ≤ G.deg b :=
    fun b hb => hcs b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  let p₁ := ihPairedComp hT ih hb1_info.1 hb1_info.2
  let p₂ := ihPairedComp hT ih hb2_info.1 hb2_info.2
  have hb1_ne_p2' : b₁ ≠ p₂.c' := by
    intro heq
    have hm : comp G v b₂ b₁ = true := heq ▸ p₂.mem_c'
    exact hne12 (comp_unique hT hb1_info.1 hb2_info.1 (comp_self hb1_info.1) hm)
  have hb2_ne_p1' : b₂ ≠ p₁.c' := by
    intro heq
    have hm : comp G v b₁ b₂ = true := heq ▸ p₁.mem_c'
    exact hne12 (comp_unique hT hb1_info.1 hb2_info.1 hm (comp_self hb2_info.1))
  have hp2'_ne_v : p₂.c' ≠ v := comp_ne_r p₂.mem_c'
  have hp1'_ne_v : p₁.c' ≠ v := comp_ne_r p₁.mem_c'
  -- Run A: G2 on (u, v; b₁, b₂, p₂.c')
  let S1A := clearHoles S₀ [v, b₁, p₂.c']
  have hr1A : Reach G S₀ S1A :=
    gadget_G2 huv hb1_info.1 hb2_info.1 p₂.adj_cc' hSu hSv
      (hSfull b₁ List.mem_cons_self b₁ (comp_self hb1_info.1))
      (hSfull b₂ (List.mem_cons_of_mem _ List.mem_cons_self) b₂ (comp_self hb2_info.1))
      (hSfull b₂ (List.mem_cons_of_mem _ List.mem_cons_self) p₂.c' p₂.mem_c')
      hne12 hb1_ne_p2' hp2'_ne_v
  -- Run B: G2 on (u, v; b₂, b₁, p₁.c')
  let S1B := clearHoles S₀ [v, b₂, p₁.c']
  have hr1B : Reach G S₀ S1B :=
    gadget_G2 huv hb2_info.1 hb1_info.1 p₁.adj_cc' hSu hSv
      (hSfull b₂ (List.mem_cons_of_mem _ List.mem_cons_self) b₂ (comp_self hb2_info.1))
      (hSfull b₁ List.mem_cons_self b₁ (comp_self hb1_info.1))
      (hSfull b₁ List.mem_cons_self p₁.c' p₁.mem_c')
      hne12.symm hb2_ne_p1' hp1'_ne_v
  have hS1A_v : S1A v = false := by dsimp [S1A]; simp
  have hS1B_v : S1B v = false := by dsimp [S1B]; simp
  have hdisj_1_rest : ∀ x, comp G v b₁ x = true → inComps G v rest x = false := by
    intro x hx; rw [Bool.eq_false_iff]; intro hin
    obtain ⟨b, hb, hxb⟩ := (inComps_iff G v rest x).mp hin
    exact hnd1 (List.mem_cons_of_mem _ ((comp_unique hT hb1_info.1 (hcs_rest b hb).1 hx hxb) ▸ hb))
  have hdisj_2_rest : ∀ x, comp G v b₂ x = true → inComps G v rest x = false := by
    intro x hx; rw [Bool.eq_false_iff]; intro hin
    obtain ⟨b, hb, hxb⟩ := (inComps_iff G v rest x).mp hin
    exact hnd2 ((comp_unique hT hb2_info.1 (hcs_rest b hb).1 hx hxb) ▸ hb)
  have hdisj_1_2 : ∀ x, comp G v b₁ x = true → comp G v b₂ x = false := by
    intro x hx; rw [Bool.eq_false_iff]; intro hx2
    exact hne12 (comp_unique hT hb1_info.1 hb2_info.1 hx hx2)
  have hS1A_rest : ∀ b ∈ rest, ∀ x, comp G v b x = true → S1A x = true := by
    intro b hb x hx
    have hnin : x ∉ [v, b₁, p₂.c'] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl)
      · rw [comp_r_false] at hx; exact Bool.noConfusion hx
      · exact hnd1 (List.mem_cons_of_mem _ ((comp_unique hT hb1_info.1 (hcs_rest b hb).1 (comp_self hb1_info.1) hx) ▸ hb))
      · exact hnd2 ((comp_unique hT hb2_info.1 (hcs_rest b hb).1 p₂.mem_c' hx) ▸ hb)
    dsimp [S1A]; rw [clearHoles_not_mem _ hnin]
    exact hSfull b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) x hx
  have hS1B_rest : ∀ b ∈ rest, ∀ x, comp G v b x = true → S1B x = true := by
    intro b hb x hx
    have hnin : x ∉ [v, b₂, p₁.c'] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl)
      · rw [comp_r_false] at hx; exact Bool.noConfusion hx
      · exact hnd2 ((comp_unique hT hb2_info.1 (hcs_rest b hb).1 (comp_self hb2_info.1) hx) ▸ hb)
      · exact hnd1 (List.mem_cons_of_mem _ ((comp_unique hT hb1_info.1 (hcs_rest b hb).1 p₁.mem_c' hx) ▸ hb))
    dsimp [S1B]; rw [clearHoles_not_mem _ hnin]
    exact hSfull b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) x hx
  obtain ⟨SA, SB, restA, restB, hrRestA, hrRestB, hOutRest, hInRestA, hInRestB,
    hValRestA, hValRestB, hMatchRestA, hMatchRestB, hSumRest⟩ :=
    pairEven_two_runs hT v rest hnd_rest heven (fun b hb => (hcs_rest b hb).1)
      (ihPairedList hT ih hcs_rest) S1A S1B hS1A_v hS1B_v hS1A_rest hS1B_rest
  let compsA := p₁.toComp0 :: p₂.toComp1 :: restA
  let compsB := p₁.toComp1 :: p₂.toComp0 :: restB
  have hOut_v : inComps G v rest v = false := inComps_r_false G v rest
  refine ⟨SA, SB, compsA, compsB, hr1A.trans hrRestA, hr1B.trans hrRestB,
    (hOutRest v hOut_v).1.trans hS1A_v, (hOutRest v hOut_v).2.trans hS1B_v,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hxv hxOut
    simp only [inComps_cons, Bool.or_eq_false_iff] at hxOut
    obtain ⟨hx1, hx2, hxRest⟩ := hxOut
    have hO := hOutRest x hxRest
    have hninA : x ∉ [v, b₁, p₂.c'] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl)
      · exact hxv rfl
      · rw [comp_self hb1_info.1] at hx1; exact Bool.noConfusion hx1
      · rw [p₂.mem_c'] at hx2; exact Bool.noConfusion hx2
    have hninB : x ∉ [v, b₂, p₁.c'] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl)
      · exact hxv rfl
      · rw [comp_self hb2_info.1] at hx2; exact Bool.noConfusion hx2
      · rw [p₁.mem_c'] at hx1; exact Bool.noConfusion hx1
    exact ⟨hO.1.trans (clearHoles_not_mem _ hninA), hO.2.trans (clearHoles_not_mem _ hninB)⟩
  · intro x; simp [compsA, p₁.toComp0_inSet, p₂.toComp1_inSet, hInRestA x]
  · intro x; simp [compsB, p₁.toComp1_inSet, p₂.toComp0_inSet, hInRestB x]
  · apply CompListValid_cons_comp hT hb1_info.1 p₁.toComp0_inSet _ _ hnd1
      (fun b hb => by simp at hb; rcases hb with rfl | hbr; exact hb2_info.1; exact (hcs_rest b hbr).1)
    · apply CompListValid_cons_comp hT hb2_info.1 p₂.toComp1_inSet hValRestA hInRestA hnd2
        (fun b hb => (hcs_rest b hb).1)
    · intro x; simp [p₂.toComp1_inSet, hInRestA x]
  · apply CompListValid_cons_comp hT hb1_info.1 p₁.toComp1_inSet _ _ hnd1
      (fun b hb => by simp at hb; rcases hb with rfl | hbr; exact hb2_info.1; exact (hcs_rest b hbr).1)
    · apply CompListValid_cons_comp hT hb2_info.1 p₂.toComp0_inSet hValRestB hInRestB hnd2
        (fun b hb => (hcs_rest b hb).1)
    · intro x; simp [p₂.toComp0_inSet, hInRestB x]
  · intro d hd a
    simp only [compsA, List.mem_cons] at hd
    rcases hd with rfl | rfl | hdR
    · have hv_mem : comp G v b₁ (p₁.toComp0.emb.toFun a) = true := induceEmb_toFun_mem G (comp G v b₁) a
      rw [(hOutRest _ (hdisj_1_rest _ hv_mem)).1]
      dsimp only [S1A]
      by_cases ha : a = p₁.ac
      rw [ha]; dsimp only [PairedComp.toComp0]; rw [p₁.ac_eq, clearHoles_mem _ (by simp)]; simp
      · have hne1 : p₁.toComp0.emb.toFun a ≠ b₁ := fun h => ha (p₁.toComp0.emb.inj (by dsimp only [PairedComp.toComp0] at h ⊢; exact h.trans p₁.ac_eq.symm))
        have hnev : p₁.toComp0.emb.toFun a ≠ v := comp_ne_r hv_mem
        have hne2' : p₁.toComp0.emb.toFun a ≠ p₂.c' := fun h =>
          Bool.noConfusion ((hdisj_1_2 _ hv_mem).symm.trans (h ▸ p₂.mem_c'))
        rw [clearHoles_not_mem _ (by simp [hnev, hne1, hne2']), hSfull b₁ List.mem_cons_self _ hv_mem]
        have hs : singleton p₁.ac a = false := singleton_ne ha
        change true = !(singleton p₁.ac a); rw [hs]; rfl
    · have hv_mem : comp G v b₂ (p₂.toComp1.emb.toFun a) = true := induceEmb_toFun_mem G (comp G v b₂) a
      rw [(hOutRest _ (hdisj_2_rest _ hv_mem)).1]
      dsimp only [S1A]
      by_cases ha : a = p₂.ac'
      · rw [ha]; dsimp only [PairedComp.toComp1]; rw [p₂.ac'_eq, clearHoles_mem _ (by simp)]; simp
      · have hne2' : p₂.toComp1.emb.toFun a ≠ p₂.c' := fun h => ha (p₂.toComp1.emb.inj (by dsimp only [PairedComp.toComp1] at h ⊢; exact h.trans p₂.ac'_eq.symm))
        have hnev : p₂.toComp1.emb.toFun a ≠ v := comp_ne_r hv_mem
        have hne1 : p₂.toComp1.emb.toFun a ≠ b₁ := fun h =>
          Bool.noConfusion ((hdisj_1_2 _ (h.symm ▸ comp_self hb1_info.1)).symm.trans hv_mem)
        rw [clearHoles_not_mem _ (by simp [hnev, hne1, hne2']),
            hSfull b₂ (List.mem_cons_of_mem _ List.mem_cons_self) _ hv_mem]
        have hs : singleton p₂.ac' a = false := singleton_ne ha
        change true = !(singleton p₂.ac' a); rw [hs]; rfl
    · exact hMatchRestA d hdR a
  · intro d hd a
    simp only [compsB, List.mem_cons] at hd
    rcases hd with rfl | rfl | hdR
    · have hv_mem : comp G v b₁ (p₁.toComp1.emb.toFun a) = true := induceEmb_toFun_mem G (comp G v b₁) a
      rw [(hOutRest _ (hdisj_1_rest _ hv_mem)).2]
      dsimp only [S1B]
      by_cases ha : a = p₁.ac'
      · rw [ha]; dsimp only [PairedComp.toComp1]; rw [p₁.ac'_eq, clearHoles_mem _ (by simp)]; simp
      · have hne1' : p₁.toComp1.emb.toFun a ≠ p₁.c' := fun h => ha (p₁.toComp1.emb.inj (by dsimp only [PairedComp.toComp1] at h ⊢; exact h.trans p₁.ac'_eq.symm))
        have hnev : p₁.toComp1.emb.toFun a ≠ v := comp_ne_r hv_mem
        have hne2 : p₁.toComp1.emb.toFun a ≠ b₂ := fun h => by
          have hmem2 : comp G v b₂ (p₁.toComp1.emb.toFun a) = true := by rw [h]; exact comp_self hb2_info.1
          exact Bool.noConfusion ((hdisj_1_2 _ hv_mem).symm.trans hmem2)
        rw [clearHoles_not_mem _ (by simp [hnev, hne2, hne1']), hSfull b₁ List.mem_cons_self _ hv_mem]
        have hs : singleton p₁.ac' a = false := singleton_ne ha
        change true = !(singleton p₁.ac' a); rw [hs]; rfl
    · have hv_mem : comp G v b₂ (p₂.toComp0.emb.toFun a) = true := induceEmb_toFun_mem G (comp G v b₂) a
      rw [(hOutRest _ (hdisj_2_rest _ hv_mem)).2]
      dsimp only [S1B]
      by_cases ha : a = p₂.ac
      · rw [ha]; dsimp only [PairedComp.toComp0]; rw [p₂.ac_eq, clearHoles_mem _ (by simp)]; simp
      · have hne2 : p₂.toComp0.emb.toFun a ≠ b₂ := fun h => ha (p₂.toComp0.emb.inj (by dsimp only [PairedComp.toComp0] at h ⊢; exact h.trans p₂.ac_eq.symm))
        have hnev : p₂.toComp0.emb.toFun a ≠ v := comp_ne_r hv_mem
        have hne1' : p₂.toComp0.emb.toFun a ≠ p₁.c' := fun h =>
          Bool.noConfusion ((hdisj_1_2 _ (h ▸ p₁.mem_c')).symm.trans hv_mem)
        rw [clearHoles_not_mem _ (by simp [hnev, hne2, hne1']),
            hSfull b₂ (List.mem_cons_of_mem _ List.mem_cons_self) _ hv_mem]
        have hs : singleton p₂.ac a = false := singleton_ne ha
        change true = !(singleton p₂.ac a); rw [hs]; rfl
    · exact hMatchRestB d hdR a
  · simp only [compsA, compsB, List.map_cons, sumNat_cons,
      PairedComp.toComp0_card, PairedComp.toComp1_card]
    have hp1 := p₁.sum_ge; have hp2 := p₂.sum_ge
    omega

/-- Pair `rest` at hole `r` via G1, then apply G7 to `(c₁, c₂, c₃)` (swapping `c₂ ↔ c₃`),
    starting from two configurations `SA₀, SB₀`. -/
private theorem apply_G7_two_runs {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    (r : Fin n) {c₁ c₂ c₃ : Fin n} {rest : List (Fin n)}
    (hnd : (c₁ :: c₂ :: c₃ :: rest).Nodup) (heven : rest.length % 2 = 0)
    (hcs : ∀ c ∈ c₁ :: c₂ :: c₃ :: rest, G.adj r c ∧ 2 ≤ G.deg c)
    (SA₀ SB₀ : Fin n → Bool) (hSAr : SA₀ r = false) (hSBr : SB₀ r = false)
    (hSAfull : ∀ c ∈ c₁ :: c₂ :: c₃ :: rest, ∀ x, comp G r c x = true → SA₀ x = true)
    (hSBfull : ∀ c ∈ c₁ :: c₂ :: c₃ :: rest, ∀ x, comp G r c x = true → SB₀ x = true) :
    ∃ (S_A S_B : Fin n → Bool) (comps_A comps_B : List (CompData G)),
      Reach G SA₀ S_A ∧ Reach G SB₀ S_B ∧
      (∀ x, inComps G r (c₁ :: c₂ :: c₃ :: rest) x = false → S_A x = SA₀ x ∧ S_B x = SB₀ x) ∧
      (∀ x, inAnyComp comps_A x = inComps G r (c₁ :: c₂ :: c₃ :: rest) x) ∧
      (∀ x, inAnyComp comps_B x = inComps G r (c₁ :: c₂ :: c₃ :: rest) x) ∧
      CompListValid comps_A ∧ CompListValid comps_B ∧
      (∀ d ∈ comps_A, ∀ a : Fin d.m, S_A (d.emb.toFun a) = !(d.hole a)) ∧
      (∀ d ∈ comps_B, ∀ a : Fin d.m, S_B (d.emb.toFun a) = !(d.hole a)) ∧
      sumNat (comps_A.map (fun d => card d.target)) +
        sumNat (comps_B.map (fun d => card d.target)) ≥
        (alpha (induceGraph G (comp G r c₁)) - 1) +
        (alpha (induceGraph G (comp G r c₂)) + 1) +
        (alpha (induceGraph G (comp G r c₃)) + 1) +
        sumNat (rest.map (fun c => alpha (induceGraph G (comp G r c)) + 1)) := by
  have hnd1 : c₁ ∉ c₂ :: c₃ :: rest := (List.nodup_cons.mp hnd).1
  have hnd2 : c₂ ∉ c₃ :: rest := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have hnd3 : c₃ ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1
  have hnd_rest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2
  have hne12 : c₁ ≠ c₂ := fun h => hnd1 (h ▸ List.mem_cons_self)
  have hne13 : c₁ ≠ c₃ := fun h => hnd1 (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
  have hne23 : c₂ ≠ c₃ := fun h => hnd2 (h ▸ List.mem_cons_self)
  have hc1_info := hcs c₁ List.mem_cons_self
  have hc2_info := hcs c₂ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc3_info := hcs c₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hcs_rest : ∀ c ∈ rest, G.adj r c ∧ 2 ≤ G.deg c :=
    fun c hc => hcs c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)))
  have hadj_rest : ∀ c ∈ rest, G.adj r c := fun c hc => (hcs_rest c hc).1
  -- Pair rest first
  have hrest_fullA : ∀ c ∈ rest, ∀ x, comp G r c x = true → SA₀ x = true :=
    fun c hc x hx => hSAfull c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))) x hx
  have hrest_fullB : ∀ c ∈ rest, ∀ x, comp G r c x = true → SB₀ x = true :=
    fun c hc x hx => hSBfull c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))) x hx
  obtain ⟨S1A, S1B, restA, restB, hrRestA, hrRestB, hOutRest, hInRestA, hInRestB,
    hValRestA, hValRestB, hMatchRestA, hMatchRestB, hSumRest⟩ :=
    pairEven_two_runs hT r rest hnd_rest heven hadj_rest (ihPairedList hT ih hcs_rest)
      SA₀ SB₀ hSAr hSBr hrest_fullA hrest_fullB
  -- Get p₁, p₂, p₃ and D2 data for C₁
  let p₁ := ihPairedComp hT ih hc1_info.1 hc1_info.2
  let p₂ := ihPairedComp hT ih hc2_info.1 hc2_info.2
  let p₃ := ihPairedComp hT ih hc3_info.1 hc3_info.2
  let d1 := mkCompPair hT hc1_info.1 p₁.ac p₁.ac'
  have hc1_adj_ac : (induceGraph G (comp G r c₁)).adj p₁.ac p₁.ac' :=
    (induceEmb G (comp G r c₁)).map_adj.mpr (by rw [p₁.ac_eq, p₁.ac'_eq]; exact p₁.adj_cc')
  have hD2_1 : 2 * card d1.1.target ≥ alpha (induceGraph G (comp G r c₁)) - 1 := by
    rw [d1.2.2.2]
    exact (ihClaimsComp hT ih hc1_info.1 hc1_info.2).D2 p₁.ac p₁.ac' hc1_adj_ac
  -- Disjointness helpers
  have hc_disj_rest : ∀ c₀ ∈ [c₁, c₂, c₃], ∀ hc₀ : G.adj r c₀, c₀ ∉ rest →
      ∀ x, comp G r c₀ x = true → inComps G r rest x = false := by
    intro c₀ _ hc₀ hnin x hx
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨c, hc, hxc⟩ := (inComps_iff G r rest x).mp hin
    exact hnin ((comp_unique hT hc₀ (hadj_rest c hc) hx hxc) ▸ hc)
  have hc1_notin_rest : c₁ ∉ rest := fun h => hnd1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hc2_notin_rest : c₂ ∉ rest := fun h => hnd2 (List.mem_cons_of_mem _ h)
  have h1r := hc_disj_rest c₁ (by simp) hc1_info.1 hc1_notin_rest
  have h2r := hc_disj_rest c₂ (by simp) hc2_info.1 hc2_notin_rest
  have h3r := hc_disj_rest c₃ (by simp) hc3_info.1 hnd3
  -- Distinctness among {c₁, p₁.c', c₂, p₂.c', c₃, p₃.c'}
  have hdiff : ∀ {a b : Fin n}, G.adj r a → G.adj r b → a ≠ b →
      ∀ {x y : Fin n}, comp G r a x = true → comp G r b y = true → x ≠ y := by
    intro a b ha hb hne x y hx hy heq
    exact hne (comp_unique hT ha hb hx (heq ▸ hy))
  have hc2_1' : c₂ ≠ p₁.c' := hdiff hc2_info.1 hc1_info.1 hne12.symm (comp_self hc2_info.1) p₁.mem_c'
  have hc3_1' : c₃ ≠ p₁.c' := hdiff hc3_info.1 hc1_info.1 hne13.symm (comp_self hc3_info.1) p₁.mem_c'
  have hp3'_1 : p₃.c' ≠ c₁ := hdiff hc3_info.1 hc1_info.1 hne13.symm p₃.mem_c' (comp_self hc1_info.1)
  have hp3'_1' : p₃.c' ≠ p₁.c' := hdiff hc3_info.1 hc1_info.1 hne13.symm p₃.mem_c' p₁.mem_c'
  have hp3'_2 : p₃.c' ≠ c₂ := hdiff hc3_info.1 hc2_info.1 hne23.symm p₃.mem_c' (comp_self hc2_info.1)
  have hp2'_1 : p₂.c' ≠ c₁ := hdiff hc2_info.1 hc1_info.1 hne12.symm p₂.mem_c' (comp_self hc1_info.1)
  have hp2'_1' : p₂.c' ≠ p₁.c' := hdiff hc2_info.1 hc1_info.1 hne12.symm p₂.mem_c' p₁.mem_c'
  have hp2'_3 : p₂.c' ≠ c₃ := hdiff hc2_info.1 hc3_info.1 hne23 p₂.mem_c' (comp_self hc3_info.1)
  -- Run A: G7 on (c₁, p₁.c', c₂, c₃, p₃.c') from S1A
  have hS1A_r : S1A r = false := (hOutRest r (inComps_r_false G r rest)).1.trans hSAr
  have hS1A_1 : ∀ x, comp G r c₁ x = true → S1A x = true := fun x hx =>
    (hOutRest x (h1r x hx)).1.trans (hSAfull c₁ List.mem_cons_self x hx)
  have hS1A_2 : ∀ x, comp G r c₂ x = true → S1A x = true := fun x hx =>
    (hOutRest x (h2r x hx)).1.trans (hSAfull c₂ (List.mem_cons_of_mem _ List.mem_cons_self) x hx)
  have hS1A_3 : ∀ x, comp G r c₃ x = true → S1A x = true := fun x hx =>
    (hOutRest x (h3r x hx)).1.trans (hSAfull c₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) x hx)
  let SA := clearHoles S1A [c₁, p₁.c', c₂, p₃.c']
  have hrA : Reach G S1A SA :=
    gadget_G7 hc1_info.1 p₁.adj_cc' hc2_info.1 hc3_info.1 p₃.adj_cc'
      hS1A_r (hS1A_1 c₁ (comp_self hc1_info.1)) (hS1A_1 p₁.c' p₁.mem_c')
      (hS1A_2 c₂ (comp_self hc2_info.1)) (hS1A_3 c₃ (comp_self hc3_info.1)) (hS1A_3 p₃.c' p₃.mem_c')
      hne12.symm hc2_1' hne13.symm hc3_1' hne23.symm hp3'_1 hp3'_1' hp3'_2
  -- Run B: G7 on (c₁, p₁.c', c₃, c₂, p₂.c') from S1B
  have hS1B_r : S1B r = false := (hOutRest r (inComps_r_false G r rest)).2.trans hSBr
  have hS1B_1 : ∀ x, comp G r c₁ x = true → S1B x = true := fun x hx =>
    (hOutRest x (h1r x hx)).2.trans (hSBfull c₁ List.mem_cons_self x hx)
  have hS1B_2 : ∀ x, comp G r c₂ x = true → S1B x = true := fun x hx =>
    (hOutRest x (h2r x hx)).2.trans (hSBfull c₂ (List.mem_cons_of_mem _ List.mem_cons_self) x hx)
  have hS1B_3 : ∀ x, comp G r c₃ x = true → S1B x = true := fun x hx =>
    (hOutRest x (h3r x hx)).2.trans (hSBfull c₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) x hx)
  let SB := clearHoles S1B [c₁, p₁.c', c₃, p₂.c']
  have hrB : Reach G S1B SB :=
    gadget_G7 hc1_info.1 p₁.adj_cc' hc3_info.1 hc2_info.1 p₂.adj_cc'
      hS1B_r (hS1B_1 c₁ (comp_self hc1_info.1)) (hS1B_1 p₁.c' p₁.mem_c')
      (hS1B_3 c₃ (comp_self hc3_info.1)) (hS1B_2 c₂ (comp_self hc2_info.1)) (hS1B_2 p₂.c' p₂.mem_c')
      hne13.symm hc3_1' hne12.symm hc2_1' hne23 hp2'_1 hp2'_1' hp2'_3
  let compsA := d1.1 :: p₂.toComp0 :: p₃.toComp1 :: restA
  let compsB := d1.1 :: p₂.toComp1 :: p₃.toComp0 :: restB
  refine ⟨SA, SB, compsA, compsB, hrRestA.trans hrA, hrRestB.trans hrB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hxOut
    simp only [inComps_cons, Bool.or_eq_false_iff] at hxOut
    obtain ⟨hx1, hx2, hx3, hxRest⟩ := hxOut
    have hO := hOutRest x hxRest
    have hninA : x ∉ [c₁, p₁.c', c₂, p₃.c'] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl)
      · rw [comp_self hc1_info.1] at hx1; exact Bool.noConfusion hx1
      · rw [p₁.mem_c'] at hx1; exact Bool.noConfusion hx1
      · rw [comp_self hc2_info.1] at hx2; exact Bool.noConfusion hx2
      · rw [p₃.mem_c'] at hx3; exact Bool.noConfusion hx3
    have hninB : x ∉ [c₁, p₁.c', c₃, p₂.c'] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl)
      · rw [comp_self hc1_info.1] at hx1; exact Bool.noConfusion hx1
      · rw [p₁.mem_c'] at hx1; exact Bool.noConfusion hx1
      · rw [comp_self hc3_info.1] at hx3; exact Bool.noConfusion hx3
      · rw [p₂.mem_c'] at hx2; exact Bool.noConfusion hx2
    exact ⟨(clearHoles_not_mem S1A hninA).trans hO.1, (clearHoles_not_mem S1B hninB).trans hO.2⟩
  · intro x; simp [compsA, d1.2.1, p₂.toComp0_inSet, p₃.toComp1_inSet, hInRestA x]
  · intro x; simp [compsB, d1.2.1, p₂.toComp1_inSet, p₃.toComp0_inSet, hInRestB x]
  · apply CompListValid_cons_comp hT hc1_info.1 d1.2.1 _ _ hnd1
      (fun c hc => by simp at hc; rcases hc with rfl | rfl | hcr; exact hc2_info.1; exact hc3_info.1; exact hadj_rest c hcr)
    · apply CompListValid_cons_comp hT hc2_info.1 p₂.toComp0_inSet _ _ hnd2
        (fun c hc => by simp at hc; rcases hc with rfl | hcr; exact hc3_info.1; exact hadj_rest c hcr)
      · exact CompListValid_cons_comp hT hc3_info.1 p₃.toComp1_inSet hValRestA hInRestA hnd3 hadj_rest
      · intro x; simp [p₃.toComp1_inSet, hInRestA x]
    · intro x; simp [p₂.toComp0_inSet, p₃.toComp1_inSet, hInRestA x]
  · apply CompListValid_cons_comp hT hc1_info.1 d1.2.1 _ _ hnd1
      (fun c hc => by simp at hc; rcases hc with rfl | rfl | hcr; exact hc2_info.1; exact hc3_info.1; exact hadj_rest c hcr)
    · apply CompListValid_cons_comp hT hc2_info.1 p₂.toComp1_inSet _ _ hnd2
        (fun c hc => by simp at hc; rcases hc with rfl | hcr; exact hc3_info.1; exact hadj_rest c hcr)
      · exact CompListValid_cons_comp hT hc3_info.1 p₃.toComp0_inSet hValRestB hInRestB hnd3 hadj_rest
      · intro x; simp [p₃.toComp0_inSet, hInRestB x]
    · intro x; simp [p₂.toComp1_inSet, p₃.toComp0_inSet, hInRestB x]
  · intro d hd a
    simp only [compsA, List.mem_cons] at hd
    rcases hd with rfl | rfl | rfl | hdR
    · apply d1.2.2.1 SA
      intro v hv
      have hnv2 : v ≠ c₂ := fun h => hne12 (comp_unique hT hc1_info.1 hc2_info.1 hv (h.symm ▸ comp_self hc2_info.1))
      have hnv3' : v ≠ p₃.c' := fun h => hne13 (comp_unique hT hc1_info.1 hc3_info.1 hv (h.symm ▸ p₃.mem_c'))
      dsimp only [SA]
      rw [p₁.ac_eq, p₁.ac'_eq]
      by_cases h1 : v = c₁ ∨ v = p₁.c'
      · simp only [h1, ↓reduceIte]
        rcases h1 with rfl | rfl <;> exact clearHoles_mem _ (by simp)
      · simp only [h1, ↓reduceIte]
        have h1' : v ≠ c₁ ∧ v ≠ p₁.c' := ⟨fun h => h1 (Or.inl h), fun h => h1 (Or.inr h)⟩
        rw [clearHoles_not_mem _ (by simp [h1'.1, h1'.2, hnv2, hnv3'])]
        exact hS1A_1 v hv
    · have hv_mem : comp G r c₂ (p₂.toComp0.emb.toFun a) = true := induceEmb_toFun_mem G (comp G r c₂) a
      dsimp only [SA]
      by_cases ha : a = p₂.ac
      · rw [ha]; dsimp only [PairedComp.toComp0]; rw [p₂.ac_eq, clearHoles_mem _ (by simp)]; simp
      · have hne2 : p₂.toComp0.emb.toFun a ≠ c₂ := fun h => ha (p₂.toComp0.emb.inj (by dsimp only [PairedComp.toComp0] at h ⊢; exact h.trans p₂.ac_eq.symm))
        have hne1 : p₂.toComp0.emb.toFun a ≠ c₁ := fun h => hne12 (comp_unique hT hc1_info.1 hc2_info.1 (h.symm ▸ comp_self hc1_info.1) hv_mem)
        have hne1' : p₂.toComp0.emb.toFun a ≠ p₁.c' := fun h => hne12 (comp_unique hT hc1_info.1 hc2_info.1 (h.symm ▸ p₁.mem_c') hv_mem)
        have hne3' : p₂.toComp0.emb.toFun a ≠ p₃.c' := fun h => hne23 (comp_unique hT hc2_info.1 hc3_info.1 hv_mem (h.symm ▸ p₃.mem_c'))
        rw [clearHoles_not_mem _ (by simp [hne1, hne1', hne2, hne3']), hS1A_2 _ hv_mem]
        have hs : singleton p₂.ac a = false := singleton_ne ha
        change true = !(singleton p₂.ac a); rw [hs]; rfl
    · have hv_mem : comp G r c₃ (p₃.toComp1.emb.toFun a) = true := induceEmb_toFun_mem G (comp G r c₃) a
      dsimp only [SA]
      by_cases ha : a = p₃.ac'
      · rw [ha]; dsimp only [PairedComp.toComp1]; rw [p₃.ac'_eq, clearHoles_mem _ (by simp)]; simp
      · have hne3' : p₃.toComp1.emb.toFun a ≠ p₃.c' := fun h => ha (p₃.toComp1.emb.inj (by dsimp only [PairedComp.toComp1] at h ⊢; exact h.trans p₃.ac'_eq.symm))
        have hne1 : p₃.toComp1.emb.toFun a ≠ c₁ := fun h => hne13 (comp_unique hT hc1_info.1 hc3_info.1 (h.symm ▸ comp_self hc1_info.1) hv_mem)
        have hne1' : p₃.toComp1.emb.toFun a ≠ p₁.c' := fun h => hne13 (comp_unique hT hc1_info.1 hc3_info.1 (h.symm ▸ p₁.mem_c') hv_mem)
        have hne2 : p₃.toComp1.emb.toFun a ≠ c₂ := fun h => hne23 (comp_unique hT hc2_info.1 hc3_info.1 (h.symm ▸ comp_self hc2_info.1) hv_mem)
        rw [clearHoles_not_mem _ (by simp [hne1, hne1', hne2, hne3']), hS1A_3 _ hv_mem]
        have hs : singleton p₃.ac' a = false := singleton_ne ha
        change true = !(singleton p₃.ac' a); rw [hs]; rfl
    · have hinRest : inComps G r rest (d.emb.toFun a) = true := by
        rw [← hInRestA]
        simp only [inAnyComp, List.any_eq_true]
        exact ⟨d, hdR, d.emb.inSet_toFun a⟩
      have hnin : d.emb.toFun a ∉ [c₁, p₁.c', c₂, p₃.c'] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h | h | h)
        · rw [h, h1r c₁ (comp_self hc1_info.1)] at hinRest; exact Bool.noConfusion hinRest
        · rw [h, h1r p₁.c' p₁.mem_c'] at hinRest; exact Bool.noConfusion hinRest
        · rw [h, h2r c₂ (comp_self hc2_info.1)] at hinRest; exact Bool.noConfusion hinRest
        · rw [h, h3r p₃.c' p₃.mem_c'] at hinRest; exact Bool.noConfusion hinRest
      dsimp only [SA]; rw [clearHoles_not_mem _ hnin]
      exact hMatchRestA d hdR a
  · intro d hd a
    simp only [compsB, List.mem_cons] at hd
    rcases hd with rfl | rfl | rfl | hdR
    · apply d1.2.2.1 SB
      intro v hv
      have hnv3 : v ≠ c₃ := fun h => hne13 (comp_unique hT hc1_info.1 hc3_info.1 hv (h.symm ▸ comp_self hc3_info.1))
      have hnv2' : v ≠ p₂.c' := fun h => hne12 (comp_unique hT hc1_info.1 hc2_info.1 hv (h.symm ▸ p₂.mem_c'))
      dsimp only [SB]
      rw [p₁.ac_eq, p₁.ac'_eq]
      by_cases h1 : v = c₁ ∨ v = p₁.c'
      · simp only [h1, ↓reduceIte]
        rcases h1 with rfl | rfl <;> exact clearHoles_mem _ (by simp)
      · simp only [h1, ↓reduceIte]
        have h1' : v ≠ c₁ ∧ v ≠ p₁.c' := ⟨fun h => h1 (Or.inl h), fun h => h1 (Or.inr h)⟩
        rw [clearHoles_not_mem _ (by simp [h1'.1, h1'.2, hnv3, hnv2'])]
        exact hS1B_1 v hv
    · have hv_mem : comp G r c₂ (p₂.toComp1.emb.toFun a) = true := induceEmb_toFun_mem G (comp G r c₂) a
      dsimp only [SB]
      by_cases ha : a = p₂.ac'
      · rw [ha]; dsimp only [PairedComp.toComp1]; rw [p₂.ac'_eq, clearHoles_mem _ (by simp)]; simp
      · have hne2' : p₂.toComp1.emb.toFun a ≠ p₂.c' := fun h => ha (p₂.toComp1.emb.inj (by dsimp only [PairedComp.toComp1] at h ⊢; exact h.trans p₂.ac'_eq.symm))
        have hne1 : p₂.toComp1.emb.toFun a ≠ c₁ := fun h => hne12 (comp_unique hT hc1_info.1 hc2_info.1 (h.symm ▸ comp_self hc1_info.1) hv_mem)
        have hne1' : p₂.toComp1.emb.toFun a ≠ p₁.c' := fun h => hne12 (comp_unique hT hc1_info.1 hc2_info.1 (h.symm ▸ p₁.mem_c') hv_mem)
        have hne3 : p₂.toComp1.emb.toFun a ≠ c₃ := fun h => hne23 (comp_unique hT hc2_info.1 hc3_info.1 hv_mem (h.symm ▸ comp_self hc3_info.1))
        rw [clearHoles_not_mem _ (by simp [hne1, hne1', hne3, hne2']), hS1B_2 _ hv_mem]
        have hs : singleton p₂.ac' a = false := singleton_ne ha
        change true = !(singleton p₂.ac' a); rw [hs]; rfl
    · have hv_mem : comp G r c₃ (p₃.toComp0.emb.toFun a) = true := induceEmb_toFun_mem G (comp G r c₃) a
      dsimp only [SB]
      by_cases ha : a = p₃.ac
      · rw [ha]; dsimp only [PairedComp.toComp0]; rw [p₃.ac_eq, clearHoles_mem _ (by simp)]; simp
      · have hne3 : p₃.toComp0.emb.toFun a ≠ c₃ := fun h => ha (p₃.toComp0.emb.inj (by dsimp only [PairedComp.toComp0] at h ⊢; exact h.trans p₃.ac_eq.symm))
        have hne1 : p₃.toComp0.emb.toFun a ≠ c₁ := fun h => hne13 (comp_unique hT hc1_info.1 hc3_info.1 (h.symm ▸ comp_self hc1_info.1) hv_mem)
        have hne1' : p₃.toComp0.emb.toFun a ≠ p₁.c' := fun h => hne13 (comp_unique hT hc1_info.1 hc3_info.1 (h.symm ▸ p₁.mem_c') hv_mem)
        have hne2' : p₃.toComp0.emb.toFun a ≠ p₂.c' := fun h => hne23 (comp_unique hT hc2_info.1 hc3_info.1 (h.symm ▸ p₂.mem_c') hv_mem)
        rw [clearHoles_not_mem _ (by simp [hne1, hne1', hne3, hne2']), hS1B_3 _ hv_mem]
        have hs : singleton p₃.ac a = false := singleton_ne ha
        change true = !(singleton p₃.ac a); rw [hs]; rfl
    · have hinRest : inComps G r rest (d.emb.toFun a) = true := by
        rw [← hInRestB]
        simp only [inAnyComp, List.any_eq_true]
        exact ⟨d, hdR, d.emb.inSet_toFun a⟩
      have hnin : d.emb.toFun a ∉ [c₁, p₁.c', c₃, p₂.c'] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (h | h | h | h)
        · rw [h, h1r c₁ (comp_self hc1_info.1)] at hinRest; exact Bool.noConfusion hinRest
        · rw [h, h1r p₁.c' p₁.mem_c'] at hinRest; exact Bool.noConfusion hinRest
        · rw [h, h3r c₃ (comp_self hc3_info.1)] at hinRest; exact Bool.noConfusion hinRest
        · rw [h, h2r p₂.c' p₂.mem_c'] at hinRest; exact Bool.noConfusion hinRest
      dsimp only [SB]; rw [clearHoles_not_mem _ hnin]
      exact hMatchRestB d hdR a
  · simp only [compsA, compsB, List.map_cons, sumNat_cons,
      PairedComp.toComp0_card, PairedComp.toComp1_card]
    have hp2 := p₂.sum_ge; have hp3 := p₃.sum_ge
    omega

private theorem apply_G7_even_tail {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    (r : Fin n) {c₁ c₂ c₃ : Fin n} {rest : List (Fin n)}
    (hnd : (c₁ :: c₂ :: c₃ :: rest).Nodup) (heven : rest.length % 2 = 0)
    (hcs : ∀ c ∈ c₁ :: c₂ :: c₃ :: rest, G.adj r c ∧ 2 ≤ G.deg c)
    (S₀ : Fin n → Bool) (hSr : S₀ r = false)
    (hSfull : ∀ c ∈ c₁ :: c₂ :: c₃ :: rest, ∀ x, comp G r c x = true → S₀ x = true) :
    ∃ (S_A S_B : Fin n → Bool) (comps_A comps_B : List (CompData G)),
      Reach G S₀ S_A ∧ Reach G S₀ S_B ∧
      (∀ x, inComps G r (c₁ :: c₂ :: c₃ :: rest) x = false → S_A x = S₀ x ∧ S_B x = S₀ x) ∧
      (∀ x, inAnyComp comps_A x = inComps G r (c₁ :: c₂ :: c₃ :: rest) x) ∧
      (∀ x, inAnyComp comps_B x = inComps G r (c₁ :: c₂ :: c₃ :: rest) x) ∧
      CompListValid comps_A ∧ CompListValid comps_B ∧
      (∀ d ∈ comps_A, ∀ a : Fin d.m, S_A (d.emb.toFun a) = !(d.hole a)) ∧
      (∀ d ∈ comps_B, ∀ a : Fin d.m, S_B (d.emb.toFun a) = !(d.hole a)) ∧
      sumNat (comps_A.map (fun d => card d.target)) +
        sumNat (comps_B.map (fun d => card d.target)) ≥
        (alpha (induceGraph G (comp G r c₁)) - 1) +
        (alpha (induceGraph G (comp G r c₂)) + 1) +
        (alpha (induceGraph G (comp G r c₃)) + 1) +
        sumNat (rest.map (fun c => alpha (induceGraph G (comp G r c)) + 1)) :=
  apply_G7_two_runs hT ih r hnd heven hcs S₀ S₀ hSr hSr hSfull hSfull

/-- Jump `d₁ → b₁ → v` from hole `v`, then pair `rest` at `b₁` via G1.
    Leaves `v` filled and `b₁` a hole, `D₁` with hole `d₁`, `rest` paired. -/
private theorem apply_jump_even_tail {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    {v b₁ d₁ : Fin n} {rest : List (Fin n)}
    (hvb1 : G.adj v b₁) (hnd : (d₁ :: rest).Nodup) (heven : rest.length % 2 = 0)
    (hcs : ∀ d ∈ d₁ :: rest, G.adj b₁ d ∧ 2 ≤ G.deg d)
    (S₀ : Fin n → Bool) (hSv : S₀ v = false) (hSb1 : S₀ b₁ = true)
    (hSfull : ∀ d ∈ d₁ :: rest, ∀ x, comp G b₁ d x = true → S₀ x = true) :
    ∃ (S_A S_B : Fin n → Bool) (comps_A comps_B : List (CompData G)),
      Reach G S₀ S_A ∧ Reach G S₀ S_B ∧
      S_A v = true ∧ S_B v = true ∧ S_A b₁ = false ∧ S_B b₁ = false ∧
      (∀ x, x ≠ v → x ≠ b₁ → inComps G b₁ (d₁ :: rest) x = false → S_A x = S₀ x ∧ S_B x = S₀ x) ∧
      (∀ x, inAnyComp comps_A x = inComps G b₁ (d₁ :: rest) x) ∧
      (∀ x, inAnyComp comps_B x = inComps G b₁ (d₁ :: rest) x) ∧
      CompListValid comps_A ∧ CompListValid comps_B ∧
      (∀ d ∈ comps_A, ∀ a : Fin d.m, S_A (d.emb.toFun a) = !(d.hole a)) ∧
      (∀ d ∈ comps_B, ∀ a : Fin d.m, S_B (d.emb.toFun a) = !(d.hole a)) ∧
      sumNat (comps_A.map (fun d => card d.target)) +
        sumNat (comps_B.map (fun d => card d.target)) ≥
        (alpha (induceGraph G (comp G b₁ d₁)) - 1) +
        sumNat (rest.map (fun d => alpha (induceGraph G (comp G b₁ d)) + 1)) := by
  have hnd1 : d₁ ∉ rest := (List.nodup_cons.mp hnd).1
  have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
  have hd1_info := hcs d₁ List.mem_cons_self
  have hcs_rest : ∀ d ∈ rest, G.adj b₁ d ∧ 2 ≤ G.deg d :=
    fun d hd => hcs d (List.mem_cons_of_mem _ hd)
  have hadj_rest : ∀ d ∈ rest, G.adj b₁ d := fun d hd => (hcs_rest d hd).1
  have hb1v_ne : b₁ ≠ v := (G.ne_of_adj hvb1).symm
  have hd1_ne_b1 : d₁ ≠ b₁ := (G.ne_of_adj hd1_info.1).symm
  have hd1_ne_v : d₁ ≠ v := fun h => by
    have := hSfull d₁ List.mem_cons_self d₁ (comp_self hd1_info.1)
    rw [h, hSv] at this; exact Bool.noConfusion this
  let S₁ := moveCfg S₀ d₁ b₁ v
  have hr1 : Reach G S₀ S₁ :=
    (Reach.refl S₀).move d₁ b₁ v (G.symm hd1_info.1) (G.symm hvb1)
      (hSfull d₁ List.mem_cons_self d₁ (comp_self hd1_info.1)) hSb1 hSv
  have hS1_b1 : S₁ b₁ = false := moveCfg_y S₀ hd1_ne_b1
  have hS1_v : S₁ v = true := moveCfg_z S₀ hd1_ne_v hb1v_ne
  have hS1_rest : ∀ d ∈ rest, ∀ x, comp G b₁ d x = true → S₁ x = true := by
    intro d hd x hx
    have hxd1 : x ≠ d₁ := fun h => hnd1 ((comp_unique hT hd1_info.1 (hadj_rest d hd) (comp_self hd1_info.1) (h ▸ hx)) ▸ hd)
    have hxb1 : x ≠ b₁ := comp_ne_r hx
    have hxv : x ≠ v := fun h => by
      have := hSfull d (List.mem_cons_of_mem _ hd) x hx
      rw [h, hSv] at this; exact Bool.noConfusion this
    dsimp [S₁]; rw [moveCfg_other S₀ hxd1 hxb1 hxv]
    exact hSfull d (List.mem_cons_of_mem _ hd) x hx
  obtain ⟨SA, SB, restA, restB, hrRestA, hrRestB, hOutRest, hInRestA, hInRestB,
    hValRestA, hValRestB, hMatchRestA, hMatchRestB, hSumRest⟩ :=
    pairEven_sum_bound hT b₁ rest hnd_rest heven hadj_rest (ihPairedList hT ih hcs_rest) S₁ hS1_b1 hS1_rest
  let comp1 := mkCompP3 hT hd1_info.1
  have hP3_1 : 2 * card comp1.1.target ≥ alpha (induceGraph G (comp G b₁ d₁)) - 1 := by
    rw [comp1.2.2.2]
    exact (ihClaimsComp hT ih hd1_info.1 hd1_info.2).P3 _
  have hOut_v : inComps G b₁ rest v = false := by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨d, hd, hvd⟩ := (inComps_iff G b₁ rest v).mp hin
    have := hSfull d (List.mem_cons_of_mem _ hd) v hvd
    rw [hSv] at this; exact Bool.noConfusion this
  have hOut_b1 : inComps G b₁ rest b₁ = false := inComps_r_false G b₁ rest
  have hdisj1 : ∀ x, comp G b₁ d₁ x = true → inComps G b₁ rest x = false := by
    intro x hx; rw [Bool.eq_false_iff]; intro hin
    obtain ⟨d, hd, hxd⟩ := (inComps_iff G b₁ rest x).mp hin
    exact hnd1 ((comp_unique hT hd1_info.1 (hadj_rest d hd) hx hxd) ▸ hd)
  let compsA := comp1.1 :: restA
  let compsB := comp1.1 :: restB
  refine ⟨SA, SB, compsA, compsB, hr1.trans hrRestA, hr1.trans hrRestB,
    (hOutRest v hOut_v).1.trans hS1_v, (hOutRest v hOut_v).2.trans hS1_v,
    (hOutRest b₁ hOut_b1).1.trans hS1_b1, (hOutRest b₁ hOut_b1).2.trans hS1_b1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hxv hxb1 hxOut
    simp only [inComps_cons, Bool.or_eq_false_iff] at hxOut
    have hO := hOutRest x hxOut.2
    have hxd1 : x ≠ d₁ := fun h => by rw [h, comp_self hd1_info.1] at hxOut; exact Bool.noConfusion hxOut.1
    have hS1x : S₁ x = S₀ x := moveCfg_other S₀ hxd1 hxb1 hxv
    exact ⟨hO.1.trans hS1x, hO.2.trans hS1x⟩
  · intro x; simp [compsA, comp1.2.1, hInRestA x]
  · intro x; simp [compsB, comp1.2.1, hInRestB x]
  · exact CompListValid_cons_comp hT hd1_info.1 comp1.2.1 hValRestA hInRestA hnd1 hadj_rest
  · exact CompListValid_cons_comp hT hd1_info.1 comp1.2.1 hValRestB hInRestB hnd1 hadj_rest
  · intro d hd a
    simp only [compsA, List.mem_cons] at hd
    rcases hd with rfl | hdR
    · apply comp1.2.2.1 SA
      intro x hx
      rw [(hOutRest x (hdisj1 x hx)).1]
      dsimp only [S₁]
      by_cases hxd1 : x = d₁
      · subst hxd1; simp [moveCfg_x]
      · have hxb1 : x ≠ b₁ := comp_ne_r hx
        have hxv : x ≠ v := fun h => by
          have := hSfull d₁ List.mem_cons_self x hx; rw [h, hSv] at this; exact Bool.noConfusion this
        rw [moveCfg_other S₀ hxd1 hxb1 hxv, hSfull d₁ List.mem_cons_self x hx]
        simp [hxd1]
    · exact hMatchRestA d hdR a
  · intro d hd a
    simp only [compsB, List.mem_cons] at hd
    rcases hd with rfl | hdR
    · apply comp1.2.2.1 SB
      intro x hx
      rw [(hOutRest x (hdisj1 x hx)).2]
      dsimp only [S₁]
      by_cases hxd1 : x = d₁
      · subst hxd1; simp [moveCfg_x]
      · have hxb1 : x ≠ b₁ := comp_ne_r hx
        have hxv : x ≠ v := fun h => by
          have := hSfull d₁ List.mem_cons_self x hx; rw [h, hSv] at this; exact Bool.noConfusion this
        rw [moveCfg_other S₀ hxd1 hxb1 hxv, hSfull d₁ List.mem_cons_self x hx]
        simp [hxd1]
    · exact hMatchRestB d hdR a
  · simp only [compsA, compsB, List.map_cons, sumNat_cons]
    omega

/-- Edge-combine lemma: given `S_final` reached from `initCfg H` with components `cu`
    strictly inside `T_u - u` and `cv` strictly inside `T_v - v`, leaving `u, v` as holes
    and all `lu, lv` leaves filled, bounds `lu.length + lv.length + ∑ cu + ∑ cv ≤ Fs G H`. -/
private theorem edge_combine_bound {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v) {H S : Fin n → Bool} (hreach : Reach G (initCfg H) S)
    (cu cv : List (CompData G))
    (hVA : CompListValid cu) (hVB : CompListValid cv)
    (hIA : ∀ x, inAnyComp cu x = inComps G u (nontrivNeighborsEdge G u v) x)
    (hIB : ∀ x, inAnyComp cv x = inComps G v (nontrivNeighborsEdge G v u) x)
    (hMA : ∀ d ∈ cu, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a))
    (hMB : ∀ d ∈ cv, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a))
    (hSu : S u = false) (hSv : S v = false)
    (hL_u : ∀ l ∈ leafNeighborsEdge G u v, S l = true)
    (hL_v : ∀ l ∈ leafNeighborsEdge G v u, S l = true) :
    (leafNeighborsEdge G u v).length + (leafNeighborsEdge G v u).length +
      sumNat (cu.map (fun d => card d.target)) +
      sumNat (cv.map (fun d => card d.target)) ≤ Fs G H := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  let lu := leafNeighborsEdge G u v
  let lv := leafNeighborsEdge G v u
  let Au := nontrivNeighborsEdge G u v
  let Bv := nontrivNeighborsEdge G v u
  have hA_sub : ∀ x, inAnyComp cu x = true → comp G v u x = true ∧ x ≠ u := by
    intro x hx; rw [hIA] at hx
    obtain ⟨a, ha, hxa⟩ := (inComps_iff G u Au x).mp hx
    have ha_info := mem_nontrivNeighborsEdge.mp ha
    exact ⟨comp_sub_edge hT huv ha_info.1 ha_info.2.2 hxa, comp_ne_r hxa⟩
  have hB_sub : ∀ x, inAnyComp cv x = true → comp G u v x = true ∧ x ≠ v := by
    intro x hx; rw [hIB] at hx
    obtain ⟨b, hb, hxb⟩ := (inComps_iff G v Bv x).mp hx
    have hb_info := mem_nontrivNeighborsEdge.mp hb
    exact ⟨comp_sub_edge hT (G.symm huv) hb_info.1 hb_info.2.2 hxb, comp_ne_r hxb⟩
  have hval := CompListValid_edge_append hT huv hVA hVB hA_sub hB_sub
  have hmatch : ∀ d ∈ cu ++ cv, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a) := by
    intro d hd a
    rcases List.mem_append.mp hd with hdu | hdv
    · exact hMA d hdu a
    · exact hMB d hdv a
  have hnd_lulv : (lu ++ lv).Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_leafNeighborsEdge G u v, nodup_leafNeighborsEdge G v u, ?_⟩
    intro x hx1 y hx2 heq
    subst heq
    have h1 := mem_leafNeighborsEdge.mp hx1; have h2 := mem_leafNeighborsEdge.mp hx2
    exact comp_edge_disjoint hT huv x
      ⟨comp_walkOn_mem (comp_self (G.symm huv)) (.cons (by simp [huv_ne]) h1.1 (.nil (by simp [h1.2.2]))),
       comp_walkOn_mem (comp_self huv) (.cons (by simp [huv_ne.symm]) h2.1 (.nil (by simp [h2.2.2])))⟩
  have hleaf_in_S : ∀ l ∈ lu ++ lv, !inAnyComp (cu ++ cv) l && S l = true := by
    intro l hl
    rcases List.mem_append.mp hl with hlu | hlv
    · have hl_info := mem_leafNeighborsEdge.mp hlu
      have hlA : inComps G u Au l = false := by
        rw [Bool.eq_false_iff]; intro hin
        obtain ⟨a, ha, hla⟩ := (inComps_iff G u Au l).mp hin
        have hle := comp_unique_neighbor hT (mem_nontrivNeighborsEdge.mp ha).1 hla hl_info.1
        subst hle; have := (mem_nontrivNeighborsEdge.mp ha).2.1; omega
      have hlB : inComps G v Bv l = false := by
        rw [Bool.eq_false_iff]; intro hin
        have h1 := (hB_sub l (by rw [hIB]; exact hin)).1
        have h2 : comp G v u l = true :=
          comp_walkOn_mem (comp_self (G.symm huv)) (.cons (by simp [huv_ne]) hl_info.1 (.nil (by simp [hl_info.2.2])))
        exact comp_edge_disjoint hT huv l ⟨h2, h1⟩
      have hnotin : inAnyComp (cu ++ cv) l = false := by rw [inAnyComp_append, hIA, hIB, hlA, hlB]; rfl
      rw [hnotin, hL_u l hlu]; rfl
    · have hl_info := mem_leafNeighborsEdge.mp hlv
      have hlB : inComps G v Bv l = false := by
        rw [Bool.eq_false_iff]; intro hin
        obtain ⟨b, hb, hlb⟩ := (inComps_iff G v Bv l).mp hin
        have hle := comp_unique_neighbor hT (mem_nontrivNeighborsEdge.mp hb).1 hlb hl_info.1
        subst hle; have := (mem_nontrivNeighborsEdge.mp hb).2.1; omega
      have hlA : inComps G u Au l = false := by
        rw [Bool.eq_false_iff]; intro hin
        have h1 := (hA_sub l (by rw [hIA]; exact hin)).1
        have h2 : comp G u v l = true :=
          comp_walkOn_mem (comp_self huv) (.cons (by simp [huv_ne.symm]) hl_info.1 (.nil (by simp [hl_info.2.2])))
        exact comp_edge_disjoint hT huv l ⟨h1, h2⟩
      have hnotin : inAnyComp (cu ++ cv) l = false := by rw [inAnyComp_append, hIA, hIB, hlA, hlB]; rfl
      rw [hnotin, hL_v l hlv]; rfl
  have hiso : ∀ x y, inAnyComp (cu ++ cv) x = false → S x = true → G.adj x y →
      S y = false ∧ inAnyComp (cu ++ cv) y = false := by
    intro x y hxOut hxS hxy
    rw [inAnyComp_append, hIA, hIB, Bool.or_eq_false_iff] at hxOut
    have hxu : x ≠ u := fun h => by rw [h, hSu] at hxS; exact Bool.noConfusion hxS
    have hxv : x ≠ v := fun h => by rw [h, hSv] at hxS; exact Bool.noConfusion hxS
    rcases comp_edge_cover hT huv x with hxTu | hxTv
    · obtain ⟨a, hua, hxa⟩ := comp_cover hT hxu
      have hav : a ≠ v := fun h => comp_edge_disjoint hT huv x ⟨hxTu, h ▸ hxa⟩
      have hdeg := deg_pos_of_adj (G.symm hua)
      have ha_deg1 : G.deg a = 1 := by
        by_cases hd1 : G.deg a = 1
        · exact hd1
        · exfalso
          have ha_mem : a ∈ Au := mem_nontrivNeighborsEdge.mpr ⟨hua, by omega, hav⟩
          have hin : inComps G u Au x = true := (inComps_iff G u Au x).mpr ⟨a, ha_mem, hxa⟩
          rw [hxOut.1] at hin; exact Bool.noConfusion hin
      have hxa_eq := comp_eq_singleton_of_deg_one hua ha_deg1 x hxa
      subst hxa_eq
      obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff x).mp ha_deg1
      have hyu : y = u := huniq y hxy |>.trans (huniq u (G.symm hua)).symm
      subst hyu
      have hyB : inComps G v Bv y = false := by
        rw [Bool.eq_false_iff]; intro hin
        exact comp_edge_disjoint hT huv y ⟨comp_self (G.symm huv), (hB_sub y (by rw [hIB]; exact hin)).1⟩
      refine ⟨hSu, ?_⟩
      rw [inAnyComp_append, hIA, hIB, inComps_r_false, hyB]; rfl
    · obtain ⟨b, hvb, hxb⟩ := comp_cover hT hxv
      have hbu : b ≠ u := fun h => comp_edge_disjoint hT huv x ⟨h ▸ hxb, hxTv⟩
      have hdeg := deg_pos_of_adj (G.symm hvb)
      have hb_deg1 : G.deg b = 1 := by
        by_cases hd1 : G.deg b = 1
        · exact hd1
        · exfalso
          have hb_mem : b ∈ Bv := mem_nontrivNeighborsEdge.mpr ⟨hvb, by omega, hbu⟩
          have hin : inComps G v Bv x = true := (inComps_iff G v Bv x).mpr ⟨b, hb_mem, hxb⟩
          rw [hxOut.2] at hin; exact Bool.noConfusion hin
      have hxb_eq := comp_eq_singleton_of_deg_one hvb hb_deg1 x hxb
      subst hxb_eq
      obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff x).mp hb_deg1
      have hyv : y = v := huniq y hxy |>.trans (huniq v (G.symm hvb)).symm
      subst hyv
      have hyA : inComps G u Au y = false := by
        rw [Bool.eq_false_iff]; intro hin
        exact comp_edge_disjoint hT huv y ⟨(hA_sub y (by rw [hIA]; exact hin)).1, comp_self huv⟩
      refine ⟨hSv, ?_⟩
      rw [inAnyComp_append, hIA, hIB, hyA, inComps_r_false]; rfl
  have hle := le_Fs_of_combine_isolated hreach (cu ++ cv) hval hmatch hiso
  have hcnt := countP_ge_length_of_subset (fun w => !inAnyComp (cu ++ cv) w && S w) (lu ++ lv) hnd_lulv hleaf_in_S
  rw [List.length_append] at hcnt
  rw [List.map_append, sumNat_append] at hle
  dsimp only [lu, lv] at hcnt
  omega

/-- Combined alpha bound when `T_v` has `s_v = 0` and unique nontrivial neighbor `b₁` (`t_v = 1`). -/
private theorem alpha_edge_deg2_le {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v b₁ : Fin n} (huv : G.adj u v) (hvb1 : G.adj v b₁) (hb1_deg : 2 ≤ G.deg b₁)
    (hlv : leafNeighborsEdge G v u = []) (hBv : nontrivNeighborsEdge G v u = [b₁]) :
    alpha G ≤ (leafNeighborsEdge G u v).length + (leafNeighborsEdge G b₁ v).length + 1 +
      (if (nontrivNeighborsEdge G b₁ v).length = 0 then 0 else 1) +
      sumNat ((nontrivNeighborsEdge G u v).map (fun a => alpha (induceGraph G (comp G u a)))) +
      sumNat ((nontrivNeighborsEdge G b₁ v).map (fun d => alpha (induceGraph G (comp G b₁ d)))) := by
  have hb1_pos := leafNeighborsEdge_add_nontriv_pos (G.symm hvb1) hb1_deg
  have hb1_le := alpha_Tu_le hT (G.symm hvb1)
  have hTv_le := alpha_Tu_deg2_le hT (G.symm huv) hvb1 hlv hBv
  apply alpha_le_of_forall; intro I hI
  cases hIu : I u <;> cases hIv : I v
  · have h := alpha_le_at_edge_of_both_false hT huv hI hIu hIv
    rw [hlv, hBv] at h
    simp only [List.length_nil, List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at h
    by_cases hDk : (nontrivNeighborsEdge G b₁ v).length = 0 <;>
    by_cases hly : (leafNeighborsEdge G b₁ v).length = 0 <;>
    simp only [hDk, hly, ↓reduceIte] at hb1_le ⊢ <;> omega
  · have h := alpha_le_at_edge_of_right_true hT huv hI hIv
    have hmin := Nat.min_le_left (alpha (induceGraph G (comp G u v)))
      (1 + sumNat ((nontrivNeighborsEdge G v u).map (fun b => alpha (induceGraph G (comp G v b)))))
    by_cases hDk : (nontrivNeighborsEdge G b₁ v).length = 0 <;>
    simp only [hDk, ↓reduceIte] <;> omega
  · have h := alpha_le_at_edge_of_left_true hT huv hI hIu
    have hmin := Nat.min_le_right (alpha (induceGraph G (comp G v u)))
      (1 + sumNat ((nontrivNeighborsEdge G u v).map (fun a => alpha (induceGraph G (comp G u a)))))
    rw [hlv, hBv] at h
    simp only [List.length_nil, List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at h
    by_cases hDk : (nontrivNeighborsEdge G b₁ v).length = 0 <;>
    by_cases hly : (leafNeighborsEdge G b₁ v).length = 0 <;>
    simp only [hDk, hly, ↓reduceIte] at hb1_le ⊢ <;> omega
  · exfalso; exact hI u v huv ⟨hIu, hIv⟩

/-- Swap a peg at `r` to an adjacent leaf `l` in an independent set `I`. -/
private theorem swap_leaf_indep {n : Nat} {G : SimpleGraph n}
    {I : Fin n → Bool} (hI : IsIndep G I) {r l : Fin n}
    (hrl : G.adj r l) (hdeg : G.deg l = 1) (hIr : I r = true) :
    let I' : Fin n → Bool := fun x => if x = r then false else if x = l then true else I x
    IsIndep G I' ∧ card I ≤ card I' ∧ I' r = false := by
  intro I'
  have hl_ne_r : l ≠ r := (G.ne_of_adj hrl).symm
  refine ⟨?_, ?_, by simp [I']⟩
  · intro x y hxy ⟨hx, hy⟩
    by_cases hxr : x = r
    · subst hxr; simp [I'] at hx
    · by_cases hyr : y = r
      · subst hyr; simp [I'] at hy
      · by_cases hxl : x = l
        · subst hxl
          obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff x).mp hdeg
          exact hyr ((huniq y hxy).trans (huniq r (G.symm hrl)).symm)
        · by_cases hyl : y = l
          · subst hyl
            obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff y).mp hdeg
            exact hxr ((huniq x (G.symm hxy)).trans (huniq r (G.symm hrl)).symm)
          · simp [I', hxr, hxl] at hx; simp [I', hyr, hyl] at hy
            exact hI x y hxy ⟨hx, hy⟩
  · have hIl : I l = false := by
      cases h : I l
      · rfl
      · exfalso; exact hI r l hrl ⟨hIr, h⟩
    have hsp := card_split (fun x => decide (x = r ∨ x = l)) I
    have hsp' := card_split (fun x => decide (x = r ∨ x = l)) I'
    have hout : (List.finRange n).countP (fun x => !decide (x = r ∨ x = l) && I' x) =
        (List.finRange n).countP (fun x => !decide (x = r ∨ x = l) && I x) := by
      apply countP_congr; intro x _
      by_cases hx : x = r ∨ x = l
      · simp [hx]
      · have hxr : x ≠ r := fun h => hx (Or.inl h)
        have hxl : x ≠ l := fun h => hx (Or.inr h)
        simp [I', hxr, hxl]
    have hdisj : ∀ x ∈ List.finRange n, ¬ (decide (x = r) = true ∧ decide (x = l) = true) := by
      intro x _ ⟨h1, h2⟩; simp at h1 h2; exact hl_ne_r (h2.symm.trans h1)
    have heq_in (f : Fin n → Bool) :
        (List.finRange n).countP (fun x => decide (x = r ∨ x = l) && f x) =
        (List.finRange n).countP (fun x => decide (x = r) && f x) +
        (List.finRange n).countP (fun x => decide (x = l) && f x) := by
      have hc : (List.finRange n).countP (fun x => decide (x = r ∨ x = l) && f x) =
          (List.finRange n).countP (fun x => (decide (x = r) || decide (x = l)) && f x) := by
        apply countP_congr; intro x _; simp
      rw [hc]; exact countP_disjoint_or (fun x => decide (x = r)) (fun x => decide (x = l)) f _ hdisj
    have hcnt_r : (List.finRange n).countP (fun x => decide (x = r) && I x) = 1 := by
      have hc : (List.finRange n).countP (fun x => decide (x = r) && I x) =
          (List.finRange n).countP (fun x => decide (x = r)) := by
        apply countP_congr; intro x _; by_cases h : x = r <;> simp_all
      rw [hc, countP_singleton_eq_one]
    have hcnt_l : (List.finRange n).countP (fun x => decide (x = l) && I x) = 0 := by
      rw [countP_eq_zero_iff]; intro x _; by_cases h : x = l <;> simp_all
    have hcnt_r' : (List.finRange n).countP (fun x => decide (x = r) && I' x) = 0 := by
      rw [countP_eq_zero_iff]; intro x _; by_cases h : x = r <;> simp_all [I']
    have hcnt_l' : (List.finRange n).countP (fun x => decide (x = l) && I' x) = 1 := by
      have hc : (List.finRange n).countP (fun x => decide (x = l) && I' x) =
          (List.finRange n).countP (fun x => decide (x = l)) := by
        apply countP_congr; intro x _
        by_cases h : x = l
        · subst h; simp [I', hl_ne_r]
        · simp [h]
      rw [hc, countP_singleton_eq_one]
    rw [heq_in I, hcnt_r, hcnt_l] at hsp
    rw [heq_in I', hcnt_r', hcnt_l'] at hsp'
    omega

/-- When `1 ≤ (leafNeighborsEdge G u v).length`, we drop the extra `+1` in `alpha_edge_deg2_le`. -/
private theorem alpha_edge_deg2_le_of_leaf {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v b₁ : Fin n} (huv : G.adj u v) (hvb1 : G.adj v b₁)
    (hlv : leafNeighborsEdge G v u = []) (hBv : nontrivNeighborsEdge G v u = [b₁])
    (hsu : 1 ≤ (leafNeighborsEdge G u v).length) :
    alpha G ≤ (leafNeighborsEdge G u v).length + (leafNeighborsEdge G b₁ v).length + 1 +
      sumNat ((nontrivNeighborsEdge G u v).map (fun a => alpha (induceGraph G (comp G u a)))) +
      sumNat ((nontrivNeighborsEdge G b₁ v).map (fun d => alpha (induceGraph G (comp G b₁ d)))) := by
  have hb1_le := alpha_Tu_le hT (G.symm hvb1)
  have hTv_le := alpha_Tu_deg2_le hT (G.symm huv) hvb1 hlv hBv
  have hnot_u_true : ∀ I : Fin n → Bool, IsIndep G I → I u = false →
      card I ≤ (leafNeighborsEdge G u v).length + (leafNeighborsEdge G b₁ v).length + 1 +
        sumNat ((nontrivNeighborsEdge G u v).map (fun a => alpha (induceGraph G (comp G u a)))) +
        sumNat ((nontrivNeighborsEdge G b₁ v).map (fun d => alpha (induceGraph G (comp G b₁ d)))) := by
    intro I hI hIu
    cases hIv : I v
    · have h := alpha_le_at_edge_of_both_false hT huv hI hIu hIv
      rw [hlv, hBv] at h
      simp only [List.length_nil, List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at h
      by_cases hly : (leafNeighborsEdge G b₁ v).length = 0 <;> simp only [hly, ↓reduceIte] at hb1_le <;> omega
    · have h := alpha_le_at_edge_of_right_true hT huv hI hIv
      have hmin := Nat.min_le_left (alpha (induceGraph G (comp G u v)))
        (1 + sumNat ((nontrivNeighborsEdge G v u).map (fun b => alpha (induceGraph G (comp G v b)))))
      omega
  apply alpha_le_of_forall; intro I hI
  cases hIu : I u
  · exact hnot_u_true I hI hIu
  · obtain ⟨l, hl_mem⟩ : ∃ l, l ∈ leafNeighborsEdge G u v := by
      cases h : leafNeighborsEdge G u v with
      | nil => rw [h] at hsu; simp at hsu
      | cons l _ => exact ⟨l, List.mem_cons_self⟩
    have hl_info := mem_leafNeighborsEdge.mp hl_mem
    obtain ⟨hI'indep, hcard_le, hI'u⟩ := swap_leaf_indep hI hl_info.1 hl_info.2.1 hIu
    have hb := hnot_u_true _ hI'indep hI'u
    omega

/-- Combine components in `Au` (`T_u - u`) and `Dk` (`T_{b₁} - b₁`) when `s_v = 0`, `Bv = [b₁]`,
    and `u, b₁` are holes, counting arbitrary nodup `pegs` outside `cu ++ cD`. -/
private theorem deg2_combine_bound {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v b₁ : Fin n} (huv : G.adj u v) (hvb1 : G.adj v b₁)
    (hlv : leafNeighborsEdge G v u = []) (hBv : nontrivNeighborsEdge G v u = [b₁])
    {H S : Fin n → Bool} (hreach : Reach G (initCfg H) S)
    (cu cD : List (CompData G)) (hVA : CompListValid cu) (hVD : CompListValid cD)
    (hIA : ∀ x, inAnyComp cu x = inComps G u (nontrivNeighborsEdge G u v) x)
    (hID : ∀ x, inAnyComp cD x = inComps G b₁ (nontrivNeighborsEdge G b₁ v) x)
    (hMA : ∀ d ∈ cu, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a))
    (hMD : ∀ d ∈ cD, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a))
    (hSu : S u = false) (hSb1 : S b₁ = false)
    (pegs : List (Fin n)) (hnd : pegs.Nodup)
    (hpegs : ∀ p ∈ pegs, inAnyComp (cu ++ cD) p = false ∧ S p = true) :
    pegs.length + sumNat (cu.map (fun d => card d.target)) +
      sumNat (cD.map (fun d => card d.target)) ≤ Fs G H := by
  let Au := nontrivNeighborsEdge G u v
  let Dk := nontrivNeighborsEdge G b₁ v
  have hb1_ne_u : b₁ ≠ u := (mem_nontrivNeighborsEdge.mp (hBv ▸ List.mem_cons_self)).2.2
  have hA_sub : ∀ x, inAnyComp cu x = true → comp G v u x = true ∧ x ≠ u := by
    intro x hx; rw [hIA] at hx
    obtain ⟨a, ha, hxa⟩ := (inComps_iff G u Au x).mp hx
    have ha_info := mem_nontrivNeighborsEdge.mp ha
    exact ⟨comp_sub_edge hT huv ha_info.1 ha_info.2.2 hxa, comp_ne_r hxa⟩
  have hD_sub_b1 : ∀ x, inAnyComp cD x = true → comp G v b₁ x = true ∧ x ≠ b₁ := by
    intro x hx; rw [hID] at hx
    obtain ⟨d, hd, hxd⟩ := (inComps_iff G b₁ Dk x).mp hx
    have hd_info := mem_nontrivNeighborsEdge.mp hd
    exact ⟨comp_sub_edge hT (G.symm hvb1) hd_info.1 hd_info.2.2 hxd, comp_ne_r hxd⟩
  have hD_sub : ∀ x, inAnyComp cD x = true → comp G u v x = true ∧ x ≠ v := by
    intro x hx
    have ⟨hxb1, _⟩ := hD_sub_b1 x hx
    exact ⟨comp_sub_edge hT (G.symm huv) hvb1 hb1_ne_u hxb1, comp_ne_r hxb1⟩
  have hdisj : ∀ x, inAnyComp cu x = true → inAnyComp cD x = false := by
    intro x hx; rw [Bool.eq_false_iff]; intro hy
    exact comp_edge_disjoint hT huv x ⟨(hA_sub x hx).1, (hD_sub x hy).1⟩
  have hnoEdge : ∀ x y, inAnyComp cu x = true → inAnyComp cD y = true → ¬ G.adj x y := by
    intro x y hx hy hxy
    have hx_sub := hA_sub x hx
    exact hx_sub.2 (comp_edge_only_edge hT huv hx_sub.1 (hD_sub y hy).1 hxy).1
  have hval := CompListValid.append hVA hVD hdisj hnoEdge
  have hmatch : ∀ d ∈ cu ++ cD, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a) := by
    intro d hd a; rcases List.mem_append.mp hd with h1 | h2
    · exact hMA d h1 a
    · exact hMD d h2 a
  have hu_out : inAnyComp (cu ++ cD) u = false := by
    rw [inAnyComp_append, hIA, hID, inComps_r_false, Bool.false_or]
    rw [Bool.eq_false_iff]; intro huD
    exact comp_edge_disjoint hT huv u ⟨comp_self (G.symm huv), (hD_sub u (hID u ▸ huD)).1⟩
  have hb1_out : inAnyComp (cu ++ cD) b₁ = false := by
    rw [inAnyComp_append, hIA, hID, inComps_r_false, Bool.or_false]
    rw [Bool.eq_false_iff]; intro hb1A
    have h1 := (hA_sub b₁ (hIA b₁ ▸ hb1A)).1
    have h2 := comp_sub_edge hT (G.symm huv) hvb1 hb1_ne_u (comp_self hvb1)
    exact comp_edge_disjoint hT huv b₁ ⟨h1, h2⟩
  have hiso : ∀ x y, inAnyComp (cu ++ cD) x = false → S x = true → G.adj x y →
      S y = false ∧ inAnyComp (cu ++ cD) y = false := by
    intro x y hxOut hxS hxy
    rw [inAnyComp_append, hIA, hID, Bool.or_eq_false_iff] at hxOut
    have hxu : x ≠ u := fun h => by rw [h, hSu] at hxS; exact Bool.noConfusion hxS
    have hxb1 : x ≠ b₁ := fun h => by rw [h, hSb1] at hxS; exact Bool.noConfusion hxS
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := (G.ne_of_adj hxy).symm
      obtain ⟨b, hxb, hyb⟩ := comp_cover hT hyv
      by_cases hbu : b = u
      · subst hbu
        have hyu : y = b := comp_unique_neighbor hT (G.symm huv) hyb hxy
        subst hyu; exact ⟨hSu, hu_out⟩
      · have hdb := deg_pos_of_adj (G.symm hxb)
        have hbb1 : b = b₁ := by
          by_cases hd1 : G.deg b = 1
          · have hm : b ∈ leafNeighborsEdge G x u := mem_leafNeighborsEdge.mpr ⟨hxb, hd1, hbu⟩
            rw [hlv] at hm; simp at hm
          · have hm : b ∈ nontrivNeighborsEdge G x u := mem_nontrivNeighborsEdge.mpr ⟨hxb, by omega, hbu⟩
            rw [hBv] at hm; exact List.mem_singleton.mp hm
        subst hbb1
        have hyb1 : y = b := comp_unique_neighbor hT hvb1 hyb hxy
        subst hyb1; exact ⟨hSb1, hb1_out⟩
    · rcases comp_edge_cover hT huv x with hxTu | hxTv
      · obtain ⟨a, hua, hxa⟩ := comp_cover hT hxu
        have hav : a ≠ v := fun h => comp_edge_disjoint hT huv x ⟨hxTu, h ▸ hxa⟩
        have hdeg := deg_pos_of_adj (G.symm hua)
        have ha_deg1 : G.deg a = 1 := by
          by_cases hd1 : G.deg a = 1
          · exact hd1
          · exfalso
            have ha_mem : a ∈ Au := mem_nontrivNeighborsEdge.mpr ⟨hua, by omega, hav⟩
            have hin : inComps G u Au x = true := (inComps_iff G u Au x).mpr ⟨a, ha_mem, hxa⟩
            rw [hxOut.1] at hin; exact Bool.noConfusion hin
        have hxa_eq := comp_eq_singleton_of_deg_one hua ha_deg1 x hxa
        subst hxa_eq
        obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff x).mp ha_deg1
        have hyu : y = u := (huniq y hxy).trans (huniq u (G.symm hua)).symm
        subst hyu; exact ⟨hSu, hu_out⟩
      · obtain ⟨b, hvb, hxb⟩ := comp_cover hT hxv
        have hbu : b ≠ u := fun h => comp_edge_disjoint hT huv x ⟨h ▸ hxb, hxTv⟩
        have hdb := deg_pos_of_adj (G.symm hvb)
        have hbb1 : b = b₁ := by
          by_cases hd1 : G.deg b = 1
          · have hm : b ∈ leafNeighborsEdge G v u := mem_leafNeighborsEdge.mpr ⟨hvb, hd1, hbu⟩
            rw [hlv] at hm; simp at hm
          · have hm : b ∈ nontrivNeighborsEdge G v u := mem_nontrivNeighborsEdge.mpr ⟨hvb, by omega, hbu⟩
            rw [hBv] at hm; exact List.mem_singleton.mp hm
        have hxb1_comp : comp G v b₁ x = true := hbb1 ▸ hxb
        obtain ⟨d, hb1d, hxd⟩ := comp_cover hT hxb1
        have hdv : d ≠ v := fun h => comp_edge_disjoint hT hvb1 x ⟨h ▸ hxd, hxb1_comp⟩
        have hdd := deg_pos_of_adj (G.symm hb1d)
        have hd_deg1 : G.deg d = 1 := by
          by_cases hd1 : G.deg d = 1
          · exact hd1
          · exfalso
            have hd_mem : d ∈ Dk := mem_nontrivNeighborsEdge.mpr ⟨hb1d, by omega, hdv⟩
            have hin : inComps G b₁ Dk x = true := (inComps_iff G b₁ Dk x).mpr ⟨d, hd_mem, hxd⟩
            rw [hxOut.2] at hin; exact Bool.noConfusion hin
        have hxd_eq := comp_eq_singleton_of_deg_one hb1d hd_deg1 x hxd
        subst hxd_eq
        obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff x).mp hd_deg1
        have hyb1 : y = b₁ := (huniq y hxy).trans (huniq b₁ (G.symm hb1d)).symm
        subst hyb1; exact ⟨hSb1, hb1_out⟩
  have hle := le_Fs_of_combine_isolated hreach (cu ++ cD) hval hmatch hiso
  have hcnt := countP_ge_length_of_subset (fun w => !inAnyComp (cu ++ cD) w && S w) pegs hnd
    (fun p hp => by have ⟨h1, h2⟩ := hpegs p hp; simp [h1, h2])
  rw [List.map_append, sumNat_append] at hle
  omega

/-! ## Part 1: Proof of `(⋄₂)` (`2 * Fs2 G u v ≥ alpha G - 1`) for `n ≥ 4` -/

private theorem prove_D2 {n : Nat} (_hn : 4 ≤ n) {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H) :
    ∀ u v : Fin n, G.adj u v → 2 * Fs2 G u v ≥ alpha G - 1 := by
  have hD2_even_left : ∀ u v : Fin n, G.adj u v →
      (nontrivNeighborsEdge G u v).length % 2 = 0 → 2 * Fs2 G u v ≥ alpha G - 1 := by
    intro u v huv htu_even
    have huv_ne : u ≠ v := G.ne_of_adj huv
    let lu := leafNeighborsEdge G u v
    let lv := leafNeighborsEdge G v u
    let Au := nontrivNeighborsEdge G u v
    let Bv := nontrivNeighborsEdge G v u
    have hAu_cs : ∀ a ∈ Au, G.adj u a ∧ 2 ≤ G.deg a := fun a ha =>
      ⟨(mem_nontrivNeighborsEdge.mp ha).1, (mem_nontrivNeighborsEdge.mp ha).2.1⟩
    have hBv_cs : ∀ b ∈ Bv, G.adj v b ∧ 2 ≤ G.deg b := fun b hb =>
      ⟨(mem_nontrivNeighborsEdge.mp hb).1, (mem_nontrivNeighborsEdge.mp hb).2.1⟩
    let S₀ := initCfg (pair u v)
    have hS0_u : S₀ u = false := initCfg_eq_false (pair_left u v)
    have hS0_v : S₀ v = false := initCfg_eq_false (pair_right u v)
    have hS0_Au : ∀ a ∈ Au, ∀ x, comp G u a x = true → S₀ x = true := by
      intro a ha x hx
      have ha_info := mem_nontrivNeighborsEdge.mp ha
      have hxu : x ≠ u := comp_ne_r hx
      have hxv : x ≠ v := fun h => ha_info.2.2 (comp_unique hT ha_info.1 huv hx (h.symm ▸ comp_self huv))
      exact initCfg_eq_true (pair_ne hxu hxv)
    have hS0_Bv : ∀ b ∈ Bv, ∀ x, comp G v b x = true → S₀ x = true := by
      intro b hb x hx
      have hb_info := mem_nontrivNeighborsEdge.mp hb
      have hxv : x ≠ v := comp_ne_r hx
      have hxu : x ≠ u := fun h => hb_info.2.2 (comp_unique hT hb_info.1 (G.symm huv) hx (h.symm ▸ comp_self (G.symm huv)))
      exact initCfg_eq_true (pair_ne hxu hxv)
    have hlu_sub : ∀ l ∈ lu, S₀ l = true := fun l hl =>
      initCfg_eq_true (pair_ne (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm (mem_leafNeighborsEdge.mp hl).2.2)
    have hlv_sub : ∀ l ∈ lv, S₀ l = true := fun l hl =>
      initCfg_eq_true (pair_ne (mem_leafNeighborsEdge.mp hl).2.2 (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm)
    have hu_outB : inComps G v Bv u = false := by
      rw [Bool.eq_false_iff]; intro hin
      obtain ⟨b, hb, hub⟩ := (inComps_iff G v Bv u).mp hin
      exact (mem_nontrivNeighborsEdge.mp hb).2.2 (comp_unique hT (hBv_cs b hb).1 (G.symm huv) hub (comp_self (G.symm huv)))
    have hv_outA : inComps G u Au v = false := by
      rw [Bool.eq_false_iff]; intro hin
      obtain ⟨a, ha, hva⟩ := (inComps_iff G u Au v).mp hin
      exact (mem_nontrivNeighborsEdge.mp ha).2.2 (comp_unique hT (hAu_cs a ha).1 huv hva (comp_self huv))
    have hAu_disj_Bv : ∀ x, inComps G u Au x = true → inComps G v Bv x = false := by
      intro x hx; rw [Bool.eq_false_iff]; intro hy
      obtain ⟨a, ha, hxa⟩ := (inComps_iff G u Au x).mp hx
      obtain ⟨b, hb, hxb⟩ := (inComps_iff G v Bv x).mp hy
      have ha_info := mem_nontrivNeighborsEdge.mp ha
      have hb_info := mem_nontrivNeighborsEdge.mp hb
      exact comp_edge_disjoint hT huv x
        ⟨comp_sub_edge hT huv ha_info.1 ha_info.2.2 hxa,
         comp_sub_edge hT (G.symm huv) hb_info.1 hb_info.2.2 hxb⟩
    have hBv_disj_Au : ∀ x, inComps G v Bv x = true → inComps G u Au x = false := by
      intro x hx; rw [Bool.eq_false_iff]; intro hy; exact Bool.noConfusion ((hAu_disj_Bv x hy).symm.trans hx)
    have hlu_outA : ∀ l ∈ lu, inComps G u Au l = false := by
      intro l hl; rw [Bool.eq_false_iff]; intro hin
      obtain ⟨a, ha, hla⟩ := (inComps_iff G u Au l).mp hin
      have hl_info := mem_leafNeighborsEdge.mp hl
      have hle := comp_unique_neighbor hT (hAu_cs a ha).1 hla hl_info.1
      subst hle; have := (hAu_cs l ha).2; omega
    have hlv_outB : ∀ l ∈ lv, inComps G v Bv l = false := by
      intro l hl; rw [Bool.eq_false_iff]; intro hin
      obtain ⟨b, hb, hlb⟩ := (inComps_iff G v Bv l).mp hin
      have hl_info := mem_leafNeighborsEdge.mp hl
      have hle := comp_unique_neighbor hT (hBv_cs b hb).1 hlb hl_info.1
      subst hle; have := (hBv_cs l hb).2; omega
    have hlu_outB : ∀ l ∈ lu, inComps G v Bv l = false := by
      intro l hl; rw [Bool.eq_false_iff]; intro hin
      obtain ⟨b, hb, hlb⟩ := (inComps_iff G v Bv l).mp hin
      have hl_info := mem_leafNeighborsEdge.mp hl
      have hb_info := mem_nontrivNeighborsEdge.mp hb
      exact comp_edge_disjoint hT huv l
        ⟨comp_walkOn_mem (comp_self (G.symm huv)) (.cons (by simp [huv_ne]) hl_info.1 (.nil (by simp [hl_info.2.2]))),
         comp_sub_edge hT (G.symm huv) hb_info.1 hb_info.2.2 hlb⟩
    have hlv_outA : ∀ l ∈ lv, inComps G u Au l = false := by
      intro l hl; rw [Bool.eq_false_iff]; intro hin
      obtain ⟨a, ha, hla⟩ := (inComps_iff G u Au l).mp hin
      have hl_info := mem_leafNeighborsEdge.mp hl
      have ha_info := mem_nontrivNeighborsEdge.mp ha
      exact comp_edge_disjoint hT huv l
        ⟨comp_sub_edge hT huv ha_info.1 ha_info.2.2 hla,
         comp_walkOn_mem (comp_self huv) (.cons (by simp [huv_ne.symm]) hl_info.1 (.nil (by simp [hl_info.2.2])))⟩
    -- Helper: given S1 (from Au) then S2 (from Bv), call edge_combine_bound
    have hCombineUV : ∀ (S1 S2 : Fin n → Bool) (cu cv : List (CompData G)),
        Reach G S₀ S2 →
        (∀ x, inComps G u Au x = false → S1 x = S₀ x) →
        (∀ x, inComps G v Bv x = false → S2 x = S1 x) →
        (∀ x, inAnyComp cu x = inComps G u Au x) →
        (∀ x, inAnyComp cv x = inComps G v Bv x) →
        CompListValid cu → CompListValid cv →
        (∀ d ∈ cu, ∀ a : Fin d.m, S1 (d.emb.toFun a) = !(d.hole a)) →
        (∀ d ∈ cv, ∀ a : Fin d.m, S2 (d.emb.toFun a) = !(d.hole a)) →
        lu.length + lv.length + sumNat (cu.map (fun d => card d.target)) +
          sumNat (cv.map (fun d => card d.target)) ≤ Fs2 G u v := by
      intro S1 S2 cu cv hr hO1 hO2 hIA hIB hVA hVB hMA hMB
      apply edge_combine_bound hT huv hr cu cv hVA hVB hIA hIB
      · intro d hd a
        have hmem : inComps G u Au (d.emb.toFun a) = true := by
          rw [← hIA]; simp only [inAnyComp, List.any_eq_true]; exact ⟨d, hd, d.emb.inSet_toFun a⟩
        rw [hO2 _ (hAu_disj_Bv _ hmem)]
        exact hMA d hd a
      · exact hMB
      · rw [hO2 u hu_outB, hO1 u (inComps_r_false G u Au), hS0_u]
      · rw [hO2 v (inComps_r_false G v Bv), hO1 v hv_outA, hS0_v]
      · intro l hl; rw [hO2 l (hlu_outB l hl), hO1 l (hlu_outA l hl), hlu_sub l hl]
      · intro l hl; rw [hO2 l (hlv_outB l hl), hO1 l (hlv_outA l hl), hlv_sub l hl]
    have halpha := alpha_le_at_edge hT huv
    by_cases htv_even : Bv.length % 2 = 0
    · -- Case 1: (even, even)
      obtain ⟨S1A, S1B, compsuA, compsuB, hr1A, hr1B, hOut1, hIn1A, hIn1B,
        hVal1A, hVal1B, hMatch1A, hMatch1B, hSum1⟩ :=
        pairEven_sum_bound hT u Au (nodup_nontrivNeighborsEdge G u v) htu_even
          (fun a ha => (hAu_cs a ha).1) (ihPairedList hT ih hAu_cs) S₀ hS0_u hS0_Au
      obtain ⟨S2A, S2B, compsvA, compsvB, hr2A, hr2B, hOut2, hIn2A, hIn2B,
        hVal2A, hVal2B, hMatch2A, hMatch2B, hSum2⟩ :=
        pairEven_two_runs hT v Bv (nodup_nontrivNeighborsEdge G v u) htv_even
          (fun b hb => (hBv_cs b hb).1) (ihPairedList hT ih hBv_cs)
          S1A S1B ((hOut1 v hv_outA).1.trans hS0_v) ((hOut1 v hv_outA).2.trans hS0_v)
          (fun b hb x hx => (hOut1 x (hBv_disj_Au x ((inComps_iff G v Bv x).mpr ⟨b, hb, hx⟩))).1.trans (hS0_Bv b hb x hx))
          (fun b hb x hx => (hOut1 x (hBv_disj_Au x ((inComps_iff G v Bv x).mpr ⟨b, hb, hx⟩))).2.trans (hS0_Bv b hb x hx))
      have hA := hCombineUV S1A S2A compsuA compsvA (hr1A.trans hr2A)
        (fun x hx => (hOut1 x hx).1) (fun x hx => (hOut2 x hx).1) hIn1A hIn2A hVal1A hVal2A hMatch1A hMatch2A
      have hB := hCombineUV S1B S2B compsuB compsvB (hr1B.trans hr2B)
        (fun x hx => (hOut1 x hx).2) (fun x hx => (hOut2 x hx).2) hIn1B hIn2B hVal1B hVal2B hMatch1B hMatch2B
      rw [sumNat_map_add_one] at hSum1 hSum2
      dsimp only [lu, lv, Au, Bv] at *
      by_cases h0 : (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0 <;>
        simp only [h0, ↓reduceIte] at halpha <;> omega
    · -- Case 2: (even, odd)
      have htv_odd : Bv.length % 2 = 1 := by omega
      by_cases htv3 : 3 ≤ Bv.length
      · -- Subcase 2a: Bv.length ≥ 3
        obtain ⟨b₁, b₂, b₃, restB, hBv_eq⟩ := exists_three_of_len_ge_three htv3
        have hndBv : (b₁ :: b₂ :: b₃ :: restB).Nodup := hBv_eq ▸ nodup_nontrivNeighborsEdge G v u
        have hrestB_even : restB.length % 2 = 0 := by
          have : Bv.length = restB.length + 3 := by rw [hBv_eq]; simp
          omega
        have hBv_cs' : ∀ b ∈ b₁ :: b₂ :: b₃ :: restB, G.adj v b ∧ 2 ≤ G.deg b :=
          fun b hb => hBv_cs b (hBv_eq ▸ hb)
        obtain ⟨S1A, S1B, compsuA, compsuB, hr1A, hr1B, hOut1, hIn1A, hIn1B,
          hVal1A, hVal1B, hMatch1A, hMatch1B, hSum1⟩ :=
          pairEven_sum_bound hT u Au (nodup_nontrivNeighborsEdge G u v) htu_even
            (fun a ha => (hAu_cs a ha).1) (ihPairedList hT ih hAu_cs) S₀ hS0_u hS0_Au
        obtain ⟨S2A, S2B, compsvA, compsvB, hr2A, hr2B, hOut2, hIn2A, hIn2B,
          hVal2A, hVal2B, hMatch2A, hMatch2B, hSum2⟩ :=
          apply_G7_two_runs hT ih v hndBv hrestB_even hBv_cs'
            S1A S1B ((hOut1 v hv_outA).1.trans hS0_v) ((hOut1 v hv_outA).2.trans hS0_v)
            (fun b hb x hx => (hOut1 x (hBv_disj_Au x ((inComps_iff G v Bv x).mpr ⟨b, hBv_eq ▸ hb, hx⟩))).1.trans
              (hS0_Bv b (hBv_eq ▸ hb) x hx))
            (fun b hb x hx => (hOut1 x (hBv_disj_Au x ((inComps_iff G v Bv x).mpr ⟨b, hBv_eq ▸ hb, hx⟩))).2.trans
              (hS0_Bv b (hBv_eq ▸ hb) x hx))
        have hIn2A' : ∀ x, inAnyComp compsvA x = inComps G v Bv x := fun x => by rw [hIn2A x, hBv_eq]
        have hIn2B' : ∀ x, inAnyComp compsvB x = inComps G v Bv x := fun x => by rw [hIn2B x, hBv_eq]
        have hOut2A' : ∀ x, inComps G v Bv x = false → S2A x = S1A x := fun x hx =>
          (hOut2 x (hBv_eq ▸ hx)).1
        have hOut2B' : ∀ x, inComps G v Bv x = false → S2B x = S1B x := fun x hx =>
          (hOut2 x (hBv_eq ▸ hx)).2
        have hA := hCombineUV S1A S2A compsuA compsvA (hr1A.trans hr2A)
          (fun x hx => (hOut1 x hx).1) hOut2A' hIn1A hIn2A' hVal1A hVal2A hMatch1A hMatch2A
        have hB := hCombineUV S1B S2B compsuB compsvB (hr1B.trans hr2B)
          (fun x hx => (hOut1 x hx).2) hOut2B' hIn1B hIn2B' hVal1B hVal2B hMatch1B hMatch2B
        rw [sumNat_map_add_one] at hSum1 hSum2
        have hBv_sum : sumNat (Bv.map (fun b => alpha (induceGraph G (comp G v b)))) =
            alpha (induceGraph G (comp G v b₁)) + alpha (induceGraph G (comp G v b₂)) +
            alpha (induceGraph G (comp G v b₃)) +
            sumNat (restB.map (fun b => alpha (induceGraph G (comp G v b)))) := by
          rw [hBv_eq]; simp only [List.map_cons, sumNat_cons]; omega
        have h1le_b1 : 1 ≤ alpha (induceGraph G (comp G v b₁)) := by
          obtain ⟨a, _⟩ := exists_induceEmb_toFun G (comp_self (hBv_cs b₁ (hBv_eq ▸ List.mem_cons_self)).1)
          have hIa : IsIndep (induceGraph G (comp G v b₁)) (singleton a) := by
            intro x y hxy ⟨hx, hy⟩
            simp only [singleton, decide_eq_true_eq] at hx hy; subst hx hy
            exact (induceGraph G _).loopless _ hxy
          have hc : card (singleton a) = 1 := countP_singleton_eq_one a
          rw [← hc]; exact le_alpha_of_indep hIa
        dsimp only [lu, lv, Au, Bv] at *
        by_cases h0 : (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0 <;>
          simp only [h0, ↓reduceIte] at halpha <;> omega
      · -- Subcase 2b / 2c: Bv.length = 1
        have htv1 : Bv.length = 1 := by omega
        obtain ⟨b₁, hBv_eq⟩ := exists_eq_singleton_of_len_one htv1
        have hb1_info := hBv_cs b₁ (hBv_eq ▸ List.mem_cons_self)
        have hvb1 : G.adj v b₁ := hb1_info.1
        have hb1_deg : 2 ≤ G.deg b₁ := hb1_info.2
        have hb1_ne_u : b₁ ≠ u := (mem_nontrivNeighborsEdge.mp (hBv_eq ▸ List.mem_cons_self)).2.2
        by_cases hsv0 : lv.length = 0
        · -- Subcase 2b: t_v = 1, s_v = 0
          have hlv_nil : lv = [] := List.eq_nil_of_length_eq_zero hsv0
          have hBv_nil_eq : Bv = [b₁] := hBv_eq
          have halpha_2b := alpha_edge_deg2_le hT huv hvb1 hb1_deg hlv_nil hBv_nil_eq
          let ly := leafNeighborsEdge G b₁ v
          let Dk := nontrivNeighborsEdge G b₁ v
          have hDk_cs : ∀ d ∈ Dk, G.adj b₁ d ∧ 2 ≤ G.deg d := fun d hd =>
            ⟨(mem_nontrivNeighborsEdge.mp hd).1, (mem_nontrivNeighborsEdge.mp hd).2.1⟩
          have hS0_b1 : S₀ b₁ = true := hS0_Bv b₁ (hBv_eq ▸ List.mem_cons_self) b₁ (comp_self hvb1)
          have hS0_ly : ∀ y ∈ ly, S₀ y = true := fun y hy =>
            hS0_Bv b₁ (hBv_eq ▸ List.mem_cons_self) y
              (comp_walkOn_mem (comp_self hvb1) (.cons (decide_eq_true (G.ne_of_adj hvb1).symm) (mem_leafNeighborsEdge.mp hy).1
                (.nil (decide_eq_true (mem_leafNeighborsEdge.mp hy).2.2))))
          have hS0_Dk : ∀ d ∈ Dk, ∀ x, comp G b₁ d x = true → S₀ x = true := by
            intro d hd x hx
            have hd_info := mem_nontrivNeighborsEdge.mp hd
            exact hS0_Bv b₁ (hBv_eq ▸ List.mem_cons_self) x
              (comp_sub_edge hT (G.symm hvb1) hd_info.1 hd_info.2.2 hx)
          have hDk_disj_Au : ∀ d ∈ Dk, ∀ x, comp G b₁ d x = true → inComps G u Au x = false := by
            intro d hd x hx
            have hd_info := mem_nontrivNeighborsEdge.mp hd
            have hx_Bv : comp G v b₁ x = true := comp_sub_edge hT (G.symm hvb1) hd_info.1 hd_info.2.2 hx
            exact hBv_disj_Au x ((inComps_iff G v Bv x).mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, hx_Bv⟩)
          have hly_outA : ∀ y ∈ ly, inComps G u Au y = false := by
            intro y hy
            have hy_Bv : comp G v b₁ y = true :=
              comp_walkOn_mem (comp_self hvb1) (.cons (decide_eq_true (G.ne_of_adj hvb1).symm) (mem_leafNeighborsEdge.mp hy).1
                (.nil (decide_eq_true (mem_leafNeighborsEdge.mp hy).2.2)))
            exact hBv_disj_Au y ((inComps_iff G v Bv y).mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, hy_Bv⟩)
          have hly_outDk : ∀ y ∈ ly, inComps G b₁ Dk y = false := by
            intro y hy; rw [Bool.eq_false_iff]; intro hin
            obtain ⟨d, hd, hyd⟩ := (inComps_iff G b₁ Dk y).mp hin
            have hy_info := mem_leafNeighborsEdge.mp hy
            have hle := comp_unique_neighbor hT (hDk_cs d hd).1 hyd hy_info.1
            subst hle; have := (hDk_cs y hd).2; omega
          have hly_disj_lu : ∀ x, x ∈ lu → x ∈ ly → False := by
            intro x hxu hxy
            have hxTu : comp G v u x = true :=
              comp_walkOn_mem (comp_self (G.symm huv))
                (.cons (decide_eq_true huv_ne) (mem_leafNeighborsEdge.mp hxu).1 (.nil (decide_eq_true (mem_leafNeighborsEdge.mp hxu).2.2)))
            have hxTv : comp G u v x = true :=
              comp_sub_edge hT (G.symm huv) hvb1 hb1_ne_u
                (comp_walkOn_mem (comp_self hvb1)
                  (.cons (decide_eq_true (G.ne_of_adj hvb1).symm) (mem_leafNeighborsEdge.mp hxy).1 (.nil (decide_eq_true (mem_leafNeighborsEdge.mp hxy).2.2))))
            exact comp_edge_disjoint hT huv x ⟨hxTu, hxTv⟩
          have hv_not_lu : v ∉ lu := fun h => (mem_leafNeighborsEdge.mp h).2.2 rfl
          have hv_not_ly : v ∉ ly := fun h => (mem_leafNeighborsEdge.mp h).2.2 rfl
          have hv_outDk : inComps G b₁ Dk v = false := by
            rw [Bool.eq_false_iff]; intro hin
            obtain ⟨d, hd, hvd⟩ := (inComps_iff G b₁ Dk v).mp hin
            exact (mem_nontrivNeighborsEdge.mp hd).2.2
              (comp_unique hT (hDk_cs d hd).1 (G.symm hvb1) hvd (comp_self (G.symm hvb1)))
          have hDk_pos : 1 ≤ ly.length + Dk.length := leafNeighborsEdge_add_nontriv_pos (G.symm hvb1) hb1_deg
          by_cases ht1_zero : Dk.length = 0
          · -- t₁ = 0 (s₁ ≥ 1)
            have hs1_pos : 1 ≤ ly.length := by omega
            have hDk_nil : Dk = [] := List.eq_nil_of_length_eq_zero ht1_zero
            have hly_ne : ly ≠ [] := by intro h; rw [h] at hs1_pos; simp at hs1_pos
            obtain ⟨y₁, ly', hly_eq⟩ := List.exists_cons_of_ne_nil hly_ne
            have hnd_ly : (y₁ :: ly').Nodup := hly_eq ▸ nodup_leafNeighborsEdge G b₁ v
            have hy1_not_ly' : y₁ ∉ ly' := (List.nodup_cons.mp hnd_ly).1
            have hnd_ly' : ly'.Nodup := (List.nodup_cons.mp hnd_ly).2
            have hy1_mem : y₁ ∈ ly := hly_eq ▸ List.mem_cons_self
            have hy1_info := mem_leafNeighborsEdge.mp hy1_mem
            have hy1_ne_u : y₁ ≠ u := fun h => by have := hS0_ly y₁ hy1_mem; rw [h, hS0_u] at this; exact Bool.noConfusion this
            have hy1_ne_v : y₁ ≠ v := hy1_info.2.2
            have hy1_ne_b1 : y₁ ≠ b₁ := (G.ne_of_adj hy1_info.1).symm
            -- First pair Au at u
            obtain ⟨S1A, S1B, compsuA, compsuB, hr1A, hr1B, hOut1, hIn1A, hIn1B,
              hVal1A, hVal1B, hMatch1A, hMatch1B, hSum1⟩ :=
              pairEven_sum_bound hT u Au (nodup_nontrivNeighborsEdge G u v) htu_even
                (fun a ha => (hAu_cs a ha).1) (ihPairedList hT ih hAu_cs) S₀ hS0_u hS0_Au
            have hy1_outA : inComps G u Au y₁ = false := hly_outA y₁ hy1_mem
            -- Jump y₁ → b₁ → v in both S1A and S1B
            let S2A := moveCfg S1A y₁ b₁ v
            let S2B := moveCfg S1B y₁ b₁ v
            have hr2A : Reach G S1A S2A :=
              (Reach.refl S1A).move y₁ b₁ v (G.symm hy1_info.1) (G.symm hvb1)
                ((hOut1 y₁ hy1_outA).1.trans (hS0_ly y₁ hy1_mem))
                ((hOut1 b₁ (hBv_disj_Au b₁ ((inComps_iff G v Bv b₁).mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, comp_self hvb1⟩))).1.trans hS0_b1)
                ((hOut1 v hv_outA).1.trans hS0_v)
            have hr2B : Reach G S1B S2B :=
              (Reach.refl S1B).move y₁ b₁ v (G.symm hy1_info.1) (G.symm hvb1)
                ((hOut1 y₁ hy1_outA).2.trans (hS0_ly y₁ hy1_mem))
                ((hOut1 b₁ (hBv_disj_Au b₁ ((inComps_iff G v Bv b₁).mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, comp_self hvb1⟩))).2.trans hS0_b1)
                ((hOut1 v hv_outA).2.trans hS0_v)
            have hnd_pegs : (v :: (lu ++ ly')).Nodup := by
              refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨nodup_leafNeighborsEdge G u v, hnd_ly',
                fun x hxu y hxy heq => hly_disj_lu x hxu (heq ▸ (hly_eq ▸ List.mem_cons_of_mem _ hxy))⟩⟩
              simp only [List.mem_append]; rintro (h | h)
              · exact hv_not_lu h
              · exact hv_not_ly (hly_eq ▸ List.mem_cons_of_mem _ h)
            have hRun : ∀ (S1 : Fin n → Bool) (cu : List (CompData G)),
                Reach G S₀ S1 →
                (∀ x, inComps G u Au x = false → S1 x = S₀ x) →
                (∀ x, inAnyComp cu x = inComps G u Au x) →
                CompListValid cu →
                (∀ d ∈ cu, ∀ a : Fin d.m, S1 (d.emb.toFun a) = !(d.hole a)) →
                Reach G S1 (moveCfg S1 y₁ b₁ v) →
                (v :: (lu ++ ly')).length + sumNat (cu.map (fun d => card d.target)) ≤ Fs2 G u v := by
              intro S1 cu hr1 hO1 hIn1 hVal1 hM1 hr2
              let S2 := moveCfg S1 y₁ b₁ v
              have hS2_u : S2 u = false := by
                have hu1 : u ≠ y₁ := hy1_ne_u.symm
                have hu2 : u ≠ b₁ := hb1_ne_u.symm
                dsimp [S2]; rw [moveCfg_other S1 hu1 hu2 huv_ne, hO1 u (inComps_r_false G u Au), hS0_u]
              have hS2_b1 : S2 b₁ = false := moveCfg_y S1 hy1_ne_b1
              have hM2 : ∀ d ∈ cu, ∀ a : Fin d.m, S2 (d.emb.toFun a) = !(d.hole a) := by
                intro d hd a
                have hmem : inComps G u Au (d.emb.toFun a) = true := by
                  rw [← hIn1]; simp only [inAnyComp, List.any_eq_true]; exact ⟨d, hd, d.emb.inSet_toFun a⟩
                have hne1 : d.emb.toFun a ≠ y₁ := fun h => by rw [h, hy1_outA] at hmem; exact Bool.noConfusion hmem
                have hne2 : d.emb.toFun a ≠ b₁ := fun h => by
                  have hb1_outA : inComps G u Au b₁ = false :=
                    hBv_disj_Au b₁ ((inComps_iff G v Bv b₁).mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, comp_self hvb1⟩)
                  rw [h, hb1_outA] at hmem; exact Bool.noConfusion hmem
                have hne3 : d.emb.toFun a ≠ v := fun h => by rw [h, hv_outA] at hmem; exact Bool.noConfusion hmem
                dsimp [S2]; rw [moveCfg_other S1 hne1 hne2 hne3]; exact hM1 d hd a
              have hpegs2 : ∀ p ∈ v :: (lu ++ ly'), inAnyComp (cu ++ []) p = false ∧ S2 p = true := by
                intro p hp
                simp only [List.mem_cons, List.mem_append] at hp
                rcases hp with rfl | hplu | hply
                · refine ⟨?_, moveCfg_z S1 hy1_ne_v (G.ne_of_adj hvb1).symm⟩
                  rw [inAnyComp_append, hIn1, hv_outA]; rfl
                · have hp_ne1 : p ≠ y₁ := fun h => hly_disj_lu p hplu (h ▸ hy1_mem)
                  have hp_ne2 : p ≠ b₁ := fun h => by
                    have := hlu_outB p hplu
                    rw [h] at this
                    have hb1_inB : inComps G v Bv b₁ = true :=
                      (inComps_iff G v Bv b₁).mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, comp_self hvb1⟩
                    rw [hb1_inB] at this; exact Bool.noConfusion this
                  have hp_ne3 : p ≠ v := fun h => hv_not_lu (h ▸ hplu)
                  refine ⟨?_, ?_⟩
                  · rw [inAnyComp_append, hIn1, hlu_outA p hplu]; rfl
                  · dsimp [S2]; rw [moveCfg_other S1 hp_ne1 hp_ne2 hp_ne3, hO1 p (hlu_outA p hplu), hlu_sub p hplu]
                · have hply_ly : p ∈ ly := hly_eq ▸ List.mem_cons_of_mem _ hply
                  have hp_ne1 : p ≠ y₁ := fun h => hy1_not_ly' (h ▸ hply)
                  have hp_ne2 : p ≠ b₁ := (G.ne_of_adj (mem_leafNeighborsEdge.mp hply_ly).1).symm
                  have hp_ne3 : p ≠ v := (mem_leafNeighborsEdge.mp hply_ly).2.2
                  refine ⟨?_, ?_⟩
                  · rw [inAnyComp_append, hIn1, hly_outA p hply_ly]; rfl
                  · dsimp [S2]; rw [moveCfg_other S1 hp_ne1 hp_ne2 hp_ne3, hO1 p (hly_outA p hply_ly), hS0_ly p hply_ly]
              have hle := deg2_combine_bound hT huv hvb1 hlv_nil hBv_nil_eq (hr1.trans hr2) cu [] hVal1
                CompListValid.nil hIn1 (fun x => by simp [Dk, hDk_nil]) hM2 (fun _ h => by simp at h)
                hS2_u hS2_b1 (v :: (lu ++ ly')) hnd_pegs hpegs2
              simp only [List.map_nil, sumNat_nil, Nat.add_zero] at hle
              exact hle
            have hA := hRun S1A compsuA hr1A (fun x hx => (hOut1 x hx).1) hIn1A hVal1A hMatch1A hr2A
            have hB := hRun S1B compsuB hr1B (fun x hx => (hOut1 x hx).2) hIn1B hVal1B hMatch1B hr2B
            rw [sumNat_map_add_one] at hSum1
            have hlen_pegs : (v :: (lu ++ ly')).length = lu.length + ly.length := by
              have hly_len : ly.length = ly'.length + 1 := by rw [hly_eq]; simp
              simp only [List.length_cons, List.length_append]; omega
            rw [hlen_pegs] at hA hB
            dsimp only [lu, ly, Au, Dk] at *
            simp only [hDk_nil, List.length_nil, ↓reduceIte, List.map_nil, sumNat_nil, Nat.add_zero] at halpha_2b
            omega
          · -- 1 ≤ Dk.length
            by_cases ht1_even : Dk.length % 2 = 0
            · -- t₁ ≥ 2 even: G2 on (v, b₁; d₁, d₂) + pair restD, and pair Au at u
              have ht1_2 : 2 ≤ Dk.length := by omega
              obtain ⟨d₁, d₂, restD, hDk_eq⟩ := exists_two_of_len_ge_two ht1_2
              have hnd_Dk : (d₁ :: d₂ :: restD).Nodup := hDk_eq ▸ nodup_nontrivNeighborsEdge G b₁ v
              have hrestD_even : restD.length % 2 = 0 := by
                have : Dk.length = restD.length + 2 := by rw [hDk_eq]; simp
                omega
              have hDk_cs' : ∀ d ∈ d₁ :: d₂ :: restD, G.adj b₁ d ∧ 2 ≤ G.deg d := fun d hd =>
                hDk_cs d (hDk_eq ▸ hd)
              obtain ⟨S1A, S1B, compsuA, compsuB, hr1A, hr1B, hOut1, hIn1A, hIn1B,
                hVal1A, hVal1B, hMatch1A, hMatch1B, hSum1⟩ :=
                pairEven_sum_bound hT u Au (nodup_nontrivNeighborsEdge G u v) htu_even
                  (fun a ha => (hAu_cs a ha).1) (ihPairedList hT ih hAu_cs) S₀ hS0_u hS0_Au
              have hRun : ∀ (S1 : Fin n → Bool) (cu : List (CompData G)),
                  Reach G S₀ S1 →
                  (∀ x, inComps G u Au x = false → S1 x = S₀ x) →
                  (∀ x, inAnyComp cu x = inComps G u Au x) →
                  CompListValid cu →
                  (∀ d ∈ cu, ∀ a : Fin d.m, S1 (d.emb.toFun a) = !(d.hole a)) →
                  2 * (lu.length + ly.length) + 2 * sumNat (cu.map (fun d => card d.target)) +
                    sumNat (Dk.map (fun d => alpha (induceGraph G (comp G b₁ d)) + 1)) ≤ 2 * Fs2 G u v := by
                intro S1 cu hr1 hO1 hIn1 hVal1 hM1
                have hS1_v : S1 v = false := (hO1 v hv_outA).trans hS0_v
                have hS1_b1 : S1 b₁ = true :=
                  (hO1 b₁ (hBv_disj_Au b₁ ((inComps_iff G v Bv b₁).mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, comp_self hvb1⟩))).trans hS0_b1
                have hS1_Dk : ∀ d ∈ d₁ :: d₂ :: restD, ∀ x, comp G b₁ d x = true → S1 x = true := by
                  intro d hd x hx
                  have hd_mem : d ∈ Dk := hDk_eq ▸ hd
                  exact (hO1 x (hDk_disj_Au d hd_mem x hx)).trans (hS0_Dk d hd_mem x hx)
                obtain ⟨SA, SB, compsDA, compsDB, hrDA, hrDB, hSA_b1, hSB_b1, hOutD, hInDA, hInDB,
                  hValDA, hValDB, hMDA, hMDB, hSumD⟩ :=
                  apply_G2_even_tail hT ih hvb1 hnd_Dk hrestD_even hDk_cs' S1 hS1_v hS1_b1 hS1_Dk
                have hRun2 : ∀ (S2 : Fin n → Bool) (cD : List (CompData G)),
                    Reach G S1 S2 → S2 b₁ = false →
                    (∀ x, x ≠ b₁ → inComps G b₁ (d₁ :: d₂ :: restD) x = false → S2 x = S1 x) →
                    (∀ x, inAnyComp cD x = inComps G b₁ (d₁ :: d₂ :: restD) x) →
                    CompListValid cD →
                    (∀ d ∈ cD, ∀ a : Fin d.m, S2 (d.emb.toFun a) = !(d.hole a)) →
                    (lu ++ ly).length + sumNat (cu.map (fun d => card d.target)) +
                      sumNat (cD.map (fun d => card d.target)) ≤ Fs2 G u v := by
                  intro S2 cD hr2 hS2_b1 hOD hInD hValD hMD
                  have hS2_u : S2 u = false := by
                    have hu_outD : inComps G b₁ (d₁ :: d₂ :: restD) u = false := by
                      rw [← hDk_eq, Bool.eq_false_iff]; intro hin
                      obtain ⟨d, hd, hud⟩ := (inComps_iff G b₁ Dk u).mp hin
                      have := hS0_Dk d hd u hud; rw [hS0_u] at this; exact Bool.noConfusion this
                    rw [hOD u hb1_ne_u.symm hu_outD, hO1 u (inComps_r_false G u Au), hS0_u]
                  have hMA' : ∀ d ∈ cu, ∀ a : Fin d.m, S2 (d.emb.toFun a) = !(d.hole a) := by
                    intro d hd a
                    have hmem : inComps G u Au (d.emb.toFun a) = true := by
                      rw [← hIn1]; simp only [inAnyComp, List.any_eq_true]; exact ⟨d, hd, d.emb.inSet_toFun a⟩
                    have hne_b1 : d.emb.toFun a ≠ b₁ := fun h => by
                      have hb1_outA : inComps G u Au b₁ = false :=
                        hBv_disj_Au b₁ ((inComps_iff G v Bv b₁).mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, comp_self hvb1⟩)
                      rw [h, hb1_outA] at hmem; exact Bool.noConfusion hmem
                    have houtD : inComps G b₁ (d₁ :: d₂ :: restD) (d.emb.toFun a) = false := by
                      rw [← hDk_eq, Bool.eq_false_iff]; intro hin
                      obtain ⟨dk, hdk, hxdk⟩ := (inComps_iff G b₁ Dk (d.emb.toFun a)).mp hin
                      rw [hDk_disj_Au dk hdk _ hxdk] at hmem; exact Bool.noConfusion hmem
                    rw [hOD _ hne_b1 houtD]; exact hM1 d hd a
                  have hInD' : ∀ x, inAnyComp cD x = inComps G b₁ Dk x := fun x => by rw [hInD x, hDk_eq]
                  have hnd_pegs : (lu ++ ly).Nodup := List.nodup_append.mpr
                    ⟨nodup_leafNeighborsEdge G u v, nodup_leafNeighborsEdge G b₁ v, fun x hxu y hxy heq => hly_disj_lu x hxu (heq ▸ hxy)⟩
                  have hpegs : ∀ p ∈ lu ++ ly, inAnyComp (cu ++ cD) p = false ∧ S2 p = true := by
                    intro p hp
                    rcases List.mem_append.mp hp with hpu | hpy
                    · have hp_ne_b1 : p ≠ b₁ := fun h => by
                        have := hlu_outB p hpu; rw [h] at this
                        have hin : inComps G v Bv b₁ = true :=
                          (inComps_iff G v Bv b₁).mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, comp_self hvb1⟩
                        rw [hin] at this; exact Bool.noConfusion this
                      have hp_outD : inComps G b₁ Dk p = false := by
                        rw [Bool.eq_false_iff]; intro hin
                        obtain ⟨d, hd, hpd⟩ := (inComps_iff G b₁ Dk p).mp hin
                        have hp_Bv : comp G v b₁ p = true :=
                          comp_sub_edge hT (G.symm hvb1) (hDk_cs d hd).1 (mem_nontrivNeighborsEdge.mp hd).2.2 hpd
                        have := hlu_outB p hpu
                        have hin' : inComps G v Bv p = true :=
                          (inComps_iff G v Bv p).mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, hp_Bv⟩
                        rw [hin'] at this; exact Bool.noConfusion this
                      refine ⟨?_, ?_⟩
                      · rw [inAnyComp_append, hIn1, hInD', hlu_outA p hpu, hp_outD]; rfl
                      · rw [hOD p hp_ne_b1 (hDk_eq ▸ hp_outD), hO1 p (hlu_outA p hpu), hlu_sub p hpu]
                    · have hp_ne_b1 : p ≠ b₁ := (G.ne_of_adj (mem_leafNeighborsEdge.mp hpy).1).symm
                      refine ⟨?_, ?_⟩
                      · rw [inAnyComp_append, hIn1, hInD', hly_outA p hpy, hly_outDk p hpy]; rfl
                      · rw [hOD p hp_ne_b1 (hDk_eq ▸ hly_outDk p hpy), hO1 p (hly_outA p hpy), hS0_ly p hpy]
                  exact deg2_combine_bound hT huv hvb1 hlv_nil hBv_nil_eq (hr1.trans hr2) cu cD hVal1 hValD
                    hIn1 hInD' hMA' hMD hS2_u hS2_b1 (lu ++ ly) hnd_pegs hpegs
                have hA := hRun2 SA compsDA hrDA hSA_b1 (fun x hx hxd => (hOutD x hx hxd).1) hInDA hValDA hMDA
                have hB := hRun2 SB compsDB hrDB hSB_b1 (fun x hx hxd => (hOutD x hx hxd).2) hInDB hValDB hMDB
                rw [← hDk_eq] at hSumD
                simp only [List.length_append] at hA hB
                omega
              have hA := hRun S1A compsuA hr1A (fun x hx => (hOut1 x hx).1) hIn1A hVal1A hMatch1A
              have hB := hRun S1B compsuB hr1B (fun x hx => (hOut1 x hx).2) hIn1B hVal1B hMatch1B
              rw [sumNat_map_add_one] at hSum1
              rw [sumNat_map_add_one] at hA hB
              have h2le : 2 ≤ Dk.length := ht1_2
              have hDk0 : Dk.length ≠ 0 := ht1_zero
              dsimp only [lu, ly, Au, Dk] at *
              simp only [hDk0, ↓reduceIte] at halpha_2b
              omega
            · -- t₁ ≥ 1 odd: jump d₁ → b₁ → v and pair restD via apply_jump_even_tail
              have ht1_odd : Dk.length % 2 = 1 := by omega
              have hDk_ne : Dk ≠ [] := by intro h; rw [h] at ht1_zero; simp at ht1_zero
              obtain ⟨d₁, restD, hDk_eq⟩ := List.exists_cons_of_ne_nil hDk_ne
              have hnd_Dk : (d₁ :: restD).Nodup := hDk_eq ▸ nodup_nontrivNeighborsEdge G b₁ v
              have hrestD_even : restD.length % 2 = 0 := by
                have : Dk.length = restD.length + 1 := by rw [hDk_eq]; simp
                omega
              have hDk_cs' : ∀ d ∈ d₁ :: restD, G.adj b₁ d ∧ 2 ≤ G.deg d := fun d hd =>
                hDk_cs d (hDk_eq ▸ hd)
              obtain ⟨S1A, S1B, compsuA, compsuB, hr1A, hr1B, hOut1, hIn1A, hIn1B,
                hVal1A, hVal1B, hMatch1A, hMatch1B, hSum1⟩ :=
                pairEven_sum_bound hT u Au (nodup_nontrivNeighborsEdge G u v) htu_even
                  (fun a ha => (hAu_cs a ha).1) (ihPairedList hT ih hAu_cs) S₀ hS0_u hS0_Au
              have hRun : ∀ (S1 : Fin n → Bool) (cu : List (CompData G)),
                  Reach G S₀ S1 →
                  (∀ x, inComps G u Au x = false → S1 x = S₀ x) →
                  (∀ x, inAnyComp cu x = inComps G u Au x) →
                  CompListValid cu →
                  (∀ d ∈ cu, ∀ a : Fin d.m, S1 (d.emb.toFun a) = !(d.hole a)) →
                  2 * (1 + lu.length + ly.length) + 2 * sumNat (cu.map (fun d => card d.target)) +
                    ((alpha (induceGraph G (comp G b₁ d₁)) - 1) +
                      sumNat (restD.map (fun d => alpha (induceGraph G (comp G b₁ d)) + 1))) ≤ 2 * Fs2 G u v := by
                intro S1 cu hr1 hO1 hIn1 hVal1 hM1
                have hS1_v : S1 v = false := (hO1 v hv_outA).trans hS0_v
                have hS1_b1 : S1 b₁ = true :=
                  (hO1 b₁ (hBv_disj_Au b₁ ((inComps_iff G v Bv b₁).mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, comp_self hvb1⟩))).trans hS0_b1
                have hS1_Dk : ∀ d ∈ d₁ :: restD, ∀ x, comp G b₁ d x = true → S1 x = true := by
                  intro d hd x hx
                  have hd_mem : d ∈ Dk := hDk_eq ▸ hd
                  exact (hO1 x (hDk_disj_Au d hd_mem x hx)).trans (hS0_Dk d hd_mem x hx)
                obtain ⟨SA, SB, compsDA, compsDB, hrDA, hrDB, hSA_v, hSB_v, hSA_b1, hSB_b1,
                  hOutD, hInDA, hInDB, hValDA, hValDB, hMDA, hMDB, hSumD⟩ :=
                  apply_jump_even_tail hT ih hvb1 hnd_Dk hrestD_even hDk_cs' S1 hS1_v hS1_b1 hS1_Dk
                have hRun2 : ∀ (S2 : Fin n → Bool) (cD : List (CompData G)),
                    Reach G S1 S2 → S2 v = true → S2 b₁ = false →
                    (∀ x, x ≠ v → x ≠ b₁ → inComps G b₁ (d₁ :: restD) x = false → S2 x = S1 x) →
                    (∀ x, inAnyComp cD x = inComps G b₁ (d₁ :: restD) x) →
                    CompListValid cD →
                    (∀ d ∈ cD, ∀ a : Fin d.m, S2 (d.emb.toFun a) = !(d.hole a)) →
                    (v :: (lu ++ ly)).length + sumNat (cu.map (fun d => card d.target)) +
                      sumNat (cD.map (fun d => card d.target)) ≤ Fs2 G u v := by
                  intro S2 cD hr2 hS2_v hS2_b1 hOD hInD hValD hMD
                  have hS2_u : S2 u = false := by
                    have hu_outD : inComps G b₁ (d₁ :: restD) u = false := by
                      rw [← hDk_eq, Bool.eq_false_iff]; intro hin
                      obtain ⟨d, hd, hud⟩ := (inComps_iff G b₁ Dk u).mp hin
                      have := hS0_Dk d hd u hud; rw [hS0_u] at this; exact Bool.noConfusion this
                    rw [hOD u huv_ne hb1_ne_u.symm hu_outD, hO1 u (inComps_r_false G u Au), hS0_u]
                  have hMA' : ∀ d ∈ cu, ∀ a : Fin d.m, S2 (d.emb.toFun a) = !(d.hole a) := by
                    intro d hd a
                    have hmem : inComps G u Au (d.emb.toFun a) = true := by
                      rw [← hIn1]; simp only [inAnyComp, List.any_eq_true]; exact ⟨d, hd, d.emb.inSet_toFun a⟩
                    have hne_v : d.emb.toFun a ≠ v := fun h => by rw [h, hv_outA] at hmem; exact Bool.noConfusion hmem
                    have hne_b1 : d.emb.toFun a ≠ b₁ := fun h => by
                      have hb1_outA : inComps G u Au b₁ = false :=
                        hBv_disj_Au b₁ ((inComps_iff G v Bv b₁).mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, comp_self hvb1⟩)
                      rw [h, hb1_outA] at hmem; exact Bool.noConfusion hmem
                    have houtD : inComps G b₁ (d₁ :: restD) (d.emb.toFun a) = false := by
                      rw [← hDk_eq, Bool.eq_false_iff]; intro hin
                      obtain ⟨dk, hdk, hxdk⟩ := (inComps_iff G b₁ Dk (d.emb.toFun a)).mp hin
                      rw [hDk_disj_Au dk hdk _ hxdk] at hmem; exact Bool.noConfusion hmem
                    rw [hOD _ hne_v hne_b1 houtD]; exact hM1 d hd a
                  have hInD' : ∀ x, inAnyComp cD x = inComps G b₁ Dk x := fun x => by rw [hInD x, hDk_eq]
                  have hnd_pegs : (v :: (lu ++ ly)).Nodup := by
                    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr
                      ⟨nodup_leafNeighborsEdge G u v, nodup_leafNeighborsEdge G b₁ v,
                        fun x hxu y hxy heq => hly_disj_lu x hxu (heq ▸ hxy)⟩⟩
                    simp only [List.mem_append]; rintro (h | h)
                    · exact hv_not_lu h
                    · exact hv_not_ly h
                  have hpegs : ∀ p ∈ v :: (lu ++ ly), inAnyComp (cu ++ cD) p = false ∧ S2 p = true := by
                    intro p hp
                    simp only [List.mem_cons, List.mem_append] at hp
                    rcases hp with rfl | hpu | hpy
                    · refine ⟨?_, hS2_v⟩
                      rw [inAnyComp_append, hIn1, hInD', hv_outA, hv_outDk]; rfl
                    · have hp_ne_v : p ≠ v := fun h => hv_not_lu (h ▸ hpu)
                      have hp_ne_b1 : p ≠ b₁ := fun h => by
                        have := hlu_outB p hpu; rw [h] at this
                        have hin : inComps G v Bv b₁ = true :=
                          (inComps_iff G v Bv b₁).mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, comp_self hvb1⟩
                        rw [hin] at this; exact Bool.noConfusion this
                      have hp_outD : inComps G b₁ Dk p = false := by
                        rw [Bool.eq_false_iff]; intro hin
                        obtain ⟨d, hd, hpd⟩ := (inComps_iff G b₁ Dk p).mp hin
                        have hp_Bv : comp G v b₁ p = true :=
                          comp_sub_edge hT (G.symm hvb1) (hDk_cs d hd).1 (mem_nontrivNeighborsEdge.mp hd).2.2 hpd
                        have := hlu_outB p hpu
                        have hin' : inComps G v Bv p = true :=
                          (inComps_iff G v Bv p).mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, hp_Bv⟩
                        rw [hin'] at this; exact Bool.noConfusion this
                      refine ⟨?_, ?_⟩
                      · rw [inAnyComp_append, hIn1, hInD', hlu_outA p hpu, hp_outD]; rfl
                      · rw [hOD p hp_ne_v hp_ne_b1 (hDk_eq ▸ hp_outD), hO1 p (hlu_outA p hpu), hlu_sub p hpu]
                    · have hp_ne_v : p ≠ v := (mem_leafNeighborsEdge.mp hpy).2.2
                      have hp_ne_b1 : p ≠ b₁ := (G.ne_of_adj (mem_leafNeighborsEdge.mp hpy).1).symm
                      refine ⟨?_, ?_⟩
                      · rw [inAnyComp_append, hIn1, hInD', hly_outA p hpy, hly_outDk p hpy]; rfl
                      · rw [hOD p hp_ne_v hp_ne_b1 (hDk_eq ▸ hly_outDk p hpy), hO1 p (hly_outA p hpy), hS0_ly p hpy]
                  exact deg2_combine_bound hT huv hvb1 hlv_nil hBv_nil_eq (hr1.trans hr2) cu cD hVal1 hValD
                    hIn1 hInD' hMA' hMD hS2_u hS2_b1 (v :: (lu ++ ly)) hnd_pegs hpegs
                have hA := hRun2 SA compsDA hrDA hSA_v hSA_b1 (fun x hxv hxb1 hx => (hOutD x hxv hxb1 hx).1) hInDA hValDA hMDA
                have hB := hRun2 SB compsDB hrDB hSB_v hSB_b1 (fun x hxv hxb1 hx => (hOutD x hxv hxb1 hx).2) hInDB hValDB hMDB
                simp only [List.length_cons, List.length_append] at hA hB
                omega
              have hA := hRun S1A compsuA hr1A (fun x hx => (hOut1 x hx).1) hIn1A hVal1A hMatch1A
              have hB := hRun S1B compsuB hr1B (fun x hx => (hOut1 x hx).2) hIn1B hVal1B hMatch1B
              rw [sumNat_map_add_one] at hSum1
              rw [sumNat_map_add_one] at hA hB
              have hDk_sum : sumNat (Dk.map (fun d => alpha (induceGraph G (comp G b₁ d)))) =
                  alpha (induceGraph G (comp G b₁ d₁)) + sumNat (restD.map (fun d => alpha (induceGraph G (comp G b₁ d)))) := by
                rw [hDk_eq, List.map_cons, sumNat_cons]
              have h1le_d1 : 1 ≤ alpha (induceGraph G (comp G b₁ d₁)) := by
                obtain ⟨a, _⟩ := exists_induceEmb_toFun G (comp_self (hDk_cs d₁ (hDk_eq ▸ List.mem_cons_self)).1)
                have hIa : IsIndep (induceGraph G (comp G b₁ d₁)) (singleton a) := by
                  intro x y hxy ⟨hx, hy⟩; simp only [singleton, decide_eq_true_eq] at hx hy; subst hx hy; exact (induceGraph G _).loopless _ hxy
                have hc : card (singleton a) = 1 := countP_singleton_eq_one a
                rw [← hc]; exact le_alpha_of_indep hIa
              have hDk0 : Dk.length ≠ 0 := ht1_zero
              dsimp only [lu, ly, Au, Dk] at *
              simp only [hDk0, ↓reduceIte] at halpha_2b
              omega
        · -- Subcase 2c: t_v = 1, 1 ≤ lv.length
          have hsv_pos : 1 ≤ lv.length := by omega
          have hlv_ne : lv ≠ [] := by intro h; rw [h] at hsv_pos; simp at hsv_pos
          obtain ⟨l₁, lv', hlv_eq⟩ := List.exists_cons_of_ne_nil hlv_ne
          have hnd_lv : (l₁ :: lv').Nodup := hlv_eq ▸ nodup_leafNeighborsEdge G v u
          have hl1_not_lv' : l₁ ∉ lv' := (List.nodup_cons.mp hnd_lv).1
          have hnd_lv' : lv'.Nodup := (List.nodup_cons.mp hnd_lv).2
          have hl1_mem : l₁ ∈ lv := hlv_eq ▸ List.mem_cons_self
          have hl1_info := mem_leafNeighborsEdge.mp hl1_mem
          have hl1_ne_u : l₁ ≠ u := hl1_info.2.2
          have hl1_ne_v : l₁ ≠ v := (G.ne_of_adj hl1_info.1).symm
          let p₁ := ihPairedComp hT ih hvb1 hb1_deg
          have hb1'_ne_u : p₁.c' ≠ u := fun h => by
            have := hS0_Bv b₁ (hBv_eq ▸ List.mem_cons_self) p₁.c' p₁.mem_c'
            rw [h, hS0_u] at this; exact Bool.noConfusion this
          have hb1'_ne_v : p₁.c' ≠ v := comp_ne_r p₁.mem_c'
          have hb1'_ne_l1 : p₁.c' ≠ l₁ := fun h => by
            have := comp_unique_neighbor hT hvb1 (h ▸ p₁.mem_c') hl1_info.1
            have : l₁ = b₁ := this
            have hl1_deg := hl1_info.2.1; subst this; omega
          have hb1_ne_l1 : b₁ ≠ l₁ := fun h => by have := hl1_info.2.1; subst h; omega
          have hB1_disj_lv : ∀ l ∈ lv, comp G v b₁ l = false := by
            intro l hl; rw [Bool.eq_false_iff]; intro hin
            have hl_info := mem_leafNeighborsEdge.mp hl
            have hlb := comp_unique_neighbor hT hvb1 hin hl_info.1
            subst hlb; have := hl_info.2.1; omega
          by_cases hbase : lu.length = 0 ∧ Au.length = 0
          · -- 2c-i: s_u = 0, t_u = 0, s_v ≥ 1 -> b₁' → b₁ → v then l₁ → v → u, and (⋄₂) on B₁
            have hlu_nil : lu = [] := List.eq_nil_of_length_eq_zero hbase.1
            have hAu_nil : Au = [] := List.eq_nil_of_length_eq_zero hbase.2
            let S₁ := moveCfg S₀ p₁.c' b₁ v
            have hr1 : Reach G S₀ S₁ :=
              (Reach.refl S₀).move p₁.c' b₁ v (G.symm p₁.adj_cc') (G.symm hvb1)
                (hS0_Bv b₁ (hBv_eq ▸ List.mem_cons_self) p₁.c' p₁.mem_c')
                (hS0_Bv b₁ (hBv_eq ▸ List.mem_cons_self) b₁ (comp_self hvb1))
                hS0_v
            have hS1_l1 : S₁ l₁ = true := by
              dsimp [S₁]; rw [moveCfg_other S₀ hb1'_ne_l1.symm hb1_ne_l1.symm hl1_ne_v, hlv_sub l₁ hl1_mem]
            have hS1_v : S₁ v = true := moveCfg_z S₀ hb1'_ne_v (G.ne_of_adj hvb1).symm
            have hS1_u : S₁ u = false := by
              dsimp [S₁]; rw [moveCfg_other S₀ hb1'_ne_u.symm hb1_ne_u.symm huv_ne, hS0_u]
            let S₂ := moveCfg S₁ l₁ v u
            have hr2 : Reach G S₀ S₂ := hr1.move l₁ v u (G.symm hl1_info.1) (G.symm huv) hS1_l1 hS1_v hS1_u
            have hc1 := mkCompPair hT hvb1 p₁.ac p₁.ac'
            have hc1_adj : (induceGraph G (comp G v b₁)).adj p₁.ac p₁.ac' :=
              (induceEmb G (comp G v b₁)).map_adj.mpr (by rw [p₁.ac_eq, p₁.ac'_eq]; exact p₁.adj_cc')
            have hD2_B1 : 2 * card hc1.1.target ≥ alpha (induceGraph G (comp G v b₁)) - 1 := by
              rw [hc1.2.2.2]; exact (ihClaimsComp hT ih hvb1 hb1_deg).D2 p₁.ac p₁.ac' hc1_adj
            have hval : CompListValid [hc1.1] :=
              CompListValid.cons (fun _ _ => rfl) (fun _ _ _ h => Bool.noConfusion h) CompListValid.nil
            have hmatch : ∀ d ∈ [hc1.1], ∀ a : Fin d.m, S₂ (d.emb.toFun a) = !(d.hole a) := by
              intro d hd a; simp only [List.mem_singleton] at hd; subst hd
              apply hc1.2.2.1 S₂
              intro x hx
              have hx_ne_l1 : x ≠ l₁ := fun h => by rw [h, hB1_disj_lv l₁ hl1_mem] at hx; exact Bool.noConfusion hx
              have hx_ne_v : x ≠ v := comp_ne_r hx
              have hx_ne_u : x ≠ u := fun h => by
                have := hS0_Bv b₁ (hBv_eq ▸ List.mem_cons_self) x hx; rw [h, hS0_u] at this; exact Bool.noConfusion this
              rw [p₁.ac_eq, p₁.ac'_eq]
              dsimp only [S₂]; rw [moveCfg_other S₁ hx_ne_l1 hx_ne_v hx_ne_u]
              dsimp only [S₁]
              by_cases hxb1 : x = b₁
              · subst hxb1; simp [moveCfg_y _ (G.ne_of_adj p₁.adj_cc').symm]
              · by_cases hxb1' : x = p₁.c'
                · subst hxb1'; simp [moveCfg_x]
                · rw [moveCfg_other S₀ hxb1' hxb1 hx_ne_v, hS0_Bv b₁ (hBv_eq ▸ List.mem_cons_self) x hx]
                  simp [hxb1, hxb1']
            have hS2_v : S₂ v = false := moveCfg_y S₁ hl1_ne_v
            have hS2_l1 : S₂ l₁ = false := moveCfg_x S₁ _ _ _
            have hS2_u : S₂ u = true := moveCfg_z S₁ hl1_ne_u huv_ne.symm
            have hS2_lv' : ∀ l ∈ lv', S₂ l = true := by
              intro l hl
              have hl_lv : l ∈ lv := hlv_eq ▸ List.mem_cons_of_mem _ hl
              have hl_info := mem_leafNeighborsEdge.mp hl_lv
              have hl_ne_l1 : l ≠ l₁ := fun h => hl1_not_lv' (h ▸ hl)
              have hl_ne_v : l ≠ v := (G.ne_of_adj hl_info.1).symm
              have hl_ne_u : l ≠ u := hl_info.2.2
              have hl_ne_b1' : l ≠ p₁.c' := fun h => by
                have := hB1_disj_lv l hl_lv; rw [h, p₁.mem_c'] at this; exact Bool.noConfusion this
              have hl_ne_b1 : l ≠ b₁ := fun h => by have := hl_info.2.1; subst h; omega
              dsimp [S₂]; rw [moveCfg_other S₁ hl_ne_l1 hl_ne_v hl_ne_u]
              dsimp [S₁]; rw [moveCfg_other S₀ hl_ne_b1' hl_ne_b1 hl_ne_v, hlv_sub l hl_lv]
            have hiso : ∀ x y, inAnyComp [hc1.1] x = false → S₂ x = true → G.adj x y →
                S₂ y = false ∧ inAnyComp [hc1.1] y = false := by
              intro x y hxOut hxS hxy
              have hxOut' : comp G v b₁ x = false := by
                simp only [inAnyComp, List.any_cons, List.any_nil, Bool.or_false] at hxOut
                rwa [hc1.2.1] at hxOut
              have hv_out : inAnyComp [hc1.1] v = false := by
                simp only [inAnyComp, List.any_cons, List.any_nil, Bool.or_false, hc1.2.1, comp_r_false]
              by_cases hxu : x = u
              · subst hxu
                have hyx : y ≠ x := (G.ne_of_adj hxy).symm
                obtain ⟨a, hxa, hya⟩ := comp_cover hT hyx
                have hav : a = v := by
                  by_cases heq : a = v
                  · exact heq
                  · exfalso; have hda := deg_pos_of_adj (G.symm hxa)
                    by_cases hd1 : G.deg a = 1
                    · have hm : a ∈ lu := mem_leafNeighborsEdge.mpr ⟨hxa, hd1, heq⟩
                      rw [hlu_nil] at hm; simp at hm
                    · have hm : a ∈ Au := mem_nontrivNeighborsEdge.mpr ⟨hxa, by omega, heq⟩
                      rw [hAu_nil] at hm; simp at hm
                subst hav
                have hyv := comp_unique_neighbor hT huv hya hxy
                subst hyv; exact ⟨hS2_v, hv_out⟩
              · have hxv : x ≠ v := fun h => by rw [h, hS2_v] at hxS; exact Bool.noConfusion hxS
                rcases comp_edge_cover hT huv x with hxTu | hxTv
                · obtain ⟨a, hua, hxa⟩ := comp_cover hT hxu
                  have hav : a ≠ v := fun h => comp_edge_disjoint hT huv x ⟨hxTu, h ▸ hxa⟩
                  have hda := deg_pos_of_adj (G.symm hua)
                  by_cases hd1 : G.deg a = 1
                  · have hm : a ∈ lu := mem_leafNeighborsEdge.mpr ⟨hua, hd1, hav⟩
                    rw [hlu_nil] at hm; simp at hm
                  · have hm : a ∈ Au := mem_nontrivNeighborsEdge.mpr ⟨hua, by omega, hav⟩
                    rw [hAu_nil] at hm; simp at hm
                · obtain ⟨b, hvb, hxb⟩ := comp_cover hT hxv
                  have hbu : b ≠ u := fun h => comp_edge_disjoint hT huv x ⟨h ▸ hxb, hxTv⟩
                  have hdb := deg_pos_of_adj (G.symm hvb)
                  have hb_deg1 : G.deg b = 1 := by
                    by_cases hd1 : G.deg b = 1
                    · exact hd1
                    · exfalso
                      have hm : b ∈ Bv := mem_nontrivNeighborsEdge.mpr ⟨hvb, by omega, hbu⟩
                      rw [hBv_eq, List.mem_singleton] at hm
                      subst hm; rw [hxb] at hxOut'; exact Bool.noConfusion hxOut'
                  have hxb_eq := comp_eq_singleton_of_deg_one hvb hb_deg1 x hxb
                  subst hxb_eq
                  obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff x).mp hb_deg1
                  have hyv : y = v := (huniq y hxy).trans (huniq v (G.symm hvb)).symm
                  subst hyv; exact ⟨hS2_v, hv_out⟩
            have hle := le_Fs_of_combine_isolated hr2 [hc1.1] hval hmatch hiso
            have hu_not_lv' : u ∉ lv' := fun h => (mem_leafNeighborsEdge.mp (hlv_eq ▸ List.mem_cons_of_mem _ h)).2.2 rfl
            have hnd_pegs : (u :: lv').Nodup := List.nodup_cons.mpr ⟨hu_not_lv', hnd_lv'⟩
            have hcnt := countP_ge_length_of_subset (fun w => !inAnyComp [hc1.1] w && S₂ w) (u :: lv') hnd_pegs (by
              intro p hp; simp only [List.mem_cons] at hp
              rcases hp with rfl | hpl
              · have hu_out : inAnyComp [hc1.1] p = false := by
                  simp only [inAnyComp, List.any_cons, List.any_nil, Bool.or_false, hc1.2.1]
                  rw [Bool.eq_false_iff]; intro hin
                  have := hS0_Bv b₁ (hBv_eq ▸ List.mem_cons_self) p hin; rw [hS0_u] at this; exact Bool.noConfusion this
                simp [hu_out, hS2_u]
              · have hp_out : inAnyComp [hc1.1] p = false := by
                  simp only [inAnyComp, List.any_cons, List.any_nil, Bool.or_false, hc1.2.1]
                  exact hB1_disj_lv p (hlv_eq ▸ List.mem_cons_of_mem _ hpl)
                simp [hp_out, hS2_lv' p hpl])
            simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at hle
            have hlen : (u :: lv').length = lv.length := by rw [hlv_eq]; simp
            dsimp only [lu, lv, Au, Bv] at *
            dsimp only [Fs2]
            have hlu0 : (leafNeighborsEdge G u v).length = 0 := hbase.1
            have hAu0 : nontrivNeighborsEdge G u v = [] := hAu_nil
            have hBv0 : nontrivNeighborsEdge G v u = [b₁] := hBv_eq
            simp only [hlu0, true_or, ↓reduceIte, hAu0, hBv0, List.map_nil, List.map_cons, sumNat_nil, sumNat_cons, Nat.add_zero] at halpha
            omega
          · -- 2c-ii: 1 ≤ lu.length + Au.length -> pair Au at u, G1 at (v; b₁, b₁', l₁) + P3 on B₁ at b₁'
            have hluAu_pos : 1 ≤ lu.length + Au.length := by omega
            obtain ⟨S1A, S1B, compsuA, compsuB, hr1A, hr1B, hOut1, hIn1A, hIn1B,
              hVal1A, hVal1B, hMatch1A, hMatch1B, hSum1⟩ :=
              pairEven_sum_bound hT u Au (nodup_nontrivNeighborsEdge G u v) htu_even
                (fun a ha => (hAu_cs a ha).1) (ihPairedList hT ih hAu_cs) S₀ hS0_u hS0_Au
            have hc1 := mkCompAt hT hvb1 p₁.ac'
            have hP3_B1 : 2 * card hc1.1.target ≥ alpha (induceGraph G (comp G v b₁)) - 1 := by
              rw [hc1.2.2.2]; exact (ihClaimsComp hT ih hvb1 hb1_deg).P3 p₁.ac'
            have hRun : ∀ (S1 : Fin n → Bool) (cu : List (CompData G)),
                Reach G S₀ S1 →
                (∀ x, inComps G u Au x = false → S1 x = S₀ x) →
                (∀ x, inAnyComp cu x = inComps G u Au x) →
                CompListValid cu →
                (∀ d ∈ cu, ∀ a : Fin d.m, S1 (d.emb.toFun a) = !(d.hole a)) →
                lu.length + lv'.length + sumNat (cu.map (fun d => card d.target)) + card hc1.1.target ≤ Fs2 G u v := by
              intro S1 cu hr1 hO1 hIn1 hVal1 hM1
              have hl1_outA : inComps G u Au l₁ = false := hlv_outA l₁ hl1_mem
              have hb1_outA : inComps G u Au b₁ = false :=
                hBv_disj_Au b₁ ((inComps_iff G v Bv b₁).mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, comp_self hvb1⟩)
              have hb1'_outA : inComps G u Au p₁.c' = false :=
                hBv_disj_Au p₁.c' ((inComps_iff G v Bv p₁.c').mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, p₁.mem_c'⟩)
              let S2 := clearHoles S1 [p₁.c', l₁]
              have hr2 : Reach G S1 S2 :=
                gadget_G1 hvb1 p₁.adj_cc' hl1_info.1 ((hO1 v hv_outA).trans hS0_v)
                  ((hO1 b₁ hb1_outA).trans (hS0_Bv b₁ (hBv_eq ▸ List.mem_cons_self) b₁ (comp_self hvb1)))
                  ((hO1 p₁.c' hb1'_outA).trans (hS0_Bv b₁ (hBv_eq ▸ List.mem_cons_self) p₁.c' p₁.mem_c'))
                  ((hO1 l₁ hl1_outA).trans (hlv_sub l₁ hl1_mem))
                  hb1_ne_l1.symm hb1'_ne_l1.symm
              have hS2_u : S2 u = false := by
                have hnin : u ∉ [p₁.c', l₁] := by simp [hb1'_ne_u.symm, hl1_ne_u.symm]
                dsimp [S2]; rw [clearHoles_not_mem _ hnin, hO1 u (inComps_r_false G u Au), hS0_u]
              have hS2_v : S2 v = false := by
                have hnin : v ∉ [p₁.c', l₁] := by simp [hb1'_ne_v.symm, hl1_ne_v.symm]
                dsimp [S2]; rw [clearHoles_not_mem _ hnin, hO1 v hv_outA, hS0_v]
              have hdisj : ∀ x, inAnyComp cu x = true → inAnyComp [hc1.1] x = false := by
                intro x hx; rw [Bool.eq_false_iff]; intro hy
                rw [hIn1] at hx; simp only [inAnyComp, List.any_cons, List.any_nil, Bool.or_false, hc1.2.1] at hy
                have hinB : inComps G v Bv x = true :=
                  (inComps_iff G v Bv x).mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, hy⟩
                rw [hBv_disj_Au x hinB] at hx; exact Bool.noConfusion hx
              have hnoEdge : ∀ x y, inAnyComp cu x = true → inAnyComp [hc1.1] y = true → ¬ G.adj x y := by
                intro x y hx hy hxy
                rw [hIn1] at hx; simp only [inAnyComp, List.any_cons, List.any_nil, Bool.or_false, hc1.2.1] at hy
                obtain ⟨a, ha, hxa⟩ := (inComps_iff G u Au x).mp hx
                have ha_info := mem_nontrivNeighborsEdge.mp ha
                have hxTu : comp G v u x = true := comp_sub_edge hT huv ha_info.1 ha_info.2.2 hxa
                have hyTv : comp G u v y = true := comp_sub_edge hT (G.symm huv) hvb1 hb1_ne_u hy
                exact comp_ne_r hxa (comp_edge_only_edge hT huv hxTu hyTv hxy).1
              have hVA : CompListValid [hc1.1] := CompListValid.cons
                (fun _ _ => rfl) (fun _ _ _ h => Bool.noConfusion h) CompListValid.nil
              have hval := CompListValid.append hVal1 hVA hdisj hnoEdge
              have hmatch : ∀ d ∈ cu ++ [hc1.1], ∀ a : Fin d.m, S2 (d.emb.toFun a) = !(d.hole a) := by
                intro d hd a; rcases List.mem_append.mp hd with hdA | hdB
                · have hmem : inComps G u Au (d.emb.toFun a) = true := by
                    rw [← hIn1]; simp only [inAnyComp, List.any_eq_true]; exact ⟨d, hdA, d.emb.inSet_toFun a⟩
                  have hnin : d.emb.toFun a ∉ [p₁.c', l₁] := by
                    simp only [List.mem_cons, List.not_mem_nil, or_false]
                    rintro (h | h)
                    · rw [h, hb1'_outA] at hmem; exact Bool.noConfusion hmem
                    · rw [h, hl1_outA] at hmem; exact Bool.noConfusion hmem
                  dsimp only [S2]; rw [clearHoles_not_mem _ hnin]; exact hM1 d hdA a
                · simp only [List.mem_singleton] at hdB; subst hdB
                  apply hc1.2.2.1 S2
                  intro x hx
                  have hx_outA : inComps G u Au x = false :=
                    hBv_disj_Au x ((inComps_iff G v Bv x).mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, hx⟩)
                  have hx_ne_l1 : x ≠ l₁ := fun h => by rw [h, hB1_disj_lv l₁ hl1_mem] at hx; exact Bool.noConfusion hx
                  rw [p₁.ac'_eq]; dsimp only [S2]
                  by_cases hxb1' : x = p₁.c'
                  · subst hxb1'; rw [clearHoles_mem _ (by simp)]; simp
                  · rw [clearHoles_not_mem _ (by simp [hxb1', hx_ne_l1]), hO1 x hx_outA,
                      hS0_Bv b₁ (hBv_eq ▸ List.mem_cons_self) x hx]
                    simp [hxb1']
              have hiso : ∀ x y, inAnyComp (cu ++ [hc1.1]) x = false → S2 x = true → G.adj x y →
                  S2 y = false ∧ inAnyComp (cu ++ [hc1.1]) y = false := by
                intro x y hxOut hxS hxy
                rw [inAnyComp_append, hIn1, Bool.or_eq_false_iff] at hxOut
                have hxOut2 : comp G v b₁ x = false := by
                  have := hxOut.2
                  simp only [inAnyComp, List.any_cons, List.any_nil, Bool.or_false, hc1.2.1] at this
                  exact this
                have hxu : x ≠ u := fun h => by rw [h, hS2_u] at hxS; exact Bool.noConfusion hxS
                have hxv : x ≠ v := fun h => by rw [h, hS2_v] at hxS; exact Bool.noConfusion hxS
                rcases comp_edge_cover hT huv x with hxTu | hxTv
                · obtain ⟨a, hua, hxa⟩ := comp_cover hT hxu
                  have hav : a ≠ v := fun h => comp_edge_disjoint hT huv x ⟨hxTu, h ▸ hxa⟩
                  have hda := deg_pos_of_adj (G.symm hua)
                  have ha_deg1 : G.deg a = 1 := by
                    by_cases hd1 : G.deg a = 1
                    · exact hd1
                    · exfalso
                      have hm : a ∈ Au := mem_nontrivNeighborsEdge.mpr ⟨hua, by omega, hav⟩
                      have hin : inComps G u Au x = true := (inComps_iff G u Au x).mpr ⟨a, hm, hxa⟩
                      rw [hxOut.1] at hin; exact Bool.noConfusion hin
                  have hxa_eq := comp_eq_singleton_of_deg_one hua ha_deg1 x hxa
                  subst hxa_eq
                  obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff x).mp ha_deg1
                  have hyu : y = u := (huniq y hxy).trans (huniq u (G.symm hua)).symm
                  subst hyu
                  have hy_out : inAnyComp (cu ++ [hc1.1]) y = false := by
                    rw [inAnyComp_append, hIn1, inComps_r_false, Bool.false_or]
                    simp only [inAnyComp, List.any_cons, List.any_nil, Bool.or_false, hc1.2.1, Bool.eq_false_iff]
                    intro hyB; exact comp_edge_disjoint hT huv y ⟨comp_self (G.symm huv),
                      comp_sub_edge hT (G.symm huv) hvb1 hb1_ne_u hyB⟩
                  exact ⟨hS2_u, hy_out⟩
                · obtain ⟨b, hvb, hxb⟩ := comp_cover hT hxv
                  have hbu : b ≠ u := fun h => comp_edge_disjoint hT huv x ⟨h ▸ hxb, hxTv⟩
                  have hdb := deg_pos_of_adj (G.symm hvb)
                  have hb_deg1 : G.deg b = 1 := by
                    by_cases hd1 : G.deg b = 1
                    · exact hd1
                    · exfalso
                      have hm : b ∈ Bv := mem_nontrivNeighborsEdge.mpr ⟨hvb, by omega, hbu⟩
                      rw [hBv_eq, List.mem_singleton] at hm; subst hm
                      rw [hxOut2] at hxb; exact Bool.noConfusion hxb
                  have hxb_eq := comp_eq_singleton_of_deg_one hvb hb_deg1 x hxb
                  subst hxb_eq
                  obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff x).mp hb_deg1
                  have hyv : y = v := (huniq y hxy).trans (huniq v (G.symm hvb)).symm
                  subst hyv
                  have hy_out : inAnyComp (cu ++ [hc1.1]) y = false := by
                    rw [inAnyComp_append, hIn1, hv_outA, Bool.false_or]
                    simp only [inAnyComp, List.any_cons, List.any_nil, Bool.or_false, hc1.2.1, comp_r_false]
                  exact ⟨hS2_v, hy_out⟩
              have hle := le_Fs_of_combine_isolated (hr1.trans hr2) (cu ++ [hc1.1]) hval hmatch hiso
              have hlu_disj_lv' : ∀ x ∈ lu, ∀ y ∈ lv', x ≠ y := fun x hxu y hxv heq => by
                subst heq
                have hxTu : comp G v u x = true := comp_walkOn_mem (comp_self (G.symm huv))
                  (.cons (by simp [huv_ne]) (mem_leafNeighborsEdge.mp hxu).1 (.nil (by simp [(mem_leafNeighborsEdge.mp hxu).2.2])))
                have hx_lv : x ∈ lv := hlv_eq ▸ List.mem_cons_of_mem _ hxv
                have hxTv : comp G u v x = true := comp_walkOn_mem (comp_self huv)
                  (.cons (by simp [huv_ne.symm]) (mem_leafNeighborsEdge.mp hx_lv).1 (.nil (by simp [(mem_leafNeighborsEdge.mp hx_lv).2.2])))
                exact comp_edge_disjoint hT huv x ⟨hxTu, hxTv⟩
              have hnd_pegs : (lu ++ lv').Nodup := List.nodup_append.mpr
                ⟨nodup_leafNeighborsEdge G u v, hnd_lv', hlu_disj_lv'⟩
              have hpegs_sub : ∀ p ∈ lu ++ lv', (!inAnyComp (cu ++ [hc1.1]) p && S2 p) = true := by
                intro p hp; rcases List.mem_append.mp hp with hpu | hpv
                · have hp_outB : comp G v b₁ p = false := by
                    rw [Bool.eq_false_iff]; intro hpB
                    have := hlu_outB p hpu
                    have hin : inComps G v Bv p = true :=
                      (inComps_iff G v Bv p).mpr ⟨b₁, hBv_eq ▸ List.mem_cons_self, hpB⟩
                    rw [hin] at this; exact Bool.noConfusion this
                  have hp_ne_b1' : p ≠ p₁.c' := fun h => by rw [h, p₁.mem_c'] at hp_outB; exact Bool.noConfusion hp_outB
                  have hp_ne_l1' : p ≠ l₁ := fun h => by
                    have hxTu : comp G v u p = true := comp_walkOn_mem (comp_self (G.symm huv))
                      (.cons (decide_eq_true huv_ne) (mem_leafNeighborsEdge.mp hpu).1 (.nil (decide_eq_true (mem_leafNeighborsEdge.mp hpu).2.2)))
                    have hxTv_l1 : comp G u v l₁ = true := comp_walkOn_mem (comp_self huv)
                      (.cons (decide_eq_true huv_ne.symm) hl1_info.1 (.nil (decide_eq_true hl1_ne_u)))
                    exact comp_edge_disjoint hT huv p ⟨hxTu, h ▸ hxTv_l1⟩
                  have hp_out : inAnyComp (cu ++ [hc1.1]) p = false := by
                    rw [inAnyComp_append, hIn1, hlu_outA p hpu, Bool.false_or]
                    simp only [inAnyComp, List.any_cons, List.any_nil, Bool.or_false, hc1.2.1, hp_outB]
                  have hp_S2 : S2 p = true := by
                    dsimp [S2]; rw [clearHoles_not_mem _ (by simp [hp_ne_b1', hp_ne_l1']), hO1 p (hlu_outA p hpu), hlu_sub p hpu]
                  simp [hp_out, hp_S2]
                · have hp_lv : p ∈ lv := hlv_eq ▸ List.mem_cons_of_mem _ hpv
                  have hp_outB : comp G v b₁ p = false := hB1_disj_lv p hp_lv
                  have hp_ne_b1' : p ≠ p₁.c' := fun h => by rw [h, p₁.mem_c'] at hp_outB; exact Bool.noConfusion hp_outB
                  have hp_ne_l1 : p ≠ l₁ := fun h => hl1_not_lv' (h ▸ hpv)
                  have hp_out : inAnyComp (cu ++ [hc1.1]) p = false := by
                    rw [inAnyComp_append, hIn1, hlv_outA p hp_lv, Bool.false_or]
                    simp only [inAnyComp, List.any_cons, List.any_nil, Bool.or_false, hc1.2.1, hp_outB]
                  have hp_S2 : S2 p = true := by
                    dsimp [S2]; rw [clearHoles_not_mem _ (by simp [hp_ne_b1', hp_ne_l1]), hO1 p (hlv_outA p hp_lv), hlv_sub p hp_lv]
                  simp [hp_out, hp_S2]
              have hcnt := countP_ge_length_of_subset (fun w => !inAnyComp (cu ++ [hc1.1]) w && S2 w)
                (lu ++ lv') hnd_pegs hpegs_sub
              rw [List.map_append, List.map_cons, List.map_nil, sumNat_append, sumNat_cons, sumNat_nil, Nat.add_zero] at hle
              rw [List.length_append] at hcnt
              dsimp only [S2, Fs2] at hle hcnt ⊢
              omega
            have hA := hRun S1A compsuA hr1A (fun x hx => (hOut1 x hx).1) hIn1A hVal1A hMatch1A
            have hB := hRun S1B compsuB hr1B (fun x hx => (hOut1 x hx).2) hIn1B hVal1B hMatch1B
            rw [sumNat_map_add_one] at hSum1
            have hlv_len : lv.length = lv'.length + 1 := by rw [hlv_eq]; simp
            have hBv_sum : sumNat (Bv.map (fun b => alpha (induceGraph G (comp G v b)))) =
                alpha (induceGraph G (comp G v b₁)) := by rw [hBv_eq]; simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero]
            dsimp only [lu, lv, Au, Bv] at *
            by_cases hlu0 : (leafNeighborsEdge G u v).length = 0
            · have hAu2 : 2 ≤ (nontrivNeighborsEdge G u v).length := by omega
              have h0 : (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0 := Or.inl hlu0
              simp only [h0, ↓reduceIte] at halpha
              omega
            · have h0 : ¬ ((leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0) := by omega
              simp only [h0, ↓reduceIte, Nat.add_zero] at halpha
              omega
  -- Now prove `(odd, odd)` case cleanly, and dispatch all 4 parity pairs!
  have hD2_odd_odd : ∀ u v : Fin n, G.adj u v →
      (nontrivNeighborsEdge G u v).length % 2 = 1 →
      (nontrivNeighborsEdge G v u).length % 2 = 1 →
      2 * Fs2 G u v ≥ alpha G - 1 := by
    have hodd_one : ∀ u v : Fin n, G.adj u v →
        (nontrivNeighborsEdge G u v).length % 2 = 1 →
        (nontrivNeighborsEdge G v u).length = 1 →
        2 * Fs2 G u v ≥ alpha G - 1 := by
      intro u v huv htu_odd htv1
      have huv_ne : u ≠ v := G.ne_of_adj huv
      let lu := leafNeighborsEdge G u v
      let lv := leafNeighborsEdge G v u
      let Au := nontrivNeighborsEdge G u v
      let Bv := nontrivNeighborsEdge G v u
      have hAu_cs : ∀ a ∈ Au, G.adj u a ∧ 2 ≤ G.deg a := fun a ha =>
        ⟨(mem_nontrivNeighborsEdge.mp ha).1, (mem_nontrivNeighborsEdge.mp ha).2.1⟩
      have hAu_ne : Au ≠ [] := by intro h; dsimp only [Au] at h; rw [h] at htu_odd; simp at htu_odd
      obtain ⟨a₁, restA, hAu_eq⟩ := List.exists_cons_of_ne_nil hAu_ne
      obtain ⟨b₁, hBv_eq⟩ := exists_eq_singleton_of_len_one (show Bv.length = 1 from htv1)
      have hnd_Au : (a₁ :: restA).Nodup := hAu_eq ▸ nodup_nontrivNeighborsEdge G u v
      have ha1_not_rest : a₁ ∉ restA := (List.nodup_cons.mp hnd_Au).1
      have hnd_restA : restA.Nodup := (List.nodup_cons.mp hnd_Au).2
      have hrestA_even : restA.length % 2 = 0 := by
        have hlen : Au.length = restA.length + 1 := by rw [hAu_eq]; simp
        dsimp only [Au] at hlen; omega
      have ha1_info := hAu_cs a₁ (hAu_eq ▸ List.mem_cons_self)
      have ha1_ne_v : a₁ ≠ v := (mem_nontrivNeighborsEdge.mp (hAu_eq ▸ List.mem_cons_self)).2.2
      have hb1_mem : b₁ ∈ Bv := by rw [hBv_eq]; exact List.mem_cons_self
      have hb1_info := mem_nontrivNeighborsEdge.mp hb1_mem
      have hvb1 : G.adj v b₁ := hb1_info.1
      have hb1_deg : 2 ≤ G.deg b₁ := hb1_info.2.1
      have hb1_ne_u : b₁ ≠ u := hb1_info.2.2
      have hrestA_cs : ∀ a ∈ restA, G.adj u a ∧ 2 ≤ G.deg a :=
        fun a ha => hAu_cs a (hAu_eq ▸ List.mem_cons_of_mem _ ha)
      let S₀ := initCfg (pair u v)
      have hS0_u : S₀ u = false := initCfg_eq_false (pair_left u v)
      have hS0_v : S₀ v = false := initCfg_eq_false (pair_right u v)
      have hS0_Au : ∀ a ∈ Au, ∀ x, comp G u a x = true → S₀ x = true := by
        intro a ha x hx
        have ha_info := mem_nontrivNeighborsEdge.mp ha
        have hxu : x ≠ u := comp_ne_r hx
        have hxv : x ≠ v := fun h => ha_info.2.2 (comp_unique hT ha_info.1 huv hx (h.symm ▸ comp_self huv))
        exact initCfg_eq_true (pair_ne hxu hxv)
      have hS0_Bv : ∀ x, comp G v b₁ x = true → S₀ x = true := by
        intro x hx
        have hxv : x ≠ v := comp_ne_r hx
        have hxu : x ≠ u := fun h => hb1_ne_u (comp_unique hT hvb1 (G.symm huv) hx (h.symm ▸ comp_self (G.symm huv)))
        exact initCfg_eq_true (pair_ne hxu hxv)
      have hlu_sub : ∀ l ∈ lu, S₀ l = true := fun l hl =>
        initCfg_eq_true (pair_ne (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm (mem_leafNeighborsEdge.mp hl).2.2)
      have hlv_sub : ∀ l ∈ lv, S₀ l = true := fun l hl =>
        initCfg_eq_true (pair_ne (mem_leafNeighborsEdge.mp hl).2.2 (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm)
      obtain ⟨S1A, S1B, restAuA, restAuB, hr1A, hr1B, hOut1, hIn1A, hIn1B,
        hVal1A, hVal1B, hMatch1A, hMatch1B, hSum1⟩ :=
        pairEven_sum_bound hT u restA hnd_restA hrestA_even (fun a ha => (hrestA_cs a ha).1)
          (ihPairedList hT ih hrestA_cs) S₀ hS0_u
          (fun a ha x hx => hS0_Au a (hAu_eq ▸ List.mem_cons_of_mem _ ha) x hx)
      let pA := ihPairedComp hT ih ha1_info.1 ha1_info.2
      let pB := ihPairedComp hT ih hvb1 hb1_deg
      have hdiffAB : ∀ {x y : Fin n}, comp G u a₁ x = true → comp G v b₁ y = true → x ≠ y := by
        intro x y hx hy heq
        exact comp_edge_disjoint hT huv x
          ⟨comp_sub_edge hT huv ha1_info.1 ha1_ne_v hx,
           comp_sub_edge hT (G.symm huv) hvb1 hb1_ne_u (heq ▸ hy)⟩
      have ha1_ne_b1 : a₁ ≠ b₁ := hdiffAB (comp_self ha1_info.1) (comp_self hvb1)
      have ha1_ne_b1' : a₁ ≠ pB.c' := hdiffAB (comp_self ha1_info.1) pB.mem_c'
      have ha1'_ne_b1 : pA.c' ≠ b₁ := hdiffAB pA.mem_c' (comp_self hvb1)
      have ha1'_ne_b1' : pA.c' ≠ pB.c' := hdiffAB pA.mem_c' pB.mem_c'
      have ha1_disj_rest : ∀ x, comp G u a₁ x = true → inComps G u restA x = false := by
        intro x hx; rw [Bool.eq_false_iff]; intro hin
        obtain ⟨a, ha, hxa⟩ := (inComps_iff G u restA x).mp hin
        exact ha1_not_rest ((comp_unique hT ha1_info.1 (hrestA_cs a ha).1 hx hxa) ▸ ha)
      have hb1_disj_rest : ∀ x, comp G v b₁ x = true → inComps G u restA x = false := by
        intro x hx; rw [Bool.eq_false_iff]; intro hin
        obtain ⟨a, ha, hxa⟩ := (inComps_iff G u restA x).mp hin
        have ha_info := mem_nontrivNeighborsEdge.mp (hAu_eq ▸ List.mem_cons_of_mem _ ha)
        exact comp_edge_disjoint hT huv x
          ⟨comp_sub_edge hT huv ha_info.1 ha_info.2.2 hxa,
           comp_sub_edge hT (G.symm huv) hvb1 hb1_ne_u hx⟩
      have hu_outR : inComps G u restA u = false := inComps_r_false G u restA
      have hv_outR : inComps G u restA v = false := by
        rw [Bool.eq_false_iff]; intro hin
        obtain ⟨a, ha, hva⟩ := (inComps_iff G u restA v).mp hin
        have ha_info := mem_nontrivNeighborsEdge.mp (hAu_eq ▸ List.mem_cons_of_mem _ ha)
        exact ha_info.2.2 (comp_unique hT ha_info.1 huv hva (comp_self huv))
      have hlu_outR : ∀ l ∈ lu, inComps G u restA l = false := by
        intro l hl; rw [Bool.eq_false_iff]; intro hin
        obtain ⟨a, ha, hla⟩ := (inComps_iff G u restA l).mp hin
        have hl_info := mem_leafNeighborsEdge.mp hl
        have hle := comp_unique_neighbor hT (hrestA_cs a ha).1 hla hl_info.1
        subst hle; have := (hrestA_cs l ha).2; omega
      have hlv_outR : ∀ l ∈ lv, inComps G u restA l = false := by
        intro l hl; rw [Bool.eq_false_iff]; intro hin
        obtain ⟨a, ha, hla⟩ := (inComps_iff G u restA l).mp hin
        have hl_info := mem_leafNeighborsEdge.mp hl
        have ha_info := mem_nontrivNeighborsEdge.mp (hAu_eq ▸ List.mem_cons_of_mem _ ha)
        exact comp_edge_disjoint hT huv l
          ⟨comp_sub_edge hT huv ha_info.1 ha_info.2.2 hla,
           comp_walkOn_mem (comp_self huv) (.cons (by simp [huv_ne.symm]) hl_info.1 (.nil (by simp [hl_info.2.2])))⟩
      have hlu_disj_A1 : ∀ l ∈ lu, comp G u a₁ l = false := by
        intro l hl; rw [Bool.eq_false_iff]; intro hla
        have hl_info := mem_leafNeighborsEdge.mp hl
        have hle := comp_unique_neighbor hT ha1_info.1 hla hl_info.1
        subst hle; have := ha1_info.2; omega
      have hlu_disj_B1 : ∀ l ∈ lu, comp G v b₁ l = false := by
        intro l hl; rw [Bool.eq_false_iff]; intro hlb
        have hl_info := mem_leafNeighborsEdge.mp hl
        exact comp_edge_disjoint hT huv l
          ⟨comp_walkOn_mem (comp_self (G.symm huv)) (.cons (by simp [huv_ne]) hl_info.1 (.nil (by simp [hl_info.2.2]))),
           comp_sub_edge hT (G.symm huv) hvb1 hb1_ne_u hlb⟩
      have hlv_disj_A1 : ∀ l ∈ lv, comp G u a₁ l = false := by
        intro l hl; rw [Bool.eq_false_iff]; intro hla
        have hl_info := mem_leafNeighborsEdge.mp hl
        exact comp_edge_disjoint hT huv l
          ⟨comp_sub_edge hT huv ha1_info.1 ha1_ne_v hla,
           comp_walkOn_mem (comp_self huv) (.cons (by simp [huv_ne.symm]) hl_info.1 (.nil (by simp [hl_info.2.2])))⟩
      have hlv_disj_B1 : ∀ l ∈ lv, comp G v b₁ l = false := by
        intro l hl; rw [Bool.eq_false_iff]; intro hlb
        have hl_info := mem_leafNeighborsEdge.mp hl
        have hle := comp_unique_neighbor hT hvb1 hlb hl_info.1
        subst hle; omega
      -- Run A: bridge (u, v, a₁, a₁', b₁, b₁') from S1A
      let S2A := clearHoles S1A [a₁, pA.c', pB.c']
      have hr2A : Reach G S1A S2A :=
        gadget_bridge_odd_one huv ha1_info.1 pA.adj_cc' hvb1 pB.adj_cc'
          ((hOut1 u hu_outR).1.trans hS0_u) ((hOut1 v hv_outR).1.trans hS0_v)
          ((hOut1 a₁ (ha1_disj_rest a₁ (comp_self ha1_info.1))).1.trans
            (hS0_Au a₁ (hAu_eq ▸ List.mem_cons_self) a₁ (comp_self ha1_info.1)))
          ((hOut1 pA.c' (ha1_disj_rest pA.c' pA.mem_c')).1.trans
            (hS0_Au a₁ (hAu_eq ▸ List.mem_cons_self) pA.c' pA.mem_c'))
          ((hOut1 b₁ (hb1_disj_rest b₁ (comp_self hvb1))).1.trans (hS0_Bv b₁ (comp_self hvb1)))
          ((hOut1 pB.c' (hb1_disj_rest pB.c' pB.mem_c')).1.trans (hS0_Bv pB.c' pB.mem_c'))
          ha1_ne_b1 ha1_ne_b1' ha1'_ne_b1 ha1'_ne_b1'
      let dA_pair := mkCompPair hT ha1_info.1 pA.ac pA.ac'
      let dB_at := mkCompAt hT hvb1 pB.ac'
      have hu_ne_a1 : u ≠ a₁ := G.ne_of_adj ha1_info.1
      have hu_ne_a1' : u ≠ pA.c' := (comp_ne_r pA.mem_c').symm
      have hu_ne_b1 : u ≠ b₁ := hb1_ne_u.symm
      have hu_ne_b1' : u ≠ pB.c' := fun h => by have := hS0_Bv u (h ▸ pB.mem_c'); rw [hS0_u] at this; exact Bool.noConfusion this
      have hv_ne_a1 : v ≠ a₁ := ha1_ne_v.symm
      have hv_ne_a1' : v ≠ pA.c' := fun h => by
        have := hS0_Au a₁ (hAu_eq ▸ List.mem_cons_self) v (h ▸ pA.mem_c'); rw [hS0_v] at this; exact Bool.noConfusion this
      have hv_ne_b1 : v ≠ b₁ := G.ne_of_adj hvb1
      have hv_ne_b1' : v ≠ pB.c' := (comp_ne_r pB.mem_c').symm
      have hA_bound : lu.length + lv.length +
          (card dA_pair.1.target + sumNat (restAuA.map (fun d => card d.target))) +
          card dB_at.1.target ≤ Fs2 G u v := by
        have hVA := CompListValid_cons_comp hT ha1_info.1 dA_pair.2.1 hVal1A hIn1A ha1_not_rest
          (fun a ha => (hrestA_cs a ha).1)
        have hVB : CompListValid [dB_at.1] := CompListValid.cons
          (fun _ _ => rfl) (fun _ _ _ h => Bool.noConfusion h) CompListValid.nil
        have hIA : ∀ x, inAnyComp (dA_pair.1 :: restAuA) x = inComps G u Au x := by
          intro x
          change (dA_pair.1.emb.inSet x || inAnyComp restAuA x) = inComps G u Au x
          rw [dA_pair.2.1, hIn1A, hAu_eq, inComps_cons]
        have hIB : ∀ x, inAnyComp [dB_at.1] x = inComps G v Bv x := by
          intro x
          simp only [inAnyComp, List.any_cons, List.any_nil, Bool.or_false, dB_at.2.1, hBv_eq, inComps_cons, inComps_nil]
        have hMA : ∀ d ∈ dA_pair.1 :: restAuA, ∀ a : Fin d.m, S2A (d.emb.toFun a) = !(d.hole a) := by
          intro d hd a; rcases List.mem_cons.mp hd with rfl | hdR
          · apply dA_pair.2.2.1 S2A; intro x hx
            rw [pA.ac_eq, pA.ac'_eq]; dsimp only [S2A]
            by_cases h1 : x = a₁
            · subst h1; rw [clearHoles_mem _ (by simp)]; simp
            · by_cases h2 : x = pA.c'
              · subst h2; rw [clearHoles_mem _ (by simp)]; simp
              · have hneB : x ≠ pB.c' := hdiffAB hx pB.mem_c'
                rw [clearHoles_not_mem _ (by simp [h1, h2, hneB]),
                  (hOut1 x (ha1_disj_rest x hx)).1,
                  hS0_Au a₁ (hAu_eq ▸ List.mem_cons_self) x hx]
                simp [h1, h2]
          · have hmemR : inComps G u restA (d.emb.toFun a) = true := by
              rw [← hIn1A]; simp only [inAnyComp, List.any_eq_true]; exact ⟨d, hdR, d.emb.inSet_toFun a⟩
            have hnin : d.emb.toFun a ∉ [a₁, pA.c', pB.c'] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro (h | h | h)
              · rw [h, ha1_disj_rest a₁ (comp_self ha1_info.1)] at hmemR; exact Bool.noConfusion hmemR
              · rw [h, ha1_disj_rest pA.c' pA.mem_c'] at hmemR; exact Bool.noConfusion hmemR
              · rw [h, hb1_disj_rest pB.c' pB.mem_c'] at hmemR; exact Bool.noConfusion hmemR
            dsimp only [S2A]; rw [clearHoles_not_mem _ hnin]; exact hMatch1A d hdR a
        have hMB : ∀ d ∈ [dB_at.1], ∀ a : Fin d.m, S2A (d.emb.toFun a) = !(d.hole a) := by
          intro d hd a; simp only [List.mem_singleton] at hd; subst hd
          apply dB_at.2.2.1 S2A; intro x hx
          rw [pB.ac'_eq]; dsimp only [S2A]
          by_cases h1 : x = pB.c'
          · subst h1; rw [clearHoles_mem _ (by simp)]; simp
          · have hneA1 : x ≠ a₁ := (hdiffAB (comp_self ha1_info.1) hx).symm
            have hneA1' : x ≠ pA.c' := (hdiffAB pA.mem_c' hx).symm
            rw [clearHoles_not_mem _ (by simp [hneA1, hneA1', h1]),
              (hOut1 x (hb1_disj_rest x hx)).1, hS0_Bv x hx]
            simp [h1]
        have hS2A_u : S2A u = false := by
          dsimp [S2A]; rw [clearHoles_not_mem _ (by simp [hu_ne_a1, hu_ne_a1', hu_ne_b1']), (hOut1 u hu_outR).1, hS0_u]
        have hS2A_v : S2A v = false := by
          dsimp [S2A]; rw [clearHoles_not_mem _ (by simp [hv_ne_a1, hv_ne_a1', hv_ne_b1']), (hOut1 v hv_outR).1, hS0_v]
        have hS2A_lu : ∀ l ∈ lu, S2A l = true := fun l hl => by
          have hl1 : l ≠ a₁ := fun h => by have := hlu_disj_A1 l hl; rw [h, comp_self ha1_info.1] at this; exact Bool.noConfusion this
          have hl2 : l ≠ pA.c' := fun h => by have := hlu_disj_A1 l hl; rw [h, pA.mem_c'] at this; exact Bool.noConfusion this
          have hl3 : l ≠ pB.c' := fun h => by have := hlu_disj_B1 l hl; rw [h, pB.mem_c'] at this; exact Bool.noConfusion this
          dsimp [S2A]; rw [clearHoles_not_mem _ (by simp [hl1, hl2, hl3]), (hOut1 l (hlu_outR l hl)).1, hlu_sub l hl]
        have hS2A_lv : ∀ l ∈ lv, S2A l = true := fun l hl => by
          have hl1 : l ≠ a₁ := fun h => by have := hlv_disj_A1 l hl; rw [h, comp_self ha1_info.1] at this; exact Bool.noConfusion this
          have hl2 : l ≠ pA.c' := fun h => by have := hlv_disj_A1 l hl; rw [h, pA.mem_c'] at this; exact Bool.noConfusion this
          have hl3 : l ≠ pB.c' := fun h => by have := hlv_disj_B1 l hl; rw [h, pB.mem_c'] at this; exact Bool.noConfusion this
          dsimp [S2A]; rw [clearHoles_not_mem _ (by simp [hl1, hl2, hl3]), (hOut1 l (hlv_outR l hl)).1, hlv_sub l hl]
        have hle := edge_combine_bound hT huv (hr1A.trans hr2A) (dA_pair.1 :: restAuA) [dB_at.1]
          hVA hVB hIA hIB hMA hMB hS2A_u hS2A_v hS2A_lu hS2A_lv
        simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at hle
        exact hle
      -- Run B: bridge (v, u, b₁, b₁', a₁, a₁') from S1B
      let S2B := clearHoles S1B [b₁, pB.c', pA.c']
      have hr2B : Reach G S1B S2B :=
        gadget_bridge_odd_one (G.symm huv) hvb1 pB.adj_cc' ha1_info.1 pA.adj_cc'
          ((hOut1 v hv_outR).2.trans hS0_v) ((hOut1 u hu_outR).2.trans hS0_u)
          ((hOut1 b₁ (hb1_disj_rest b₁ (comp_self hvb1))).2.trans (hS0_Bv b₁ (comp_self hvb1)))
          ((hOut1 pB.c' (hb1_disj_rest pB.c' pB.mem_c')).2.trans (hS0_Bv pB.c' pB.mem_c'))
          ((hOut1 a₁ (ha1_disj_rest a₁ (comp_self ha1_info.1))).2.trans
            (hS0_Au a₁ (hAu_eq ▸ List.mem_cons_self) a₁ (comp_self ha1_info.1)))
          ((hOut1 pA.c' (ha1_disj_rest pA.c' pA.mem_c')).2.trans
            (hS0_Au a₁ (hAu_eq ▸ List.mem_cons_self) pA.c' pA.mem_c'))
          ha1_ne_b1.symm ha1'_ne_b1.symm ha1_ne_b1'.symm ha1'_ne_b1'.symm
      let dA_at := mkCompAt hT ha1_info.1 pA.ac'
      let dB_pair := mkCompPair hT hvb1 pB.ac pB.ac'
      have hB_bound : lu.length + lv.length +
          (card dA_at.1.target + sumNat (restAuB.map (fun d => card d.target))) +
          card dB_pair.1.target ≤ Fs2 G u v := by
        have hVA := CompListValid_cons_comp hT ha1_info.1 dA_at.2.1 hVal1B hIn1B ha1_not_rest
          (fun a ha => (hrestA_cs a ha).1)
        have hVB : CompListValid [dB_pair.1] := CompListValid.cons
          (fun _ _ => rfl) (fun _ _ _ h => Bool.noConfusion h) CompListValid.nil
        have hIA : ∀ x, inAnyComp (dA_at.1 :: restAuB) x = inComps G u Au x := by
          intro x
          change (dA_at.1.emb.inSet x || inAnyComp restAuB x) = inComps G u Au x
          rw [dA_at.2.1, hIn1B, hAu_eq, inComps_cons]
        have hIB : ∀ x, inAnyComp [dB_pair.1] x = inComps G v Bv x := by
          intro x
          simp only [inAnyComp, List.any_cons, List.any_nil, Bool.or_false, dB_pair.2.1, hBv_eq, inComps_cons, inComps_nil]
        have hMA : ∀ d ∈ dA_at.1 :: restAuB, ∀ a : Fin d.m, S2B (d.emb.toFun a) = !(d.hole a) := by
          intro d hd a; rcases List.mem_cons.mp hd with rfl | hdR
          · apply dA_at.2.2.1 S2B; intro x hx
            rw [pA.ac'_eq]; dsimp only [S2B]
            by_cases h1 : x = pA.c'
            · subst h1; rw [clearHoles_mem _ (by simp)]; simp
            · have hneB1 : x ≠ b₁ := hdiffAB hx (comp_self hvb1)
              have hneB1' : x ≠ pB.c' := hdiffAB hx pB.mem_c'
              rw [clearHoles_not_mem _ (by simp [hneB1, hneB1', h1]),
                (hOut1 x (ha1_disj_rest x hx)).2,
                hS0_Au a₁ (hAu_eq ▸ List.mem_cons_self) x hx]
              simp [h1]
          · have hmemR : inComps G u restA (d.emb.toFun a) = true := by
              rw [← hIn1B]; simp only [inAnyComp, List.any_eq_true]; exact ⟨d, hdR, d.emb.inSet_toFun a⟩
            have hnin : d.emb.toFun a ∉ [b₁, pB.c', pA.c'] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro (h | h | h)
              · rw [h, hb1_disj_rest b₁ (comp_self hvb1)] at hmemR; exact Bool.noConfusion hmemR
              · rw [h, hb1_disj_rest pB.c' pB.mem_c'] at hmemR; exact Bool.noConfusion hmemR
              · rw [h, ha1_disj_rest pA.c' pA.mem_c'] at hmemR; exact Bool.noConfusion hmemR
            dsimp only [S2B]; rw [clearHoles_not_mem _ hnin]; exact hMatch1B d hdR a
        have hMB : ∀ d ∈ [dB_pair.1], ∀ a : Fin d.m, S2B (d.emb.toFun a) = !(d.hole a) := by
          intro d hd a; simp only [List.mem_singleton] at hd; subst hd
          apply dB_pair.2.2.1 S2B; intro x hx
          rw [pB.ac_eq, pB.ac'_eq]; dsimp only [S2B]
          by_cases h1 : x = b₁
          · subst h1; rw [clearHoles_mem _ (by simp)]; simp
          · by_cases h2 : x = pB.c'
            · subst h2; rw [clearHoles_mem _ (by simp)]; simp
            · have hneA1' : x ≠ pA.c' := (hdiffAB pA.mem_c' hx).symm
              rw [clearHoles_not_mem _ (by simp [h1, h2, hneA1']),
                (hOut1 x (hb1_disj_rest x hx)).2, hS0_Bv x hx]
              simp [h1, h2]
        have hS2B_u : S2B u = false := by
          dsimp [S2B]; rw [clearHoles_not_mem _ (by simp [hu_ne_b1, hu_ne_b1', hu_ne_a1']), (hOut1 u hu_outR).2, hS0_u]
        have hS2B_v : S2B v = false := by
          dsimp [S2B]; rw [clearHoles_not_mem _ (by simp [hv_ne_b1, hv_ne_b1', hv_ne_a1']), (hOut1 v hv_outR).2, hS0_v]
        have hS2B_lu : ∀ l ∈ lu, S2B l = true := fun l hl => by
          have hl1 : l ≠ b₁ := fun h => by have := hlu_disj_B1 l hl; rw [h, comp_self hvb1] at this; exact Bool.noConfusion this
          have hl2 : l ≠ pB.c' := fun h => by have := hlu_disj_B1 l hl; rw [h, pB.mem_c'] at this; exact Bool.noConfusion this
          have hl3 : l ≠ pA.c' := fun h => by have := hlu_disj_A1 l hl; rw [h, pA.mem_c'] at this; exact Bool.noConfusion this
          dsimp [S2B]; rw [clearHoles_not_mem _ (by simp [hl1, hl2, hl3]), (hOut1 l (hlu_outR l hl)).2, hlu_sub l hl]
        have hS2B_lv : ∀ l ∈ lv, S2B l = true := fun l hl => by
          have hl1 : l ≠ b₁ := fun h => by have := hlv_disj_B1 l hl; rw [h, comp_self hvb1] at this; exact Bool.noConfusion this
          have hl2 : l ≠ pB.c' := fun h => by have := hlv_disj_B1 l hl; rw [h, pB.mem_c'] at this; exact Bool.noConfusion this
          have hl3 : l ≠ pA.c' := fun h => by have := hlv_disj_A1 l hl; rw [h, pA.mem_c'] at this; exact Bool.noConfusion this
          dsimp [S2B]; rw [clearHoles_not_mem _ (by simp [hl1, hl2, hl3]), (hOut1 l (hlv_outR l hl)).2, hlv_sub l hl]
        have hle := edge_combine_bound hT huv (hr1B.trans hr2B) (dA_at.1 :: restAuB) [dB_pair.1]
          hVA hVB hIA hIB hMA hMB hS2B_u hS2B_v hS2B_lu hS2B_lv
        simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at hle
        exact hle
      -- Combine using (⋄₃) on A₁ and B₁ + pairEven on restA
      have ha1_adj_ac : (induceGraph G (comp G u a₁)).adj pA.ac pA.ac' :=
        (induceEmb G (comp G u a₁)).map_adj.mpr (by rw [pA.ac_eq, pA.ac'_eq]; exact pA.adj_cc')
      have hb1_adj_ac : (induceGraph G (comp G v b₁)).adj pB.ac pB.ac' :=
        (induceEmb G (comp G v b₁)).map_adj.mpr (by rw [pB.ac_eq, pB.ac'_eq]; exact pB.adj_cc')
      have hD3_A1 : Fs1 (induceGraph G (comp G u a₁)) pA.ac' +
          Fs2 (induceGraph G (comp G u a₁)) pA.ac pA.ac' ≥ alpha (induceGraph G (comp G u a₁)) :=
        (ihClaimsComp hT ih ha1_info.1 ha1_info.2).D3 pA.ac pA.ac' ha1_adj_ac
      have hD3_B1 : Fs1 (induceGraph G (comp G v b₁)) pB.ac' +
          Fs2 (induceGraph G (comp G v b₁)) pB.ac pB.ac' ≥ alpha (induceGraph G (comp G v b₁)) :=
        (ihClaimsComp hT ih hvb1 hb1_deg).D3 pB.ac pB.ac' hb1_adj_ac
      rw [← dA_at.2.2.2, ← dA_pair.2.2.2] at hD3_A1
      rw [← dB_at.2.2.2, ← dB_pair.2.2.2] at hD3_B1
      rw [sumNat_map_add_one] at hSum1
      have halpha := alpha_le_at_edge hT huv
      have hAu_sum : sumNat (Au.map (fun a => alpha (induceGraph G (comp G u a)))) =
          alpha (induceGraph G (comp G u a₁)) + sumNat (restA.map (fun a => alpha (induceGraph G (comp G u a)))) := by
        rw [hAu_eq, List.map_cons, sumNat_cons]
      have hBv_sum : sumNat (Bv.map (fun b => alpha (induceGraph G (comp G v b)))) =
          alpha (induceGraph G (comp G v b₁)) := by
        rw [hBv_eq]; simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero]
      dsimp only [lu, lv, Au, Bv] at *
      by_cases h0 : (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0 <;>
        simp only [h0, ↓reduceIte] at halpha <;> omega
    intro u v huv htu_odd htv_odd
    by_cases htu1 : (nontrivNeighborsEdge G u v).length = 1
    · rw [Fs2_symm G u v]; exact hodd_one v u (G.symm huv) htv_odd htu1
    · by_cases htv1 : (nontrivNeighborsEdge G v u).length = 1
      · exact hodd_one u v huv htu_odd htv1
      · -- Both ≥ 3: G7 on both sides!
        have htu3 : 3 ≤ (nontrivNeighborsEdge G u v).length := by omega
        have htv3 : 3 ≤ (nontrivNeighborsEdge G v u).length := by omega
        let lu := leafNeighborsEdge G u v
        let lv := leafNeighborsEdge G v u
        let Au := nontrivNeighborsEdge G u v
        let Bv := nontrivNeighborsEdge G v u
        obtain ⟨a₁, a₂, a₃, restA, hAu_eq⟩ := exists_three_of_len_ge_three (show 3 ≤ Au.length from htu3)
        obtain ⟨b₁, b₂, b₃, restB, hBv_eq⟩ := exists_three_of_len_ge_three (show 3 ≤ Bv.length from htv3)
        have hndAu : (a₁ :: a₂ :: a₃ :: restA).Nodup := hAu_eq ▸ nodup_nontrivNeighborsEdge G u v
        have hndBv : (b₁ :: b₂ :: b₃ :: restB).Nodup := hBv_eq ▸ nodup_nontrivNeighborsEdge G v u
        have hrestA_even : restA.length % 2 = 0 := by
          have hlen : Au.length = restA.length + 3 := by rw [hAu_eq]; simp
          dsimp only [Au] at hlen; omega
        have hrestB_even : restB.length % 2 = 0 := by
          have hlen : Bv.length = restB.length + 3 := by rw [hBv_eq]; simp
          dsimp only [Bv] at hlen; omega
        have hAu_cs : ∀ a ∈ a₁ :: a₂ :: a₃ :: restA, G.adj u a ∧ 2 ≤ G.deg a := fun a ha =>
          ⟨(mem_nontrivNeighborsEdge.mp (hAu_eq ▸ ha)).1, (mem_nontrivNeighborsEdge.mp (hAu_eq ▸ ha)).2.1⟩
        have hBv_cs : ∀ b ∈ b₁ :: b₂ :: b₃ :: restB, G.adj v b ∧ 2 ≤ G.deg b := fun b hb =>
          ⟨(mem_nontrivNeighborsEdge.mp (hBv_eq ▸ hb)).1, (mem_nontrivNeighborsEdge.mp (hBv_eq ▸ hb)).2.1⟩
        let S₀ := initCfg (pair u v)
        have hS0_u : S₀ u = false := initCfg_eq_false (pair_left u v)
        have hS0_v : S₀ v = false := initCfg_eq_false (pair_right u v)
        have hS0_Au : ∀ a ∈ a₁ :: a₂ :: a₃ :: restA, ∀ x, comp G u a x = true → S₀ x = true := by
          intro a ha x hx
          have ha_info := mem_nontrivNeighborsEdge.mp (hAu_eq ▸ ha)
          have hxu : x ≠ u := comp_ne_r hx
          have hxv : x ≠ v := fun h => ha_info.2.2 (comp_unique hT ha_info.1 huv hx (h.symm ▸ comp_self huv))
          exact initCfg_eq_true (pair_ne hxu hxv)
        have hS0_Bv : ∀ b ∈ b₁ :: b₂ :: b₃ :: restB, ∀ x, comp G v b x = true → S₀ x = true := by
          intro b hb x hx
          have hb_info := mem_nontrivNeighborsEdge.mp (hBv_eq ▸ hb)
          have hxv : x ≠ v := comp_ne_r hx
          have hxu : x ≠ u := fun h => hb_info.2.2 (comp_unique hT hb_info.1 (G.symm huv) hx (h.symm ▸ comp_self (G.symm huv)))
          exact initCfg_eq_true (pair_ne hxu hxv)
        have hlu_sub : ∀ l ∈ lu, S₀ l = true := fun l hl =>
          initCfg_eq_true (pair_ne (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm (mem_leafNeighborsEdge.mp hl).2.2)
        have hlv_sub : ∀ l ∈ lv, S₀ l = true := fun l hl =>
          initCfg_eq_true (pair_ne (mem_leafNeighborsEdge.mp hl).2.2 (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm)
        obtain ⟨S1A, S1B, compsuA, compsuB, hr1A, hr1B, hOut1, hIn1A, hIn1B,
          hVal1A, hVal1B, hMatch1A, hMatch1B, hSum1⟩ :=
          apply_G7_even_tail hT ih u hndAu hrestA_even hAu_cs S₀ hS0_u hS0_Au
        have hBv_disj_Au : ∀ x, inComps G v Bv x = true → inComps G u Au x = false := by
          intro x hx; rw [Bool.eq_false_iff]; intro hy
          obtain ⟨b, hb, hxb⟩ := (inComps_iff G v Bv x).mp hx
          obtain ⟨a, ha, hxa⟩ := (inComps_iff G u Au x).mp hy
          have ha_info := mem_nontrivNeighborsEdge.mp ha
          have hb_info := mem_nontrivNeighborsEdge.mp hb
          exact comp_edge_disjoint hT huv x
            ⟨comp_sub_edge hT huv ha_info.1 ha_info.2.2 hxa,
             comp_sub_edge hT (G.symm huv) hb_info.1 hb_info.2.2 hxb⟩
        have hv_outA : inComps G u (a₁ :: a₂ :: a₃ :: restA) v = false := by
          rw [← hAu_eq, Bool.eq_false_iff]; intro hin
          obtain ⟨a, ha, hva⟩ := (inComps_iff G u Au v).mp hin
          exact (mem_nontrivNeighborsEdge.mp ha).2.2 (comp_unique hT (mem_nontrivNeighborsEdge.mp ha).1 huv hva (comp_self huv))
        have hu_outB : inComps G v Bv u = false := by
          rw [Bool.eq_false_iff]; intro hin
          obtain ⟨b, hb, hub⟩ := (inComps_iff G v Bv u).mp hin
          exact (mem_nontrivNeighborsEdge.mp hb).2.2 (comp_unique hT (mem_nontrivNeighborsEdge.mp hb).1 (G.symm huv) hub (comp_self (G.symm huv)))
        have hS1_v : S1A v = false ∧ S1B v = false := by
          have := hOut1 v hv_outA; exact ⟨this.1.trans hS0_v, this.2.trans hS0_v⟩
        have hS1_Bv : ∀ b ∈ b₁ :: b₂ :: b₃ :: restB, ∀ x, comp G v b x = true → S1A x = true ∧ S1B x = true := by
          intro b hb x hx
          have hx_outA : inComps G u (a₁ :: a₂ :: a₃ :: restA) x = false :=
            hAu_eq ▸ hBv_disj_Au x ((inComps_iff G v Bv x).mpr ⟨b, hBv_eq ▸ hb, hx⟩)
          have := hOut1 x hx_outA
          exact ⟨this.1.trans (hS0_Bv b hb x hx), this.2.trans (hS0_Bv b hb x hx)⟩
        obtain ⟨S2A, S2B, compsvA, compsvB, hr2A, hr2B, hOut2, hIn2A, hIn2B,
          hVal2A, hVal2B, hMatch2A, hMatch2B, hSum2⟩ :=
          apply_G7_two_runs hT ih v hndBv hrestB_even hBv_cs S1A S1B hS1_v.1 hS1_v.2
            (fun b hb x hx => (hS1_Bv b hb x hx).1) (fun b hb x hx => (hS1_Bv b hb x hx).2)
        have hlu_outA : ∀ l ∈ lu, inComps G u Au l = false := by
          intro l hl; rw [Bool.eq_false_iff]; intro hin
          obtain ⟨a, ha, hla⟩ := (inComps_iff G u Au l).mp hin
          have hl_info := mem_leafNeighborsEdge.mp hl
          have hle := comp_unique_neighbor hT (mem_nontrivNeighborsEdge.mp ha).1 hla hl_info.1
          subst hle; have := (mem_nontrivNeighborsEdge.mp ha).2.1; omega
        have huv_ne : u ≠ v := G.ne_of_adj huv
        have hlu_outB : ∀ l ∈ lu, inComps G v Bv l = false := by
          intro l hl; rw [Bool.eq_false_iff]; intro hin
          obtain ⟨b, hb, hlb⟩ := (inComps_iff G v Bv l).mp hin
          have hl_info := mem_leafNeighborsEdge.mp hl
          have hb_info := mem_nontrivNeighborsEdge.mp hb
          exact comp_edge_disjoint hT huv l
            ⟨comp_walkOn_mem (comp_self (G.symm huv)) (.cons (by simp [huv_ne]) hl_info.1 (.nil (by simp [hl_info.2.2]))),
             comp_sub_edge hT (G.symm huv) hb_info.1 hb_info.2.2 hlb⟩
        have hlv_outA : ∀ l ∈ lv, inComps G u Au l = false := by
          intro l hl; rw [Bool.eq_false_iff]; intro hin
          obtain ⟨a, ha, hla⟩ := (inComps_iff G u Au l).mp hin
          have hl_info := mem_leafNeighborsEdge.mp hl
          have ha_info := mem_nontrivNeighborsEdge.mp ha
          exact comp_edge_disjoint hT huv l
            ⟨comp_sub_edge hT huv ha_info.1 ha_info.2.2 hla,
             comp_walkOn_mem (comp_self huv) (.cons (by simp [huv_ne.symm]) hl_info.1 (.nil (by simp [hl_info.2.2])))⟩
        have hlv_outB : ∀ l ∈ lv, inComps G v Bv l = false := by
          intro l hl; rw [Bool.eq_false_iff]; intro hin
          obtain ⟨b, hb, hlb⟩ := (inComps_iff G v Bv l).mp hin
          have hl_info := mem_leafNeighborsEdge.mp hl
          have hle := comp_unique_neighbor hT (mem_nontrivNeighborsEdge.mp hb).1 hlb hl_info.1
          subst hle; have := (mem_nontrivNeighborsEdge.mp hb).2.1; omega
        have hCombine : ∀ (S1 S2 : Fin n → Bool) (cu cv : List (CompData G)),
            Reach G S₀ S2 →
            (∀ x, inComps G u (a₁ :: a₂ :: a₃ :: restA) x = false → S1 x = S₀ x) →
            (∀ x, inComps G v (b₁ :: b₂ :: b₃ :: restB) x = false → S2 x = S1 x) →
            (∀ x, inAnyComp cu x = inComps G u (a₁ :: a₂ :: a₃ :: restA) x) →
            (∀ x, inAnyComp cv x = inComps G v (b₁ :: b₂ :: b₃ :: restB) x) →
            CompListValid cu → CompListValid cv →
            (∀ d ∈ cu, ∀ a : Fin d.m, S1 (d.emb.toFun a) = !(d.hole a)) →
            (∀ d ∈ cv, ∀ a : Fin d.m, S2 (d.emb.toFun a) = !(d.hole a)) →
            lu.length + lv.length + sumNat (cu.map (fun d => card d.target)) +
              sumNat (cv.map (fun d => card d.target)) ≤ Fs2 G u v := by
          intro S1 S2 cu cv hr hO1 hO2 hIA hIB hVA hVB hMA hMB
          have hIA' : ∀ x, inAnyComp cu x = inComps G u Au x := fun x => by rw [hIA x, hAu_eq]
          have hIB' : ∀ x, inAnyComp cv x = inComps G v Bv x := fun x => by rw [hIB x, hBv_eq]
          have hAu_disj_Bv : ∀ x, inComps G u Au x = true → inComps G v Bv x = false := by
            intro x hx; rw [Bool.eq_false_iff]; intro hxB; exact Bool.noConfusion ((hBv_disj_Au x hxB).symm.trans hx)
          apply edge_combine_bound hT huv hr cu cv hVA hVB hIA' hIB'
          · intro d hd a
            have hmem : inComps G u Au (d.emb.toFun a) = true := by
              rw [← hIA']; simp only [inAnyComp, List.any_eq_true]; exact ⟨d, hd, d.emb.inSet_toFun a⟩
            rw [hO2 _ (hBv_eq ▸ hAu_disj_Bv _ hmem)]; exact hMA d hd a
          · exact hMB
          · rw [hO2 u (hBv_eq ▸ hu_outB), hO1 u (by rw [← hAu_eq]; exact inComps_r_false G u Au), hS0_u]
          · rw [hO2 v (hBv_eq ▸ inComps_r_false G v Bv), hO1 v hv_outA, hS0_v]
          · intro l hl; rw [hO2 l (hBv_eq ▸ hlu_outB l hl), hO1 l (hAu_eq ▸ hlu_outA l hl), hlu_sub l hl]
          · intro l hl; rw [hO2 l (hBv_eq ▸ hlv_outB l hl), hO1 l (hAu_eq ▸ hlv_outA l hl), hlv_sub l hl]
        have hA := hCombine S1A S2A compsuA compsvA (hr1A.trans hr2A)
          (fun x hx => (hOut1 x hx).1) (fun x hx => (hOut2 x hx).1) hIn1A hIn2A hVal1A hVal2A hMatch1A hMatch2A
        have hB := hCombine S1B S2B compsuB compsvB (hr1B.trans hr2B)
          (fun x hx => (hOut1 x hx).2) (fun x hx => (hOut2 x hx).2) hIn1B hIn2B hVal1B hVal2B hMatch1B hMatch2B
        have halpha := alpha_le_at_edge hT huv
        have hAu_sum : sumNat (Au.map (fun a => alpha (induceGraph G (comp G u a)))) =
            alpha (induceGraph G (comp G u a₁)) + alpha (induceGraph G (comp G u a₂)) +
            alpha (induceGraph G (comp G u a₃)) +
            sumNat (restA.map (fun a => alpha (induceGraph G (comp G u a)))) := by
          rw [hAu_eq]; simp only [List.map_cons, sumNat_cons]; omega
        have hBv_sum : sumNat (Bv.map (fun b => alpha (induceGraph G (comp G v b)))) =
            alpha (induceGraph G (comp G v b₁)) + alpha (induceGraph G (comp G v b₂)) +
            alpha (induceGraph G (comp G v b₃)) +
            sumNat (restB.map (fun b => alpha (induceGraph G (comp G v b)))) := by
          rw [hBv_eq]; simp only [List.map_cons, sumNat_cons]; omega
        have h1le_a1 : 1 ≤ alpha (induceGraph G (comp G u a₁)) := by
          obtain ⟨a, _⟩ := exists_induceEmb_toFun G (comp_self (hAu_cs a₁ List.mem_cons_self).1)
          have hIa : IsIndep (induceGraph G (comp G u a₁)) (singleton a) := by
            intro x y hxy ⟨hx, hy⟩; simp only [singleton, decide_eq_true_eq] at hx hy; subst hx hy; exact (induceGraph G _).loopless _ hxy
          have hc : card (singleton a) = 1 := countP_singleton_eq_one a
          rw [← hc]; exact le_alpha_of_indep hIa
        have h1le_b1 : 1 ≤ alpha (induceGraph G (comp G v b₁)) := by
          obtain ⟨a, _⟩ := exists_induceEmb_toFun G (comp_self (hBv_cs b₁ List.mem_cons_self).1)
          have hIa : IsIndep (induceGraph G (comp G v b₁)) (singleton a) := by
            intro x y hxy ⟨hx, hy⟩; simp only [singleton, decide_eq_true_eq] at hx hy; subst hx hy; exact (induceGraph G _).loopless _ hxy
          have hc : card (singleton a) = 1 := countP_singleton_eq_one a
          rw [← hc]; exact le_alpha_of_indep hIa
        rw [sumNat_map_add_one] at hSum1 hSum2
        dsimp only [lu, lv, Au, Bv] at *
        by_cases h0 : (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0 <;>
          simp only [h0, ↓reduceIte] at halpha <;> omega
  -- Dispatch all 4 parity combinations:
  intro u v huv
  by_cases htu_even : (nontrivNeighborsEdge G u v).length % 2 = 0
  · exact hD2_even_left u v huv htu_even
  · by_cases htv_even : (nontrivNeighborsEdge G v u).length % 2 = 0
    · rw [Fs2_symm G u v]; exact hD2_even_left v u (G.symm huv) htv_even
    · exact hD2_odd_odd u v huv (by omega) (by omega)

/-! ## Part 2: Proof of `(P₃)` (`2 * Fs1 G r ≥ alpha G - 1`) for `n ≥ 4` -/

/-- Vertex-combine lemma: when `S r = false` and `comps` covers `nontrivNeighbors G r`,
    all leaves `ls = leafNeighbors G r` with `S l = true` stay isolated alongside `comps`. -/
private theorem vertex_combine_bound {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r : Fin n} {H S : Fin n → Bool} (hreach : Reach G (initCfg H) S)
    (comps : List (CompData G)) (hval : CompListValid comps)
    (hI : ∀ x, inAnyComp comps x = inComps G r (nontrivNeighbors G r) x)
    (hM : ∀ d ∈ comps, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a))
    (hSr : S r = false) (hL : ∀ l ∈ leafNeighbors G r, S l = true) :
    (leafNeighbors G r).length + sumNat (comps.map (fun d => card d.target)) ≤ Fs G H := by
  let ls := leafNeighbors G r
  let Cr := nontrivNeighbors G r
  have hiso : ∀ x y, inAnyComp comps x = false → S x = true → G.adj x y →
      S y = false ∧ inAnyComp comps y = false := by
    intro x y hxOut hxS hxy
    rw [hI] at hxOut
    have hxr : x ≠ r := fun h => by rw [h, hSr] at hxS; exact Bool.noConfusion hxS
    obtain ⟨c, hrc, hxc⟩ := comp_cover hT hxr
    have hdeg := deg_pos_of_adj (G.symm hrc)
    have hc_deg1 : G.deg c = 1 := by
      by_cases hd1 : G.deg c = 1
      · exact hd1
      · exfalso
        have hm : c ∈ Cr := mem_nontrivNeighbors.mpr ⟨hrc, by omega⟩
        have hin : inComps G r Cr x = true := (inComps_iff G r Cr x).mpr ⟨c, hm, hxc⟩
        rw [hxOut] at hin; exact Bool.noConfusion hin
    have hxc_eq := comp_eq_singleton_of_deg_one hrc hc_deg1 x hxc
    subst hxc_eq
    obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff x).mp hc_deg1
    have hyr : y = r := (huniq y hxy).trans (huniq r (G.symm hrc)).symm
    subst hyr
    exact ⟨hSr, by rw [hI, inComps_r_false]⟩
  have hle := le_Fs_of_combine_isolated hreach comps hval hM hiso
  have hsub : ∀ l ∈ ls, (!inAnyComp comps l && S l) = true := by
    intro l hl
    have hl_info := mem_leafNeighbors.mp hl
    have hl_out : inComps G r Cr l = false := by
      rw [Bool.eq_false_iff]; intro hin
      obtain ⟨c, hc, hlc⟩ := (inComps_iff G r Cr l).mp hin
      have hle_eq := comp_unique_neighbor hT (mem_nontrivNeighbors.mp hc).1 hlc hl_info.1
      subst hle_eq; have := (mem_nontrivNeighbors.mp hc).2; omega
    dsimp only [Cr] at hl_out
    simp only [hI l, hl_out, hL l hl, Bool.not_false, Bool.and_self]
  have hcnt := countP_ge_length_of_subset (fun w => !inAnyComp comps w && S w) ls (nodup_leafNeighbors G r) hsub
  dsimp only [ls] at hcnt
  omega

/-- Single-nontrivial-neighbor combine lemma at `r` when `Cr = [c₁]` and `S c₁ = false`,
    covering `cD` on `Dk = nontrivNeighborsEdge G c₁ r` and arbitrary `pegs` outside `cD`. -/
private theorem vertex_c1_combine_bound {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r c₁ : Fin n} (hrc1 : G.adj r c₁) (hCr : nontrivNeighbors G r = [c₁])
    {H S : Fin n → Bool} (hreach : Reach G (initCfg H) S)
    (cD : List (CompData G)) (hval : CompListValid cD)
    (hI : ∀ x, inAnyComp cD x = inComps G c₁ (nontrivNeighborsEdge G c₁ r) x)
    (hM : ∀ d ∈ cD, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a))
    (hSc1 : S c₁ = false)
    (hSr_ok : ∀ l ∈ leafNeighbors G r, ¬ (S r = true ∧ S l = true))
    (pegs : List (Fin n)) (hnd : pegs.Nodup)
    (hpegs : ∀ p ∈ pegs, inAnyComp cD p = false ∧ S p = true) :
    pegs.length + sumNat (cD.map (fun d => card d.target)) ≤ Fs G H := by
  let ls := leafNeighbors G r
  let Dk := nontrivNeighborsEdge G c₁ r
  have hc1_deg : 2 ≤ G.deg c₁ :=
    (mem_nontrivNeighbors.mp (by rw [hCr]; exact List.mem_cons_self)).2
  have hc1_out : inAnyComp cD c₁ = false := by rw [hI, inComps_r_false]
  have hr_out : inAnyComp cD r = false := by
    rw [hI, Bool.eq_false_iff]; intro hin
    obtain ⟨d, hd, hrd⟩ := (inComps_iff G c₁ Dk r).mp hin
    have hd_info := mem_nontrivNeighborsEdge.mp hd
    exact hd_info.2.2 (comp_unique hT hd_info.1 (G.symm hrc1) hrd (comp_self (G.symm hrc1)))
  have hiso : ∀ x y, inAnyComp cD x = false → S x = true → G.adj x y →
      S y = false ∧ inAnyComp cD y = false := by
    intro x y hxOut hxS hxy
    rw [hI] at hxOut
    have hxc1 : x ≠ c₁ := fun h => by rw [h, hSc1] at hxS; exact Bool.noConfusion hxS
    by_cases hxr : x = r
    · have hxy' : G.adj r y := hxr ▸ hxy
      have hyr : y ≠ r := (G.ne_of_adj hxy').symm
      obtain ⟨c, hrc, hyc⟩ := comp_cover hT hyr
      have hdc := deg_pos_of_adj (G.symm hrc)
      by_cases hd1 : G.deg c = 1
      · have hm : c ∈ leafNeighbors G r := mem_leafNeighbors.mpr ⟨hrc, hd1⟩
        have hyc_eq := comp_eq_singleton_of_deg_one hrc hd1 y hyc
        subst hyc_eq
        have hyS : S y = false := by
          cases hSy : S y
          · rfl
          · exfalso; exact hSr_ok y hm ⟨hxr ▸ hxS, hSy⟩
        have hy_out : inAnyComp cD y = false := by
          rw [hI, Bool.eq_false_iff]; intro hin
          obtain ⟨d, hd, hyd⟩ := (inComps_iff G c₁ Dk y).mp hin
          have hd_info := mem_nontrivNeighborsEdge.mp hd
          have hy_c1 : comp G r c₁ y = true :=
            comp_sub_edge hT (G.symm hrc1) hd_info.1 hd_info.2.2 hyd
          have hy_l : comp G r y y = true := comp_self hrc
          have heq := comp_unique hT hrc1 hrc hy_c1 hy_l
          rw [heq] at hc1_deg; omega
        exact ⟨hyS, hy_out⟩
      · have hm : c ∈ nontrivNeighbors G r := mem_nontrivNeighbors.mpr ⟨hrc, by omega⟩
        rw [hCr, List.mem_singleton] at hm
        have hyc1 : y = c₁ := comp_unique_neighbor hT hrc1 (hm ▸ hyc) hxy'
        rw [hyc1]; exact ⟨hSc1, hc1_out⟩
    · obtain ⟨c, hrc, hxc⟩ := comp_cover hT hxr
      have hdc := deg_pos_of_adj (G.symm hrc)
      by_cases hd1 : G.deg c = 1
      · have hm : c ∈ leafNeighbors G r := mem_leafNeighbors.mpr ⟨hrc, hd1⟩
        have hxc_eq := comp_eq_singleton_of_deg_one hrc hd1 x hxc
        subst hxc_eq
        obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff x).mp hd1
        have hyr : y = r := (huniq y hxy).trans (huniq r (G.symm hrc)).symm
        have hyS : S r = false := by
          cases hSr' : S r
          · rfl
          · exfalso; exact hSr_ok x hm ⟨hSr', hxS⟩
        rw [hyr]; exact ⟨hyS, hr_out⟩
      · have hm : c ∈ nontrivNeighbors G r := mem_nontrivNeighbors.mpr ⟨hrc, by omega⟩
        rw [hCr, List.mem_singleton] at hm
        have hxc1_comp : comp G r c₁ x = true := hm ▸ hxc
        obtain ⟨d, hc1d, hxd⟩ := comp_cover hT hxc1
        have hdr : d ≠ r := fun h => comp_edge_disjoint hT hrc1 x ⟨h ▸ hxd, hxc1_comp⟩
        have hdd := deg_pos_of_adj (G.symm hc1d)
        have hd_deg1 : G.deg d = 1 := by
          by_cases hd1' : G.deg d = 1
          · exact hd1'
          · exfalso
            have hd_mem : d ∈ Dk := mem_nontrivNeighborsEdge.mpr ⟨hc1d, by omega, hdr⟩
            have hin : inComps G c₁ Dk x = true := (inComps_iff G c₁ Dk x).mpr ⟨d, hd_mem, hxd⟩
            rw [hxOut] at hin; exact Bool.noConfusion hin
        have hxd_eq := comp_eq_singleton_of_deg_one hc1d hd_deg1 x hxd
        subst hxd_eq
        obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff x).mp hd_deg1
        have hyc1 : y = c₁ := (huniq y hxy).trans (huniq c₁ (G.symm hc1d)).symm
        rw [hyc1]; exact ⟨hSc1, hc1_out⟩
  have hle := le_Fs_of_combine_isolated hreach cD hval hM hiso
  have hcnt := countP_ge_length_of_subset (fun w => !inAnyComp cD w && S w) pegs hnd
    (fun p hp => by have ⟨h1, h2⟩ := hpegs p hp; simp [h1, h2])
  omega

/-- Two-step `c₁ - d₁` chain combine lemma when `Cr = [c₁]`, `ly = []`, `Dk = [d₁]`,
    and `S c₁ = false`, `S d₁ = false`, covering `cE` on `Ek = nontrivNeighborsEdge G d₁ c₁`. -/
private theorem vertex_d1_combine_bound {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r c₁ d₁ : Fin n} (hrc1 : G.adj r c₁) (hc1d1 : G.adj c₁ d₁)
    (hCr : nontrivNeighbors G r = [c₁])
    (hly : leafNeighborsEdge G c₁ r = []) (hDk : nontrivNeighborsEdge G c₁ r = [d₁])
    {H S : Fin n → Bool} (hreach : Reach G (initCfg H) S)
    (cE : List (CompData G)) (hval : CompListValid cE)
    (hI : ∀ x, inAnyComp cE x = inComps G d₁ (nontrivNeighborsEdge G d₁ c₁) x)
    (hM : ∀ d ∈ cE, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a))
    (hSc1_ok : S c₁ = false ∨ (S r = false ∧ S d₁ = false)) (hSd1 : S d₁ = false)
    (hSr_ok : ∀ l ∈ leafNeighbors G r, ¬ (S r = true ∧ S l = true))
    (pegs : List (Fin n)) (hnd : pegs.Nodup)
    (hpegs : ∀ p ∈ pegs, inAnyComp cE p = false ∧ S p = true) :
    pegs.length + sumNat (cE.map (fun d => card d.target)) ≤ Fs G H := by
  let Ek := nontrivNeighborsEdge G d₁ c₁
  have hc1_deg : 2 ≤ G.deg c₁ :=
    (mem_nontrivNeighbors.mp (by rw [hCr]; exact List.mem_cons_self)).2
  have hc1_out : inAnyComp cE c₁ = false := by
    rw [hI, Bool.eq_false_iff]; intro hin
    obtain ⟨e, he, hc1e⟩ := (inComps_iff G d₁ Ek c₁).mp hin
    have he_info := mem_nontrivNeighborsEdge.mp he
    exact he_info.2.2 (comp_unique hT he_info.1 (G.symm hc1d1) hc1e (comp_self (G.symm hc1d1)))
  have hd1_out : inAnyComp cE d₁ = false := by rw [hI, inComps_r_false]
  have hr_out : inAnyComp cE r = false := by
    rw [hI, Bool.eq_false_iff]; intro hin
    obtain ⟨e, he, hre⟩ := (inComps_iff G d₁ Ek r).mp hin
    have he_info := mem_nontrivNeighborsEdge.mp he
    have hr_c1 : comp G c₁ d₁ r = true := comp_sub_edge hT (G.symm hc1d1) he_info.1 he_info.2.2 hre
    have hd1_ne_r : d₁ ≠ r := (mem_nontrivNeighborsEdge.mp (hDk ▸ List.mem_cons_self)).2.2
    exact comp_edge_disjoint hT hrc1 r ⟨comp_self (G.symm hrc1),
      comp_sub_edge hT (G.symm hrc1) hc1d1 hd1_ne_r hr_c1⟩
  have hiso : ∀ x y, inAnyComp cE x = false → S x = true → G.adj x y →
      S y = false ∧ inAnyComp cE y = false := by
    intro x y hxOut hxS hxy
    rw [hI] at hxOut
    have hxd1 : x ≠ d₁ := fun h => by rw [h, hSd1] at hxS; exact Bool.noConfusion hxS
    by_cases hxc1 : x = c₁
    · have hxy' : G.adj c₁ y := hxc1 ▸ hxy
      have hSr_Sd1 : S r = false ∧ S d₁ = false := by
        rcases hSc1_ok with h | h
        · rw [hxc1] at hxS; rw [h] at hxS; exact absurd hxS Bool.noConfusion
        · exact h
      have hyc1 : y ≠ c₁ := (G.ne_of_adj hxy').symm
      obtain ⟨d, hc1d, hyd⟩ := comp_cover hT hyc1
      by_cases hdr : d = r
      · have hyr : y = r := comp_unique_neighbor hT (G.symm hrc1) (hdr ▸ hyd) hxy'
        rw [hyr]; exact ⟨hSr_Sd1.1, hr_out⟩
      · have hdd := deg_pos_of_adj (G.symm hc1d)
        have hdd1 : d = d₁ := by
          by_cases hd1' : G.deg d = 1
          · have hm : d ∈ leafNeighborsEdge G c₁ r := mem_leafNeighborsEdge.mpr ⟨hc1d, hd1', hdr⟩
            rw [hly] at hm; simp at hm
          · have hm : d ∈ nontrivNeighborsEdge G c₁ r := mem_nontrivNeighborsEdge.mpr ⟨hc1d, by omega, hdr⟩
            rw [hDk] at hm; exact List.mem_singleton.mp hm
        have hyd1 : y = d₁ := comp_unique_neighbor hT hc1d1 (hdd1 ▸ hyd) hxy'
        rw [hyd1]; exact ⟨hSd1, hd1_out⟩
    · by_cases hxr : x = r
      · have hxy' : G.adj r y := hxr ▸ hxy
        have hyr : y ≠ r := (G.ne_of_adj hxy').symm
        obtain ⟨c, hrc, hyc⟩ := comp_cover hT hyr
        have hdc := deg_pos_of_adj (G.symm hrc)
        by_cases hd1 : G.deg c = 1
        · have hm : c ∈ leafNeighbors G r := mem_leafNeighbors.mpr ⟨hrc, hd1⟩
          have hyc_eq := comp_eq_singleton_of_deg_one hrc hd1 y hyc
          subst hyc_eq
          have hyS : S y = false := by
            cases hSy : S y
            · rfl
            · exfalso; exact hSr_ok y hm ⟨hxr ▸ hxS, hSy⟩
          have hy_out : inAnyComp cE y = false := by
            rw [hI, Bool.eq_false_iff]; intro hin
            obtain ⟨e, he, hye⟩ := (inComps_iff G d₁ Ek y).mp hin
            have he_info := mem_nontrivNeighborsEdge.mp he
            have hd1_ne_r : d₁ ≠ r := (mem_nontrivNeighborsEdge.mp (hDk ▸ List.mem_cons_self)).2.2
            have hy_c1 : comp G c₁ d₁ y = true := comp_sub_edge hT (G.symm hc1d1) he_info.1 he_info.2.2 hye
            have hy_rc1 : comp G r c₁ y = true := comp_sub_edge hT (G.symm hrc1) hc1d1 hd1_ne_r hy_c1
            have heq := comp_unique hT hrc1 hrc hy_rc1 (comp_self hrc)
            rw [heq] at hc1_deg; omega
          exact ⟨hyS, hy_out⟩
        · have hm : c ∈ nontrivNeighbors G r := mem_nontrivNeighbors.mpr ⟨hrc, by omega⟩
          rw [hCr, List.mem_singleton] at hm
          have hyc1 : y = c₁ := comp_unique_neighbor hT hrc1 (hm ▸ hyc) hxy'
          have hSc1' : S c₁ = false := by
            rcases hSc1_ok with h | ⟨hSr', _⟩
            · exact h
            · rw [hxr] at hxS; rw [hSr'] at hxS; exact absurd hxS Bool.noConfusion
          rw [hyc1]; exact ⟨hSc1', hc1_out⟩
      · obtain ⟨c, hrc, hxc⟩ := comp_cover hT hxr
        have hdc := deg_pos_of_adj (G.symm hrc)
        by_cases hd1 : G.deg c = 1
        · have hm : c ∈ leafNeighbors G r := mem_leafNeighbors.mpr ⟨hrc, hd1⟩
          have hxc_eq := comp_eq_singleton_of_deg_one hrc hd1 x hxc
          subst hxc_eq
          obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff x).mp hd1
          have hyr : y = r := (huniq y hxy).trans (huniq r (G.symm hrc)).symm
          have hyS : S r = false := by
            cases hSr' : S r
            · rfl
            · exfalso; exact hSr_ok x hm ⟨hSr', hxS⟩
          rw [hyr]; exact ⟨hyS, hr_out⟩
        · have hm : c ∈ nontrivNeighbors G r := mem_nontrivNeighbors.mpr ⟨hrc, by omega⟩
          rw [hCr, List.mem_singleton] at hm
          have hxc1_comp : comp G r c₁ x = true := hm ▸ hxc
          obtain ⟨d, hc1d, hxd⟩ := comp_cover hT hxc1
          have hdr : d ≠ r := fun h => comp_edge_disjoint hT hrc1 x ⟨h ▸ hxd, hxc1_comp⟩
          have hdd := deg_pos_of_adj (G.symm hc1d)
          have hdd1 : d = d₁ := by
            by_cases hd1' : G.deg d = 1
            · have hm' : d ∈ leafNeighborsEdge G c₁ r := mem_leafNeighborsEdge.mpr ⟨hc1d, hd1', hdr⟩
              rw [hly] at hm'; simp at hm'
            · have hm' : d ∈ nontrivNeighborsEdge G c₁ r := mem_nontrivNeighborsEdge.mpr ⟨hc1d, by omega, hdr⟩
              rw [hDk] at hm'; exact List.mem_singleton.mp hm'
          have hxd1_comp : comp G c₁ d₁ x = true := hdd1 ▸ hxd
          obtain ⟨e, hd1e, hxe⟩ := comp_cover hT hxd1
          have hec1 : e ≠ c₁ := fun h => comp_edge_disjoint hT hc1d1 x ⟨h ▸ hxe, hxd1_comp⟩
          have hee := deg_pos_of_adj (G.symm hd1e)
          have he_deg1 : G.deg e = 1 := by
            by_cases he1 : G.deg e = 1
            · exact he1
            · exfalso
              have hm'' : e ∈ Ek := mem_nontrivNeighborsEdge.mpr ⟨hd1e, by omega, hec1⟩
              have hin : inComps G d₁ Ek x = true := (inComps_iff G d₁ Ek x).mpr ⟨e, hm'', hxe⟩
              rw [hxOut] at hin; exact Bool.noConfusion hin
          have hxe_eq := comp_eq_singleton_of_deg_one hd1e he_deg1 x hxe
          subst hxe_eq
          obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff x).mp he_deg1
          have hyd1 : y = d₁ := (huniq y hxy).trans (huniq d₁ (G.symm hd1e)).symm
          rw [hyd1]; exact ⟨hSd1, hd1_out⟩
  have hle := le_Fs_of_combine_isolated hreach cE hval hM hiso
  have hcnt := countP_ge_length_of_subset (fun w => !inAnyComp cE w && S w) pegs hnd
    (fun p hp => by have ⟨h1, h2⟩ := hpegs p hp; simp [h1, h2])
  omega

/-- Strong `(P₃)` at a vertex `r` with NO leaf neighbors (`s_r = 0`): `2 * Fs1 G r ≥ alpha G`. -/
private theorem prove_P3_no_leaf {n : Nat} (hn : 4 ≤ n) {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    {r : Fin n} (hsr0 : (leafNeighbors G r).length = 0) :
    2 * Fs1 G r ≥ alpha G := by
  let Cr := nontrivNeighbors G r
  have hCr_cs : ∀ c ∈ Cr, G.adj r c ∧ 2 ≤ G.deg c := fun c hc =>
    ⟨(mem_nontrivNeighbors.mp hc).1, (mem_nontrivNeighbors.mp hc).2⟩
  have hpos_r := leafNeighbors_add_nontriv_pos hT (by omega) r
  have hCr_pos : 1 ≤ Cr.length := by dsimp only [Cr]; omega
  let S₀ := initCfg (singleton r)
  have hS0_r : S₀ r = false := initCfg_eq_false (singleton_self r)
  have hS0_Cr : ∀ c ∈ Cr, ∀ x, comp G r c x = true → S₀ x = true := fun _ _ x hx =>
    initCfg_eq_true (singleton_ne (comp_ne_r hx))
  have hls_nil : leafNeighbors G r = [] := List.eq_nil_of_length_eq_zero hsr0
  by_cases htr_even : Cr.length % 2 = 0
  · -- Case 1: t_r ≥ 2 even -> G1 pairing gives 2 * Fs1 ≥ ∑ (α(C_i) + 1) ≥ α(T) + 1
    have htr2 : 2 ≤ Cr.length := by omega
    obtain ⟨SA, SB, compsA, compsB, hrA, hrB, hOut, hInA, hInB,
      hValA, hValB, hMatchA, hMatchB, hSum⟩ :=
      pairEven_sum_bound hT r Cr (nodup_nontrivNeighbors G r) htr_even
        (fun c hc => (hCr_cs c hc).1) (ihPairedList hT ih hCr_cs) S₀ hS0_r hS0_Cr
    have hA := vertex_combine_bound hT hrA compsA hValA hInA hMatchA
      ((hOut r (inComps_r_false G r Cr)).1.trans hS0_r) (fun l hl => by rw [hls_nil] at hl; simp at hl)
    have hB := vertex_combine_bound hT hrB compsB hValB hInB hMatchB
      ((hOut r (inComps_r_false G r Cr)).2.trans hS0_r) (fun l hl => by rw [hls_nil] at hl; simp at hl)
    have halpha := alpha_le_at_vertex hT r
    simp only [hsr0, ↓reduceIte] at halpha
    rw [hls_nil, List.length_nil, Nat.zero_add] at hA hB
    rw [sumNat_map_add_one] at hSum
    dsimp only [Cr, Fs1] at *
    omega
  · by_cases htr3 : 3 ≤ Cr.length
    · -- Case 2: t_r ≥ 3 odd -> G7 + (⋄₂) on C₁ + (P₂) on C₂..C_t
      obtain ⟨c₁, c₂, c₃, rest, hCr_eq⟩ := exists_three_of_len_ge_three (show 3 ≤ Cr.length from htr3)
      have hndCr : (c₁ :: c₂ :: c₃ :: rest).Nodup := hCr_eq ▸ nodup_nontrivNeighbors G r
      have hrest_even : rest.length % 2 = 0 := by
        have hlen : Cr.length = rest.length + 3 := by rw [hCr_eq]; simp
        dsimp only [Cr] at hlen htr_even; rw [hlen] at htr_even; omega
      have hCr_cs' : ∀ c ∈ c₁ :: c₂ :: c₃ :: rest, G.adj r c ∧ 2 ≤ G.deg c :=
        fun c hc => hCr_cs c (hCr_eq ▸ hc)
      obtain ⟨SA, SB, compsA, compsB, hrA, hrB, hOut, hInA, hInB,
        hValA, hValB, hMatchA, hMatchB, hSum⟩ :=
        apply_G7_even_tail hT ih r hndCr hrest_even hCr_cs' S₀ hS0_r
          (fun c hc x hx => hS0_Cr c (hCr_eq ▸ hc) x hx)
      have hA := vertex_combine_bound hT hrA compsA hValA (fun x => by dsimp only [Cr] at hCr_eq; rw [hInA x, ← hCr_eq]) hMatchA
        ((hOut r (by rw [← hCr_eq]; exact inComps_r_false G r Cr)).1.trans hS0_r) (fun l hl => by rw [hls_nil] at hl; simp at hl)
      have hB := vertex_combine_bound hT hrB compsB hValB (fun x => by dsimp only [Cr] at hCr_eq; rw [hInB x, ← hCr_eq]) hMatchB
        ((hOut r (by rw [← hCr_eq]; exact inComps_r_false G r Cr)).2.trans hS0_r) (fun l hl => by rw [hls_nil] at hl; simp at hl)
      have halpha := alpha_le_at_vertex hT r
      simp only [hsr0, ↓reduceIte] at halpha
      rw [hls_nil, List.length_nil, Nat.zero_add] at hA hB
      rw [sumNat_map_add_one] at hSum
      have hCr_sum : sumNat (Cr.map (fun c => alpha (induceGraph G (comp G r c)))) =
          alpha (induceGraph G (comp G r c₁)) + alpha (induceGraph G (comp G r c₂)) +
          alpha (induceGraph G (comp G r c₃)) +
          sumNat (rest.map (fun c => alpha (induceGraph G (comp G r c)))) := by
        rw [hCr_eq]; simp only [List.map_cons, sumNat_cons]; omega
      have h1le_c1 : 1 ≤ alpha (induceGraph G (comp G r c₁)) := by
        obtain ⟨a, _⟩ := exists_induceEmb_toFun G (comp_self (hCr_cs c₁ (hCr_eq ▸ List.mem_cons_self)).1)
        have hIa : IsIndep (induceGraph G (comp G r c₁)) (singleton a) := by
          intro x y hxy ⟨hx, hy⟩; simp only [singleton, decide_eq_true_eq] at hx hy; subst hx hy; exact (induceGraph G _).loopless _ hxy
        have hc : card (singleton a) = 1 := countP_singleton_eq_one a
        rw [← hc]; exact le_alpha_of_indep hIa
      dsimp only [Cr, Fs1] at *
      omega
    · -- Case 3: t_r = 1, s_r = 0 (`r` is a leaf!)
      have htr1 : Cr.length = 1 := by omega
      obtain ⟨c₁, hCr_eq⟩ := exists_eq_singleton_of_len_one (show Cr.length = 1 from htr1)
      have hc1_info := hCr_cs c₁ (by rw [hCr_eq]; exact List.mem_cons_self)
      have hrc1 : G.adj r c₁ := hc1_info.1
      have hc1_deg : 2 ≤ G.deg c₁ := hc1_info.2
      let ly := leafNeighborsEdge G c₁ r
      let Dk := nontrivNeighborsEdge G c₁ r
      have hDk_cs : ∀ d ∈ Dk, G.adj c₁ d ∧ 2 ≤ G.deg d := fun d hd =>
        ⟨(mem_nontrivNeighborsEdge.mp hd).1, (mem_nontrivNeighborsEdge.mp hd).2.1⟩
      have halpha_r := alpha_deg1_vertex_le hT hrc1 hls_nil hCr_eq
      have hS0_c1 : S₀ c₁ = true := initCfg_eq_true (singleton_ne (G.ne_of_adj hrc1).symm)
      have hS0_ly : ∀ y ∈ ly, S₀ y = true := fun y hy =>
        initCfg_eq_true (singleton_ne (mem_leafNeighborsEdge.mp hy).2.2)
      have hS0_Dk : ∀ d ∈ Dk, ∀ x, comp G c₁ d x = true → S₀ x = true := fun d hd x hx =>
        hS0_Cr c₁ (by rw [hCr_eq]; exact List.mem_cons_self) x
          (comp_sub_edge hT (G.symm hrc1) (hDk_cs d hd).1 (mem_nontrivNeighborsEdge.mp hd).2.2 hx)
      have hly_outDk : ∀ y ∈ ly, inComps G c₁ Dk y = false := by
        intro y hy; rw [Bool.eq_false_iff]; intro hin
        obtain ⟨d, hd, hyd⟩ := (inComps_iff G c₁ Dk y).mp hin
        have hy_deg1 : G.deg y = 1 := (mem_leafNeighborsEdge.mp hy).2.1
        have hle := comp_unique_neighbor hT (hDk_cs d hd).1 hyd (mem_leafNeighborsEdge.mp hy).1
        subst hle; have := (hDk_cs y hd).2; omega
      have hr_not_ly : r ∉ ly := fun h => (mem_leafNeighborsEdge.mp h).2.2 rfl
      have hr_outDk : inComps G c₁ Dk r = false := by
        rw [Bool.eq_false_iff]; intro hin
        obtain ⟨d, hd, hrd⟩ := (inComps_iff G c₁ Dk r).mp hin
        exact (mem_nontrivNeighborsEdge.mp hd).2.2
          (comp_unique hT (hDk_cs d hd).1 (G.symm hrc1) hrd (comp_self (G.symm hrc1)))
      have hc1_pos := leafNeighborsEdge_add_nontriv_pos (G.symm hrc1) hc1_deg
      by_cases ht1_zero : Dk.length = 0
      · -- 3a: t₁ = 0 -> s₁ ≥ 2 (since n ≥ 4), jump y₁ → c₁ → r
        have hs1_2 : 2 ≤ ly.length := by
          -- If ly.length ≤ 1, then since ly.length + 0 ≥ 1, ly.length = 1 -> ly = [y₁] -> n ≤ 3, contradicting 4 ≤ n!
          by_cases hs1 : 2 ≤ ly.length
          · exact hs1
          · exfalso
            have hc1_pos' := hc1_pos
            dsimp only [ly, Dk] at ht1_zero hc1_pos' hs1
            have hs1_eq : ly.length = 1 := by dsimp only [ly]; omega
            obtain ⟨y₁, hy_eq⟩ := exists_eq_singleton_of_len_one (show ly.length = 1 from hs1_eq)
            have hy1_mem : y₁ ∈ ly := by rw [hy_eq]; exact List.mem_cons_self
            have hy1_info := mem_leafNeighborsEdge.mp hy1_mem
            have hall : ∀ x : Fin n, x = r ∨ x = c₁ ∨ x = y₁ := by
              intro x
              by_cases hxr : x = r
              · exact Or.inl hxr
              · by_cases hxc1 : x = c₁
                · exact Or.inr (Or.inl hxc1)
                · obtain ⟨c, hrc, hxc⟩ := comp_cover hT hxr
                  have hdc := deg_pos_of_adj (G.symm hrc)
                  have hc_eq : c = c₁ := by
                    by_cases hd1 : G.deg c = 1
                    · have hm : c ∈ leafNeighbors G r := mem_leafNeighbors.mpr ⟨hrc, hd1⟩
                      rw [hls_nil] at hm; simp at hm
                    · have hm : c ∈ Cr := mem_nontrivNeighbors.mpr ⟨hrc, by omega⟩
                      rw [hCr_eq] at hm; exact List.mem_singleton.mp hm
                  have hxc1_comp : comp G r c₁ x = true := hc_eq ▸ hxc
                  obtain ⟨d, hc1d, hxd⟩ := comp_cover hT hxc1
                  have hdr : d ≠ r := fun h => comp_edge_disjoint hT hrc1 x ⟨h ▸ hxd, hxc1_comp⟩
                  have hdd := deg_pos_of_adj (G.symm hc1d)
                  have hd_eq : d = y₁ := by
                    by_cases hd1 : G.deg d = 1
                    · have hm : d ∈ ly := mem_leafNeighborsEdge.mpr ⟨hc1d, hd1, hdr⟩
                      rw [hy_eq] at hm; exact List.mem_singleton.mp hm
                    · have hm : d ∈ Dk := mem_nontrivNeighborsEdge.mpr ⟨hc1d, by omega, hdr⟩
                      have hDk_nil : Dk = [] := List.eq_nil_of_length_eq_zero ht1_zero
                      rw [hDk_nil] at hm; simp at hm
                  subst hd_eq
                  exact Or.inr (Or.inr (comp_eq_singleton_of_deg_one hc1d hy1_info.2.1 x hxd))
            have hcnt : n ≤ 3 := by
              have hsub : ∀ x ∈ List.finRange n, (decide (x = r) || decide (x = c₁) || decide (x = y₁)) = true := by
                intro x _; rcases hall x with rfl | rfl | rfl <;> simp
              have hlen : n = (List.finRange n).length := (List.length_finRange).symm
              have hc : (List.finRange n).length = (List.finRange n).countP (fun x => decide (x = r) || decide (x = c₁) || decide (x = y₁)) := by
                rw [List.countP_eq_length.mpr hsub]
              have hc1 := countP_singleton_eq_one r
              have hc2 := countP_singleton_eq_one c₁
              have hc3 := countP_singleton_eq_one y₁
              have hm : (List.finRange n).countP (fun x => decide (x = r) || decide (x = c₁) || decide (x = y₁)) ≤
                  (List.finRange n).countP (fun x => decide (x = r)) +
                  (List.finRange n).countP (fun x => decide (x = c₁)) +
                  (List.finRange n).countP (fun x => decide (x = y₁)) := by
                clear hall hsub hlen hc hc1 hc2 hc3
                induction List.finRange n with
                | nil => simp
                | cons a t ih_l =>
                  simp only [List.countP_cons]
                  cases decide (a = r) <;> cases decide (a = c₁) <;> cases decide (a = y₁) <;> simp <;> omega
              omega
            omega
        have hDk_nil : Dk = [] := List.eq_nil_of_length_eq_zero ht1_zero
        have hly_ne : ly ≠ [] := by intro h; rw [h] at hs1_2; simp at hs1_2
        obtain ⟨y₁, ly', hly_eq⟩ := List.exists_cons_of_ne_nil hly_ne
        have hnd_ly : (y₁ :: ly').Nodup := hly_eq ▸ nodup_leafNeighborsEdge G c₁ r
        have hy1_not_ly' : y₁ ∉ ly' := (List.nodup_cons.mp hnd_ly).1
        have hnd_ly' : ly'.Nodup := (List.nodup_cons.mp hnd_ly).2
        have hy1_mem : y₁ ∈ ly := hly_eq ▸ List.mem_cons_self
        have hy1_info := mem_leafNeighborsEdge.mp hy1_mem
        have hy1_ne_r : y₁ ≠ r := hy1_info.2.2
        have hy1_ne_c1 : y₁ ≠ c₁ := (G.ne_of_adj hy1_info.1).symm
        let S₁ := moveCfg S₀ y₁ c₁ r
        have hr1 : Reach G S₀ S₁ :=
          (Reach.refl S₀).move y₁ c₁ r (G.symm hy1_info.1) (G.symm hrc1)
            (hS0_ly y₁ hy1_mem) hS0_c1 hS0_r
        have hnd_pegs : (r :: ly').Nodup := List.nodup_cons.mpr
          ⟨fun h => hr_not_ly (hly_eq ▸ List.mem_cons_of_mem _ h), hnd_ly'⟩
        have hpegs : ∀ p ∈ r :: ly', inAnyComp ([] : List (CompData G)) p = false ∧ S₁ p = true := by
          intro p hp; refine ⟨rfl, ?_⟩
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hpy
          · exact moveCfg_z S₀ hy1_ne_r (G.ne_of_adj hrc1).symm
          · have hpy_ly : p ∈ ly := hly_eq ▸ List.mem_cons_of_mem _ hpy
            have hp1 : p ≠ y₁ := fun h => hy1_not_ly' (h ▸ hpy)
            have hp2 : p ≠ c₁ := (G.ne_of_adj (mem_leafNeighborsEdge.mp hpy_ly).1).symm
            have hp3 : p ≠ r := (mem_leafNeighborsEdge.mp hpy_ly).2.2
            dsimp [S₁]; rw [moveCfg_other S₀ hp1 hp2 hp3, hS0_ly p hpy_ly]
        have hle := vertex_c1_combine_bound hT hrc1 hCr_eq hr1 [] CompListValid.nil
          (fun x => by dsimp only [Dk] at hDk_nil; simp [hDk_nil]) (fun _ h => by simp at h)
          (moveCfg_y S₀ hy1_ne_c1) (fun l hl => by rw [hls_nil] at hl; simp at hl)
          (r :: ly') hnd_pegs hpegs
        simp only [List.map_nil, sumNat_nil, Nat.add_zero] at hle
        have hlen : (r :: ly').length = ly.length := by rw [hly_eq]; simp
        rw [hlen] at hle
        dsimp only [ly, Dk, Fs1] at *
        rw [hDk_nil] at halpha_r
        simp only [List.map_nil, sumNat_nil, Nat.add_zero] at halpha_r
        omega
      · by_cases ht1_even : Dk.length % 2 = 0
        · -- 3b: t₁ ≥ 2 even -> G2 on (r, c₁; d₁, d₂) + pair restD
          have ht1_2 : 2 ≤ Dk.length := by omega
          obtain ⟨d₁, d₂, restD, hDk_eq⟩ := exists_two_of_len_ge_two (show 2 ≤ Dk.length from ht1_2)
          have hnd_Dk : (d₁ :: d₂ :: restD).Nodup := by rw [← hDk_eq]; exact nodup_nontrivNeighborsEdge G c₁ r
          have hrestD_even : restD.length % 2 = 0 := by
            have hlen : Dk.length = restD.length + 2 := by rw [hDk_eq]; simp
            dsimp only [Dk] at hlen ht1_even; rw [hlen] at ht1_even; omega
          have hDk_cs' : ∀ d ∈ d₁ :: d₂ :: restD, G.adj c₁ d ∧ 2 ≤ G.deg d :=
            fun d hd => hDk_cs d (hDk_eq ▸ hd)
          obtain ⟨SA, SB, compsA, compsB, hrA, hrB, hSA_c1, hSB_c1, hOut, hInA, hInB,
            hValA, hValB, hMA, hMB, hSum⟩ :=
            apply_G2_even_tail hT ih hrc1 hnd_Dk hrestD_even hDk_cs' S₀ hS0_r hS0_c1
              (fun d hd x hx => hS0_Dk d (hDk_eq ▸ hd) x hx)
          have hRun : ∀ (S : Fin n → Bool) (cD : List (CompData G)),
              Reach G S₀ S → S c₁ = false →
              (∀ x, x ≠ c₁ → inComps G c₁ (d₁ :: d₂ :: restD) x = false → S x = S₀ x) →
              (∀ x, inAnyComp cD x = inComps G c₁ (d₁ :: d₂ :: restD) x) →
              CompListValid cD →
              (∀ d ∈ cD, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) →
              ly.length + sumNat (cD.map (fun d => card d.target)) ≤ Fs1 G r := by
            intro S cD hr hSc1 hOD hID hValD hMD
            have hpegs : ∀ p ∈ ly, inAnyComp cD p = false ∧ S p = true := by
              intro p hp
              have hp_c1 : p ≠ c₁ := (G.ne_of_adj (mem_leafNeighborsEdge.mp hp).1).symm
              refine ⟨by rw [hID, ← hDk_eq, hly_outDk p hp], ?_⟩
              rw [hOD p hp_c1 (hDk_eq ▸ hly_outDk p hp), hS0_ly p hp]
            exact vertex_c1_combine_bound hT hrc1 hCr_eq hr cD hValD
              (fun x => by dsimp only [Dk] at hDk_eq; rw [hID x, ← hDk_eq]) hMD hSc1
              (fun l hl => by rw [hls_nil] at hl; simp at hl) ly (nodup_leafNeighborsEdge G c₁ r) hpegs
          have hA := hRun SA compsA hrA hSA_c1 (fun x h1 h2 => (hOut x h1 h2).1) hInA hValA hMA
          have hB := hRun SB compsB hrB hSB_c1 (fun x h1 h2 => (hOut x h1 h2).2) hInB hValB hMB
          rw [sumNat_map_add_one] at hSum
          rw [← hDk_eq] at hSum
          dsimp only [ly, Dk, Fs1] at *
          omega
        · -- 3c: t₁ ≥ 1 odd -> jump d₁ → c₁ → r + pair restD
          have ht1_odd : Dk.length % 2 = 1 := by omega
          have hDk_ne : Dk ≠ [] := by intro h; rw [h] at ht1_zero; exact ht1_zero rfl
          obtain ⟨d₁, restD, hDk_eq⟩ := List.exists_cons_of_ne_nil hDk_ne
          have hnd_Dk : (d₁ :: restD).Nodup := by rw [← hDk_eq]; exact nodup_nontrivNeighborsEdge G c₁ r
          have hrestD_even : restD.length % 2 = 0 := by
            have hlen : Dk.length = restD.length + 1 := by rw [hDk_eq]; simp
            dsimp only [Dk] at hlen ht1_odd; rw [hlen] at ht1_odd; omega
          have hDk_cs' : ∀ d ∈ d₁ :: restD, G.adj c₁ d ∧ 2 ≤ G.deg d :=
            fun d hd => hDk_cs d (hDk_eq ▸ hd)
          obtain ⟨SA, SB, compsA, compsB, hrA, hrB, hSA_r, hSB_r, hSA_c1, hSB_c1,
            hOut, hInA, hInB, hValA, hValB, hMA, hMB, hSum⟩ :=
            apply_jump_even_tail hT ih hrc1 hnd_Dk hrestD_even hDk_cs' S₀ hS0_r hS0_c1
              (fun d hd x hx => hS0_Dk d (hDk_eq ▸ hd) x hx)
          have hRun : ∀ (S : Fin n → Bool) (cD : List (CompData G)),
              Reach G S₀ S → S r = true → S c₁ = false →
              (∀ x, x ≠ r → x ≠ c₁ → inComps G c₁ (d₁ :: restD) x = false → S x = S₀ x) →
              (∀ x, inAnyComp cD x = inComps G c₁ (d₁ :: restD) x) →
              CompListValid cD →
              (∀ d ∈ cD, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) →
              (r :: ly).length + sumNat (cD.map (fun d => card d.target)) ≤ Fs1 G r := by
            intro S cD hr hSr hSc1 hOD hID hValD hMD
            have hpegs : ∀ p ∈ r :: ly, inAnyComp cD p = false ∧ S p = true := by
              intro p hp; simp only [List.mem_cons] at hp
              rcases hp with rfl | hpy
              · exact ⟨by rw [hID, ← hDk_eq, hr_outDk], hSr⟩
              · have hp_r : p ≠ r := (mem_leafNeighborsEdge.mp hpy).2.2
                have hp_c1 : p ≠ c₁ := (G.ne_of_adj (mem_leafNeighborsEdge.mp hpy).1).symm
                refine ⟨by rw [hID, ← hDk_eq, hly_outDk p hpy], ?_⟩
                rw [hOD p hp_r hp_c1 (hDk_eq ▸ hly_outDk p hpy), hS0_ly p hpy]
            exact vertex_c1_combine_bound hT hrc1 hCr_eq hr cD hValD
              (fun x => by dsimp only [Dk] at hDk_eq; rw [hID x, ← hDk_eq]) hMD hSc1
              (fun l hl => by rw [hls_nil] at hl; simp at hl)
              (r :: ly) (List.nodup_cons.mpr ⟨hr_not_ly, nodup_leafNeighborsEdge G c₁ r⟩) hpegs
          have hA := hRun SA compsA hrA hSA_r hSA_c1 (fun x h1 h2 h3 => (hOut x h1 h2 h3).1) hInA hValA hMA
          have hB := hRun SB compsB hrB hSB_r hSB_c1 (fun x h1 h2 h3 => (hOut x h1 h2 h3).2) hInB hValB hMB
          rw [sumNat_map_add_one] at hSum
          simp only [List.length_cons] at hA hB
          have hDk_sum : sumNat (Dk.map (fun d => alpha (induceGraph G (comp G c₁ d)))) =
              alpha (induceGraph G (comp G c₁ d₁)) + sumNat (restD.map (fun d => alpha (induceGraph G (comp G c₁ d)))) := by
            rw [hDk_eq, List.map_cons, sumNat_cons]
          have h1le_d1 : 1 ≤ alpha (induceGraph G (comp G c₁ d₁)) := by
            obtain ⟨a, _⟩ := exists_induceEmb_toFun G (comp_self (hDk_cs d₁ (hDk_eq ▸ List.mem_cons_self)).1)
            have hIa : IsIndep (induceGraph G (comp G c₁ d₁)) (singleton a) := by
              intro x y hxy ⟨hx, hy⟩; simp only [singleton, decide_eq_true_eq] at hx hy; subst hx hy; exact (induceGraph G _).loopless _ hxy
            have hc : card (singleton a) = 1 := countP_singleton_eq_one a
            rw [← hc]; exact le_alpha_of_indep hIa
          dsimp only [ly, Dk] at *
          omega

private theorem prove_P3 {n : Nat} (hn : 4 ≤ n) {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H) :
    ∀ r : Fin n, 2 * Fs1 G r ≥ alpha G - 1 := by
  intro r
  by_cases hsr0 : (leafNeighbors G r).length = 0
  · have h := prove_P3_no_leaf hn hT ih hsr0; omega
  · have hsr_pos : 1 ≤ (leafNeighbors G r).length := by omega
    let ls := leafNeighbors G r
    let Cr := nontrivNeighbors G r
    have hCr_cs : ∀ c ∈ Cr, G.adj r c ∧ 2 ≤ G.deg c := fun c hc =>
      ⟨(mem_nontrivNeighbors.mp hc).1, (mem_nontrivNeighbors.mp hc).2⟩
    let S₀ := initCfg (singleton r)
    have hS0_r : S₀ r = false := initCfg_eq_false (singleton_self r)
    have hS0_ls : ∀ l ∈ ls, S₀ l = true := fun l hl =>
      initCfg_eq_true (singleton_ne (G.ne_of_adj (mem_leafNeighbors.mp hl).1).symm)
    have hS0_Cr : ∀ c ∈ Cr, ∀ x, comp G r c x = true → S₀ x = true := fun _ _ x hx =>
      initCfg_eq_true (singleton_ne (comp_ne_r hx))
    have halpha := alpha_eq_at_vertex_of_leaves hT r hsr_pos
    by_cases htr0 : Cr.length = 0
    · -- t_r = 0 (star K_{1,s})
      have hCr_nil : Cr = [] := List.eq_nil_of_length_eq_zero htr0
      have hle := vertex_combine_bound hT (Reach.refl S₀) [] CompListValid.nil
        (fun x => by dsimp only [Cr] at hCr_nil; simp [hCr_nil]) (fun _ h => by simp at h) hS0_r hS0_ls
      simp only [List.map_nil, sumNat_nil, Nat.add_zero] at hle
      dsimp only [Cr, Fs1] at hCr_nil ⊢
      rw [hCr_nil] at halpha
      simp only [List.map_nil, sumNat_nil, Nat.add_zero] at halpha
      omega
    · by_cases htr_even : Cr.length % 2 = 0
      · -- t_r ≥ 2 even -> G1 pairing
        have htr2 : 2 ≤ Cr.length := by omega
        obtain ⟨SA, SB, compsA, compsB, hrA, hrB, hOut, hInA, hInB,
          hValA, hValB, hMatchA, hMatchB, hSum⟩ :=
          pairEven_sum_bound hT r Cr (nodup_nontrivNeighbors G r) htr_even
            (fun c hc => (hCr_cs c hc).1) (ihPairedList hT ih hCr_cs) S₀ hS0_r hS0_Cr
        have hL_out : ∀ l ∈ ls, inComps G r Cr l = false := by
          intro l hl; rw [Bool.eq_false_iff]; intro hin
          obtain ⟨c, hc, hlc⟩ := (inComps_iff G r Cr l).mp hin
          have hl_deg1 : G.deg l = 1 := (mem_leafNeighbors.mp hl).2
          have hle := comp_unique_neighbor hT (hCr_cs c hc).1 hlc (mem_leafNeighbors.mp hl).1
          subst hle; have := (hCr_cs l hc).2; omega
        have hA := vertex_combine_bound hT hrA compsA hValA hInA hMatchA
          ((hOut r (inComps_r_false G r Cr)).1.trans hS0_r)
          (fun l hl => (hOut l (hL_out l hl)).1.trans (hS0_ls l hl))
        have hB := vertex_combine_bound hT hrB compsB hValB hInB hMatchB
          ((hOut r (inComps_r_false G r Cr)).2.trans hS0_r)
          (fun l hl => (hOut l (hL_out l hl)).2.trans (hS0_ls l hl))
        rw [sumNat_map_add_one] at hSum
        dsimp only [ls, Cr, Fs1] at *
        omega
      · by_cases htr3 : 3 ≤ Cr.length
        · -- t_r ≥ 3 odd -> G7
          obtain ⟨c₁, c₂, c₃, rest, hCr_eq⟩ := exists_three_of_len_ge_three (show 3 ≤ Cr.length from htr3)
          have hndCr : (c₁ :: c₂ :: c₃ :: rest).Nodup := hCr_eq ▸ nodup_nontrivNeighbors G r
          have hrest_even : rest.length % 2 = 0 := by
            have hlen : Cr.length = rest.length + 3 := by rw [hCr_eq]; simp
            dsimp only [Cr] at hlen htr_even; rw [hlen] at htr_even; omega
          have hCr_cs' : ∀ c ∈ c₁ :: c₂ :: c₃ :: rest, G.adj r c ∧ 2 ≤ G.deg c :=
            fun c hc => hCr_cs c (hCr_eq ▸ hc)
          obtain ⟨SA, SB, compsA, compsB, hrA, hrB, hOut, hInA, hInB,
            hValA, hValB, hMatchA, hMatchB, hSum⟩ :=
            apply_G7_even_tail hT ih r hndCr hrest_even hCr_cs' S₀ hS0_r
              (fun c hc x hx => hS0_Cr c (hCr_eq ▸ hc) x hx)
          have hL_out : ∀ l ∈ ls, inComps G r (c₁ :: c₂ :: c₃ :: rest) l = false := by
            intro l hl; rw [← hCr_eq, Bool.eq_false_iff]; intro hin
            obtain ⟨c, hc, hlc⟩ := (inComps_iff G r Cr l).mp hin
            have hl_deg1 : G.deg l = 1 := (mem_leafNeighbors.mp hl).2
            have hle := comp_unique_neighbor hT (hCr_cs c hc).1 hlc (mem_leafNeighbors.mp hl).1
            subst hle; have := (hCr_cs l hc).2; omega
          have hA := vertex_combine_bound hT hrA compsA hValA (fun x => by dsimp only [Cr] at hCr_eq; rw [hInA x, ← hCr_eq]) hMatchA
            ((hOut r (by rw [← hCr_eq]; exact inComps_r_false G r Cr)).1.trans hS0_r)
            (fun l hl => (hOut l (hL_out l hl)).1.trans (hS0_ls l hl))
          have hB := vertex_combine_bound hT hrB compsB hValB (fun x => by dsimp only [Cr] at hCr_eq; rw [hInB x, ← hCr_eq]) hMatchB
            ((hOut r (by rw [← hCr_eq]; exact inComps_r_false G r Cr)).2.trans hS0_r)
            (fun l hl => (hOut l (hL_out l hl)).2.trans (hS0_ls l hl))
          rw [sumNat_map_add_one] at hSum
          have hCr_sum : sumNat (Cr.map (fun c => alpha (induceGraph G (comp G r c)))) =
              alpha (induceGraph G (comp G r c₁)) + alpha (induceGraph G (comp G r c₂)) +
              alpha (induceGraph G (comp G r c₃)) +
              sumNat (rest.map (fun c => alpha (induceGraph G (comp G r c)))) := by
            rw [hCr_eq]; simp only [List.map_cons, sumNat_cons]; omega
          have h1le_c1 : 1 ≤ alpha (induceGraph G (comp G r c₁)) := by
            obtain ⟨a, _⟩ := exists_induceEmb_toFun G (comp_self (hCr_cs c₁ (hCr_eq ▸ List.mem_cons_self)).1)
            have hIa : IsIndep (induceGraph G (comp G r c₁)) (singleton a) := by
              intro x y hxy ⟨hx, hy⟩; simp only [singleton, decide_eq_true_eq] at hx hy; subst hx hy; exact (induceGraph G _).loopless _ hxy
            have hc : card (singleton a) = 1 := countP_singleton_eq_one a
            rw [← hc]; exact le_alpha_of_indep hIa
          dsimp only [ls, Cr, Fs1] at *
          omega
        · -- Case 4: t_r = 1, s_r ≥ 1
          have htr1 : Cr.length = 1 := by omega
          obtain ⟨c₁, hCr_eq⟩ := exists_eq_singleton_of_len_one (show Cr.length = 1 from htr1)
          have hc1_info := hCr_cs c₁ (by rw [hCr_eq]; exact List.mem_cons_self)
          have hrc1 : G.adj r c₁ := hc1_info.1
          have hc1_deg : 2 ≤ G.deg c₁ := hc1_info.2
          have hls_ne : ls ≠ [] := by intro h; dsimp only [ls] at h; rw [h] at hsr_pos; simp at hsr_pos
          obtain ⟨l₁, ls', hls_eq⟩ := List.exists_cons_of_ne_nil hls_ne
          have hnd_ls : (l₁ :: ls').Nodup := hls_eq ▸ nodup_leafNeighbors G r
          have hl1_not_ls' : l₁ ∉ ls' := (List.nodup_cons.mp hnd_ls).1
          have hnd_ls' : ls'.Nodup := (List.nodup_cons.mp hnd_ls).2
          have hl1_mem : l₁ ∈ ls := by rw [hls_eq]; exact List.mem_cons_self
          have hl1_info := mem_leafNeighbors.mp hl1_mem
          have hl1_ne_r : l₁ ≠ r := (G.ne_of_adj hl1_info.1).symm
          have hl1_ne_c1 : l₁ ≠ c₁ := fun h => by have := hl1_info.2; subst h; omega
          let ly := leafNeighborsEdge G c₁ r
          let Dk := nontrivNeighborsEdge G c₁ r
          have hDk_cs : ∀ d ∈ Dk, G.adj c₁ d ∧ 2 ≤ G.deg d := fun d hd =>
            ⟨(mem_nontrivNeighborsEdge.mp hd).1, (mem_nontrivNeighborsEdge.mp hd).2.1⟩
          have hS0_c1 : S₀ c₁ = true := initCfg_eq_true (singleton_ne (G.ne_of_adj hrc1).symm)
          have hS0_ly : ∀ y ∈ ly, S₀ y = true := fun y hy =>
            initCfg_eq_true (singleton_ne (mem_leafNeighborsEdge.mp hy).2.2)
          have hS0_Dk : ∀ d ∈ Dk, ∀ x, comp G c₁ d x = true → S₀ x = true := fun d hd x hx =>
            hS0_Cr c₁ (by rw [hCr_eq]; exact List.mem_cons_self) x
              (comp_sub_edge hT (G.symm hrc1) (hDk_cs d hd).1 (mem_nontrivNeighborsEdge.mp hd).2.2 hx)
          have hly_disj_ls : ∀ x, x ∈ ls → x ∈ ly → False := fun x hxr hxy =>
            comp_edge_disjoint hT hrc1 x
              ⟨comp_walkOn_mem (comp_self (G.symm hrc1))
                  (.cons (decide_eq_true (G.ne_of_adj hrc1)) (mem_leafNeighbors.mp hxr).1
                    (.nil (decide_eq_true (fun h => by have := (mem_leafNeighbors.mp hxr).2; rw [h] at this; omega)))),
               comp_walkOn_mem (comp_self hrc1)
                  (.cons (decide_eq_true (G.ne_of_adj hrc1).symm) (mem_leafNeighborsEdge.mp hxy).1
                    (.nil (decide_eq_true (mem_leafNeighborsEdge.mp hxy).2.2)))⟩
          have hly_outDk : ∀ y ∈ ly, inComps G c₁ Dk y = false := by
            intro y hy; rw [Bool.eq_false_iff]; intro hin
            obtain ⟨d, hd, hyd⟩ := (inComps_iff G c₁ Dk y).mp hin
            have hy_deg1 : G.deg y = 1 := (mem_leafNeighborsEdge.mp hy).2.1
            have hle := comp_unique_neighbor hT (hDk_cs d hd).1 hyd (mem_leafNeighborsEdge.mp hy).1
            subst hle; have := (hDk_cs y hd).2; omega
          have hls_outDk : ∀ l ∈ ls, inComps G c₁ Dk l = false := by
            intro l hl; rw [Bool.eq_false_iff]; intro hin
            obtain ⟨d, hd, hld⟩ := (inComps_iff G c₁ Dk l).mp hin
            have hC1_l : comp G r c₁ l = true :=
              comp_sub_edge hT (G.symm hrc1) (hDk_cs d hd).1 (mem_nontrivNeighborsEdge.mp hd).2.2 hld
            have hl_info := mem_leafNeighbors.mp hl
            have heq := comp_unique_neighbor hT hrc1 hC1_l hl_info.1
            subst heq; exact absurd hl_info.2 (by omega)
          have hr_outDk : inComps G c₁ Dk r = false := by
            rw [Bool.eq_false_iff]; intro hin
            obtain ⟨d, hd, hrd⟩ := (inComps_iff G c₁ Dk r).mp hin
            exact (mem_nontrivNeighborsEdge.mp hd).2.2
              (comp_unique hT (hDk_cs d hd).1 (G.symm hrc1) hrd (comp_self (G.symm hrc1)))
          have hr_not_ls : r ∉ ls := fun h => G.loopless r (mem_leafNeighbors.mp h).1
          have hr_not_ly : r ∉ ly := fun h => (mem_leafNeighborsEdge.mp h).2.2 rfl
          have hc1_not_ls : c₁ ∉ ls := fun h => by have := (mem_leafNeighbors.mp h).2; omega
          have hc1_not_ly : c₁ ∉ ly := fun h => (G.ne_of_adj (mem_leafNeighborsEdge.mp h).1) rfl
          have hc1_pos := leafNeighborsEdge_add_nontriv_pos (G.symm hrc1) hc1_deg
          have halpha_C1 := alpha_Tu_le hT (G.symm hrc1)
          by_cases ht1_zero : Dk.length = 0
          · -- 4a: t₁ = 0 (double star S_{s, s₁}, s₁ ≥ 1)
            have hDk_nil : Dk = [] := List.eq_nil_of_length_eq_zero ht1_zero
            have hs1_pos : 1 ≤ ly.length := by have := hc1_pos; dsimp only [ly, Dk] at *; omega
            have hly_ne : ly ≠ [] := by intro h; rw [h] at hs1_pos; simp at hs1_pos
            obtain ⟨y₁, ly', hly_eq⟩ := List.exists_cons_of_ne_nil hly_ne
            have hnd_ly : (y₁ :: ly').Nodup := hly_eq ▸ nodup_leafNeighborsEdge G c₁ r
            have hy1_not_ly' : y₁ ∉ ly' := (List.nodup_cons.mp hnd_ly).1
            have hnd_ly' : ly'.Nodup := (List.nodup_cons.mp hnd_ly).2
            have hy1_mem : y₁ ∈ ly := by rw [hly_eq]; exact List.mem_cons_self
            have hy1_info := mem_leafNeighborsEdge.mp hy1_mem
            have hy1_ne_r : y₁ ≠ r := hy1_info.2.2
            have hy1_ne_c1 : y₁ ≠ c₁ := (G.ne_of_adj hy1_info.1).symm
            have hy1_ne_l1 : y₁ ≠ l₁ := fun h => hly_disj_ls l₁ hl1_mem (h ▸ hy1_mem)
            let S₁ := moveCfg S₀ y₁ c₁ r
            have hr1 : Reach G S₀ S₁ :=
              (Reach.refl S₀).move y₁ c₁ r (G.symm hy1_info.1) (G.symm hrc1)
                (hS0_ly y₁ hy1_mem) hS0_c1 hS0_r
            have hS1_l1 : S₁ l₁ = true := by
              dsimp [S₁]; rw [moveCfg_other S₀ hy1_ne_l1.symm hl1_ne_c1 hl1_ne_r, hS0_ls l₁ hl1_mem]
            have hS1_r : S₁ r = true := moveCfg_z S₀ hy1_ne_r (G.ne_of_adj hrc1).symm
            have hS1_c1 : S₁ c₁ = false := moveCfg_y S₀ hy1_ne_c1
            let S₂ := moveCfg S₁ l₁ r c₁
            have hr2 : Reach G S₀ S₂ := hr1.move l₁ r c₁ (G.symm hl1_info.1) hrc1 hS1_l1 hS1_r hS1_c1
            have hS2_r : S₂ r = false := moveCfg_y S₁ hl1_ne_r
            have hS2_l1 : S₂ l₁ = false := moveCfg_x S₁ _ _ _
            have hS2_c1 : S₂ c₁ = true := moveCfg_z S₁ hl1_ne_c1 (G.ne_of_adj hrc1)
            by_cases hs1_1 : ly.length = 1
            · -- s₁ = 1 (ly = [y₁]): c₁ :: ls' isolated
              have hly_nil : ly' = [] := by
                have hlen : ly.length = ly'.length + 1 := by rw [hly_eq]; simp
                exact List.eq_nil_of_length_eq_zero (by omega)
              have hS2_y1 : S₂ y₁ = false := by
                dsimp [S₂]; rw [moveCfg_other S₁ hy1_ne_l1 hy1_ne_r hy1_ne_c1]
                exact moveCfg_x S₀ _ _ _
              have hiso : ∀ x y, inAnyComp ([] : List (CompData G)) x = false → S₂ x = true → G.adj x y →
                  S₂ y = false ∧ inAnyComp ([] : List (CompData G)) y = false := by
                intro x y _ hxS hxy
                refine ⟨?_, rfl⟩
                have hxr : x ≠ r := fun h => by rw [h, hS2_r] at hxS; exact Bool.noConfusion hxS
                by_cases hxc1 : x = c₁
                · subst hxc1
                  have hyx : y ≠ x := (G.ne_of_adj hxy).symm
                  obtain ⟨d, hxd, hyd⟩ := comp_cover hT hyx
                  by_cases hdr : d = r
                  · subst hdr; have hyr := comp_unique_neighbor hT (G.symm hrc1) hyd hxy
                    subst hyr; exact hS2_r
                  · have hdd := deg_pos_of_adj (G.symm hxd)
                    have hdy1 : d = y₁ := by
                      by_cases hd1 : G.deg d = 1
                      · have hm : d ∈ ly := mem_leafNeighborsEdge.mpr ⟨hxd, hd1, hdr⟩
                        rw [hly_eq, hly_nil] at hm; exact List.mem_singleton.mp hm
                      · have hm : d ∈ Dk := mem_nontrivNeighborsEdge.mpr ⟨hxd, by omega, hdr⟩
                        rw [hDk_nil] at hm; simp at hm
                    subst hdy1
                    have hyd_eq := comp_eq_singleton_of_deg_one hxd hy1_info.2.1 y hyd
                    subst hyd_eq; exact hS2_y1
                · obtain ⟨c, hrc, hxc⟩ := comp_cover hT hxr
                  have hdc := deg_pos_of_adj (G.symm hrc)
                  have hc_deg1 : G.deg c = 1 := by
                    by_cases hd1 : G.deg c = 1
                    · exact hd1
                    · exfalso
                      have hm : c ∈ Cr := mem_nontrivNeighbors.mpr ⟨hrc, by omega⟩
                      rw [hCr_eq, List.mem_singleton] at hm
                      have hxc1_comp : comp G r c₁ x = true := hm ▸ hxc
                      obtain ⟨d, hc1d, hxd⟩ := comp_cover hT hxc1
                      have hdr : d ≠ r := fun h => comp_edge_disjoint hT hrc1 x ⟨h ▸ hxd, hxc1_comp⟩
                      have hdd := deg_pos_of_adj (G.symm hc1d)
                      have hdy1 : d = y₁ := by
                        by_cases hd1' : G.deg d = 1
                        · have hm' : d ∈ ly := mem_leafNeighborsEdge.mpr ⟨hc1d, hd1', hdr⟩
                          rw [hly_eq, hly_nil] at hm'; exact List.mem_singleton.mp hm'
                        · have hm' : d ∈ Dk := mem_nontrivNeighborsEdge.mpr ⟨hc1d, by omega, hdr⟩
                          rw [hDk_nil] at hm'; simp at hm'
                      subst hdy1
                      have hxy1 := comp_eq_singleton_of_deg_one hc1d hy1_info.2.1 x hxd
                      subst hxy1; rw [hS2_y1] at hxS; exact Bool.noConfusion hxS
                  have hxc_eq := comp_eq_singleton_of_deg_one hrc hc_deg1 x hxc
                  subst hxc_eq
                  obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff x).mp hc_deg1
                  have hyr : y = r := (huniq y hxy).trans (huniq r (G.symm hrc)).symm
                  subst hyr; exact hS2_r
              have hle := le_Fs_of_combine_isolated hr2 [] CompListValid.nil (fun _ h => by simp at h) hiso
              simp only [List.map_nil, sumNat_nil, Nat.add_zero] at hle
              have hnd_pegs : (c₁ :: ls').Nodup := List.nodup_cons.mpr
                ⟨fun h => hc1_not_ls (hls_eq ▸ List.mem_cons_of_mem _ h), hnd_ls'⟩
              have hcnt := countP_ge_length_of_subset (fun w => !inAnyComp ([] : List (CompData G)) w && S₂ w)
                (c₁ :: ls') hnd_pegs (by
                  intro p hp; simp only [inAnyComp, List.any_nil, Bool.not_false, Bool.true_and]
                  rcases List.mem_cons.mp hp with rfl | hpl
                  · exact hS2_c1
                  · have hp_ls : p ∈ ls := hls_eq ▸ List.mem_cons_of_mem _ hpl
                    have hp1 : p ≠ l₁ := fun h => hl1_not_ls' (h ▸ hpl)
                    have hp2 : p ≠ r := (G.ne_of_adj (mem_leafNeighbors.mp hp_ls).1).symm
                    have hp3 : p ≠ c₁ := fun h => by have := (mem_leafNeighbors.mp hp_ls).2; subst h; omega
                    have hp4 : p ≠ y₁ := fun h => hly_disj_ls p hp_ls (h ▸ hy1_mem)
                    dsimp [S₂]; rw [moveCfg_other S₁ hp1 hp2 hp3]
                    dsimp [S₁]; rw [moveCfg_other S₀ hp4 hp3 hp2, hS0_ls p hp_ls])
              have hlen : (c₁ :: ls').length = ls.length := by rw [hls_eq]; simp
              dsimp only [Cr] at hCr_eq
              rw [hCr_eq] at halpha
              simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at halpha
              rw [hly_nil] at hly_eq
              dsimp only [ls, ly, Dk, Fs1] at *
              rw [hDk_nil, hly_eq] at halpha_C1
              simp only [List.length_cons, List.length_nil, List.map_nil, sumNat_nil, Nat.add_zero,
                show (1 : Nat) ≠ 0 from Nat.one_ne_zero, ↓reduceIte] at halpha_C1
              omega
            · -- s₁ ≥ 2 (ly = y₁ :: y₂ :: ly''): jump y₂ → c₁ → y₁
              have hs1_2 : 2 ≤ ly.length := by omega
              have hly'_ne : ly' ≠ [] := by
                intro h; have hlen : ly.length = ly'.length + 1 := by rw [hly_eq]; simp
                rw [h] at hlen; simp only [List.length_nil, Nat.zero_add] at hlen; omega
              obtain ⟨y₂, ly'', hly'_eq⟩ := List.exists_cons_of_ne_nil hly'_ne
              have hy2_not_ly'' : y₂ ∉ ly'' := (List.nodup_cons.mp (hly'_eq ▸ hnd_ly')).1
              have hnd_ly'' : ly''.Nodup := (List.nodup_cons.mp (hly'_eq ▸ hnd_ly')).2
              have hy2_mem : y₂ ∈ ly := hly_eq ▸ List.mem_cons_of_mem _ (hly'_eq ▸ List.mem_cons_self)
              have hy2_info := mem_leafNeighborsEdge.mp hy2_mem
              have hy2_ne_y1 : y₂ ≠ y₁ := fun h => hy1_not_ly' (hly'_eq ▸ (h ▸ List.mem_cons_self))
              have hy2_ne_c1 : y₂ ≠ c₁ := (G.ne_of_adj hy2_info.1).symm
              have hy2_ne_r : y₂ ≠ r := hy2_info.2.2
              have hy2_ne_l1 : y₂ ≠ l₁ := fun h => hly_disj_ls l₁ hl1_mem (h ▸ hy2_mem)
              have hS2_y2 : S₂ y₂ = true := by
                dsimp [S₂]; rw [moveCfg_other S₁ hy2_ne_l1 hy2_ne_r hy2_ne_c1]
                dsimp [S₁]; rw [moveCfg_other S₀ hy2_ne_y1 hy2_ne_c1 hy2_ne_r, hS0_ly y₂ hy2_mem]
              have hS2_y1 : S₂ y₁ = false := by
                dsimp [S₂]; rw [moveCfg_other S₁ hy1_ne_l1 hy1_ne_r hy1_ne_c1]
                exact moveCfg_x S₀ _ _ _
              let S₃ := moveCfg S₂ y₂ c₁ y₁
              have hr3 : Reach G S₀ S₃ := hr2.move y₂ c₁ y₁ (G.symm hy2_info.1) hy1_info.1 hS2_y2 hS2_c1 hS2_y1
              have hS3_r : S₃ r = false := by
                dsimp [S₃]; rw [moveCfg_other S₂ hy2_ne_r.symm (G.ne_of_adj hrc1) hy1_ne_r.symm, hS2_r]
              have hS3_c1 : S₃ c₁ = false := moveCfg_y S₂ hy2_ne_c1
              have hnd_pegs : (ls' ++ (y₁ :: ly'')).Nodup := by
                refine List.nodup_append.mpr ⟨hnd_ls', List.nodup_cons.mpr ⟨fun h => hy1_not_ly' (hly'_eq ▸ List.mem_cons_of_mem _ h), hnd_ly''⟩, ?_⟩
                intro x hxs y hyy heq; subst heq
                rcases List.mem_cons.mp hyy with hy_eq | hy2
                · rw [hy_eq] at hxs
                  exact hly_disj_ls y₁ (hls_eq ▸ List.mem_cons_of_mem _ hxs) hy1_mem
                · exact hly_disj_ls x (hls_eq ▸ List.mem_cons_of_mem _ hxs)
                    (hly_eq ▸ List.mem_cons_of_mem _ (hly'_eq ▸ List.mem_cons_of_mem _ hy2))
              have hpegs : ∀ p ∈ ls' ++ (y₁ :: ly''), inAnyComp ([] : List (CompData G)) p = false ∧ S₃ p = true := by
                intro p hp; refine ⟨rfl, ?_⟩
                rcases List.mem_append.mp hp with hps | hpy
                · have hp_ls : p ∈ ls := hls_eq ▸ List.mem_cons_of_mem _ hps
                  have hp_r : p ≠ r := (G.ne_of_adj (mem_leafNeighbors.mp hp_ls).1).symm
                  have hp_c1 : p ≠ c₁ := fun h => by have := (mem_leafNeighbors.mp hp_ls).2; subst h; omega
                  have hp_l1 : p ≠ l₁ := fun h => hl1_not_ls' (h ▸ hps)
                  have hp_y1 : p ≠ y₁ := fun h => hly_disj_ls p hp_ls (h ▸ hy1_mem)
                  have hp_y2 : p ≠ y₂ := fun h => hly_disj_ls p hp_ls (h ▸ hy2_mem)
                  dsimp [S₃]; rw [moveCfg_other S₂ hp_y2 hp_c1 hp_y1]
                  dsimp [S₂]; rw [moveCfg_other S₁ hp_l1 hp_r hp_c1]
                  dsimp [S₁]; rw [moveCfg_other S₀ hp_y1 hp_c1 hp_r, hS0_ls p hp_ls]
                · rcases List.mem_cons.mp hpy with hp_eq | hpy''
                  · rw [hp_eq]; exact moveCfg_z S₂ hy2_ne_y1 hy1_ne_c1.symm
                  · have hp_ly : p ∈ ly := hly_eq ▸ List.mem_cons_of_mem _ (hly'_eq ▸ List.mem_cons_of_mem _ hpy'')
                    have hp_y1 : p ≠ y₁ := fun h => hy1_not_ly' (hly'_eq ▸ List.mem_cons_of_mem _ (h ▸ hpy''))
                    have hp_y2 : p ≠ y₂ := fun h => hy2_not_ly'' (h ▸ hpy'')
                    have hp_c1 : p ≠ c₁ := (G.ne_of_adj (mem_leafNeighborsEdge.mp hp_ly).1).symm
                    have hp_r : p ≠ r := (mem_leafNeighborsEdge.mp hp_ly).2.2
                    have hp_l1 : p ≠ l₁ := fun h => hly_disj_ls l₁ hl1_mem (h ▸ hp_ly)
                    dsimp [S₃]; rw [moveCfg_other S₂ hp_y2 hp_c1 hp_y1]
                    dsimp [S₂]; rw [moveCfg_other S₁ hp_l1 hp_r hp_c1]
                    dsimp [S₁]; rw [moveCfg_other S₀ hp_y1 hp_c1 hp_r, hS0_ly p hp_ly]
              have hle := vertex_c1_combine_bound hT hrc1 hCr_eq hr3 [] CompListValid.nil
                (fun x => by dsimp only [Dk] at hDk_nil; simp [hDk_nil]) (fun _ h => by simp at h) hS3_c1
                (fun l _ ⟨hSr', _⟩ => by rw [hS3_r] at hSr'; exact Bool.noConfusion hSr')
                (ls' ++ (y₁ :: ly'')) hnd_pegs hpegs
              simp only [List.map_nil, sumNat_nil, Nat.add_zero, List.length_append, List.length_cons] at hle
              have hls_len : ls.length = ls'.length + 1 := by rw [hls_eq]; simp
              have hly_len : ly.length = ly''.length + 2 := by rw [hly_eq, hly'_eq]; simp
              dsimp only [Cr] at hCr_eq
              rw [hCr_eq] at halpha
              simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at halpha
              dsimp only [ls, ly, Dk, Fs1] at *
              rw [hDk_nil] at halpha_C1
              have hs1_ne0 : (leafNeighborsEdge G c₁ r).length ≠ 0 := by omega
              simp only [hs1_ne0, ↓reduceIte, List.map_nil, sumNat_nil, Nat.add_zero] at halpha_C1
              omega
          · by_cases ht1_even : Dk.length % 2 = 0
            · -- 4b: t₁ ≥ 2 even -> G2 on (r, c₁; d₁, d₂) + pair restD
              have ht1_2 : 2 ≤ Dk.length := by omega
              obtain ⟨d₁, d₂, restD, hDk_eq⟩ := exists_two_of_len_ge_two (show 2 ≤ Dk.length from ht1_2)
              have hnd_Dk : (d₁ :: d₂ :: restD).Nodup := by rw [← hDk_eq]; exact nodup_nontrivNeighborsEdge G c₁ r
              have hrestD_even : restD.length % 2 = 0 := by
                have hlen : Dk.length = restD.length + 2 := by rw [hDk_eq]; simp
                dsimp only [Dk] at hlen ht1_even; rw [hlen] at ht1_even; omega
              have hDk_cs' : ∀ d ∈ d₁ :: d₂ :: restD, G.adj c₁ d ∧ 2 ≤ G.deg d :=
                fun d hd => hDk_cs d (hDk_eq ▸ hd)
              obtain ⟨SA, SB, compsA, compsB, hrA, hrB, hSA_c1, hSB_c1, hOut, hInA, hInB,
                hValA, hValB, hMA, hMB, hSum⟩ :=
                apply_G2_even_tail hT ih hrc1 hnd_Dk hrestD_even hDk_cs' S₀ hS0_r hS0_c1
                  (fun d hd x hx => hS0_Dk d (hDk_eq ▸ hd) x hx)
              have hRun : ∀ (S : Fin n → Bool) (cD : List (CompData G)),
                  Reach G S₀ S → S c₁ = false →
                  (∀ x, x ≠ c₁ → inComps G c₁ (d₁ :: d₂ :: restD) x = false → S x = S₀ x) →
                  (∀ x, inAnyComp cD x = inComps G c₁ (d₁ :: d₂ :: restD) x) →
                  CompListValid cD →
                  (∀ d ∈ cD, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) →
                  (ls ++ ly).length + sumNat (cD.map (fun d => card d.target)) ≤ Fs1 G r := by
                intro S cD hr hSc1 hOD hID hValD hMD
                have hSr : S r = false := by
                  rw [hOD r (G.ne_of_adj hrc1) (hDk_eq ▸ hr_outDk), hS0_r]
                have hnd_pegs : (ls ++ ly).Nodup := List.nodup_append.mpr
                  ⟨nodup_leafNeighbors G r, nodup_leafNeighborsEdge G c₁ r,
                    fun x hxr y hxy heq => hly_disj_ls x hxr (heq ▸ hxy)⟩
                have hpegs : ∀ p ∈ ls ++ ly, inAnyComp cD p = false ∧ S p = true := by
                  intro p hp; rcases List.mem_append.mp hp with hpl | hpy
                  · have hp_c1 : p ≠ c₁ := fun h => hc1_not_ls (h ▸ hpl)
                    refine ⟨by rw [hID, ← hDk_eq, hls_outDk p hpl], ?_⟩
                    rw [hOD p hp_c1 (hDk_eq ▸ hls_outDk p hpl), hS0_ls p hpl]
                  · have hp_c1 : p ≠ c₁ := (G.ne_of_adj (mem_leafNeighborsEdge.mp hpy).1).symm
                    refine ⟨by rw [hID, ← hDk_eq, hly_outDk p hpy], ?_⟩
                    rw [hOD p hp_c1 (hDk_eq ▸ hly_outDk p hpy), hS0_ly p hpy]
                exact vertex_c1_combine_bound hT hrc1 hCr_eq hr cD hValD
                  (fun x => by dsimp only [Dk] at hDk_eq; rw [hID x, ← hDk_eq]) hMD hSc1
                  (fun l _ ⟨hSr', _⟩ => by rw [hSr] at hSr'; exact Bool.noConfusion hSr')
                  (ls ++ ly) hnd_pegs hpegs
              have hA := hRun SA compsA hrA hSA_c1 (fun x h1 h2 => (hOut x h1 h2).1) hInA hValA hMA
              have hB := hRun SB compsB hrB hSB_c1 (fun x h1 h2 => (hOut x h1 h2).2) hInB hValB hMB
              rw [sumNat_map_add_one] at hSum
              rw [← hDk_eq] at hSum
              dsimp only [Cr] at hCr_eq
              rw [hCr_eq] at halpha
              simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at halpha
              simp only [List.length_append] at hA hB
              dsimp only [ls, ly, Dk, Fs1] at *
              by_cases hs1 : (leafNeighborsEdge G c₁ r).length = 0 <;>
                simp only [hs1, ↓reduceIte] at halpha_C1 <;> omega
            · -- t₁ ≥ 1 odd
              have ht1_odd : Dk.length % 2 = 1 := by omega
              have hDk_ne : Dk ≠ [] := by intro h; rw [h] at ht1_zero; exact ht1_zero rfl
              obtain ⟨d₁, restD, hDk_eq⟩ := List.exists_cons_of_ne_nil hDk_ne
              have hd1_not_rest : d₁ ∉ restD := (List.nodup_cons.mp (by rw [← hDk_eq]; exact nodup_nontrivNeighborsEdge G c₁ r)).1
              have hnd_restD : restD.Nodup := (List.nodup_cons.mp (by rw [← hDk_eq]; exact nodup_nontrivNeighborsEdge G c₁ r)).2
              have hrestD_even : restD.length % 2 = 0 := by
                have hlen : Dk.length = restD.length + 1 := by rw [hDk_eq]; simp
                dsimp only [Dk] at hlen ht1_odd; rw [hlen] at ht1_odd; omega
              have hd1_info := hDk_cs d₁ (hDk_eq ▸ List.mem_cons_self)
              have hc1d1 : G.adj c₁ d₁ := hd1_info.1
              have hd1_deg : 2 ≤ G.deg d₁ := hd1_info.2
              have hd1_ne_r : d₁ ≠ r := (mem_nontrivNeighborsEdge.mp (hDk_eq ▸ List.mem_cons_self)).2.2
              have hrestD_cs : ∀ d ∈ restD, G.adj c₁ d ∧ 2 ≤ G.deg d :=
                fun d hd => hDk_cs d (hDk_eq ▸ List.mem_cons_of_mem _ hd)
              by_cases hs1_pos : 1 ≤ ly.length
              · -- 4c: t₁ ≥ 1 odd, s₁ ≥ 1 -> y₁ → c₁ → r, l₁ → r → c₁, d₁ → c₁ → y₁ + pair restD
                have hly_ne : ly ≠ [] := by intro h; rw [h] at hs1_pos; simp at hs1_pos
                obtain ⟨y₁, ly', hly_eq⟩ := List.exists_cons_of_ne_nil hly_ne
                have hy1_mem : y₁ ∈ ly := hly_eq ▸ List.mem_cons_self
                have hy1_info := mem_leafNeighborsEdge.mp hy1_mem
                have hy1_ne_r : y₁ ≠ r := hy1_info.2.2
                have hy1_ne_c1 : y₁ ≠ c₁ := (G.ne_of_adj hy1_info.1).symm
                have hy1_ne_l1 : y₁ ≠ l₁ := fun h => hly_disj_ls l₁ hl1_mem (h ▸ hy1_mem)
                have hy1_ne_d1 : y₁ ≠ d₁ := fun h => by
                  have := hy1_info.2.1; subst h; omega
                have hd1_ne_l1 : d₁ ≠ l₁ := fun h => by
                  have := hls_outDk l₁ hl1_mem
                  rw [← h, hDk_eq] at this
                  simp only [inComps_cons, comp_self hc1d1, Bool.true_or] at this
                  exact Bool.noConfusion this
                let S₁ := moveCfg S₀ y₁ c₁ r
                have hr1 : Reach G S₀ S₁ :=
                  (Reach.refl S₀).move y₁ c₁ r (G.symm hy1_info.1) (G.symm hrc1)
                    (hS0_ly y₁ hy1_mem) hS0_c1 hS0_r
                have hS1_l1 : S₁ l₁ = true := by
                  dsimp [S₁]; rw [moveCfg_other S₀ hy1_ne_l1.symm hl1_ne_c1 hl1_ne_r, hS0_ls l₁ hl1_mem]
                have hS1_r : S₁ r = true := moveCfg_z S₀ hy1_ne_r (G.ne_of_adj hrc1).symm
                have hS1_c1 : S₁ c₁ = false := moveCfg_y S₀ hy1_ne_c1
                let S₂ := moveCfg S₁ l₁ r c₁
                have hr2 : Reach G S₀ S₂ := hr1.move l₁ r c₁ (G.symm hl1_info.1) hrc1 hS1_l1 hS1_r hS1_c1
                have hS2_d1 : S₂ d₁ = true := by
                  dsimp [S₂]; rw [moveCfg_other S₁ hd1_ne_l1 hd1_ne_r (G.ne_of_adj hc1d1).symm]
                  dsimp [S₁]; rw [moveCfg_other S₀ hy1_ne_d1.symm (G.ne_of_adj hc1d1).symm hd1_ne_r,
                    hS0_Dk d₁ (hDk_eq ▸ List.mem_cons_self) d₁ (comp_self hc1d1)]
                have hS2_c1 : S₂ c₁ = true := moveCfg_z S₁ hl1_ne_c1 (G.ne_of_adj hrc1)
                have hS2_y1 : S₂ y₁ = false := by
                  dsimp [S₂]; rw [moveCfg_other S₁ hy1_ne_l1 hy1_ne_r hy1_ne_c1]
                  exact moveCfg_x S₀ _ _ _
                let S₃ := moveCfg S₂ d₁ c₁ y₁
                have hr3 : Reach G S₀ S₃ := hr2.move d₁ c₁ y₁ (G.symm hc1d1) hy1_info.1 hS2_d1 hS2_c1 hS2_y1
                have hS3_c1 : S₃ c₁ = false := moveCfg_y S₂ (G.ne_of_adj hc1d1).symm
                have hS3_r : S₃ r = false := by
                  dsimp [S₃]; rw [moveCfg_other S₂ hd1_ne_r.symm (G.ne_of_adj hrc1) hy1_ne_r.symm]
                  exact moveCfg_y S₁ hl1_ne_r
                have hS3_rest : ∀ d ∈ restD, ∀ x, comp G c₁ d x = true → S₃ x = true := by
                  intro d hd x hx
                  have hd_mem : d ∈ Dk := hDk_eq ▸ List.mem_cons_of_mem _ hd
                  have hxd1 : x ≠ d₁ := fun h => hd1_not_rest ((comp_unique hT hc1d1 (hrestD_cs d hd).1 (comp_self hc1d1) (h ▸ hx)) ▸ hd)
                  have hxc1 : x ≠ c₁ := comp_ne_r hx
                  have hxy1 : x ≠ y₁ := fun h => by
                    have := hly_outDk y₁ hy1_mem; rw [hDk_eq] at this
                    simp only [inComps_cons, Bool.or_eq_false_iff] at this
                    have hin : inComps G c₁ restD y₁ = true := (inComps_iff G c₁ restD y₁).mpr ⟨d, hd, h ▸ hx⟩
                    rw [this.2] at hin; exact Bool.noConfusion hin
                  have hxl1 : x ≠ l₁ := fun h => by
                    have := hls_outDk l₁ hl1_mem; rw [hDk_eq] at this
                    simp only [inComps_cons, Bool.or_eq_false_iff] at this
                    have hin : inComps G c₁ restD l₁ = true := (inComps_iff G c₁ restD l₁).mpr ⟨d, hd, h ▸ hx⟩
                    rw [this.2] at hin; exact Bool.noConfusion hin
                  have hxr : x ≠ r := fun h => by
                    have := hr_outDk; rw [hDk_eq] at this
                    simp only [inComps_cons, Bool.or_eq_false_iff] at this
                    have hin : inComps G c₁ restD r = true := (inComps_iff G c₁ restD r).mpr ⟨d, hd, h ▸ hx⟩
                    rw [this.2] at hin; exact Bool.noConfusion hin
                  dsimp [S₃]; rw [moveCfg_other S₂ hxd1 hxc1 hxy1]
                  dsimp [S₂]; rw [moveCfg_other S₁ hxl1 hxr hxc1]
                  dsimp [S₁]; rw [moveCfg_other S₀ hxy1 hxc1 hxr, hS0_Dk d hd_mem x hx]
                obtain ⟨SA, SB, restA, restB, hrRestA, hrRestB, hOutRest, hInRestA, hInRestB,
                  hValRestA, hValRestB, hMatchRestA, hMatchRestB, hSumRest⟩ :=
                  pairEven_sum_bound hT c₁ restD hnd_restD hrestD_even (fun d hd => (hrestD_cs d hd).1)
                    (ihPairedList hT ih hrestD_cs) S₃ hS3_c1 hS3_rest
                let comp1 := mkCompP3 hT hc1d1
                have hP3_1 : 2 * card comp1.1.target ≥ alpha (induceGraph G (comp G c₁ d₁)) - 1 := by
                  rw [comp1.2.2.2]; exact (ihClaimsComp hT ih hc1d1 hd1_deg).P3 _
                have hdisj1 : ∀ x, comp G c₁ d₁ x = true → inComps G c₁ restD x = false := by
                  intro x hx; rw [Bool.eq_false_iff]; intro hin
                  obtain ⟨d, hd, hxd⟩ := (inComps_iff G c₁ restD x).mp hin
                  exact hd1_not_rest ((comp_unique hT hc1d1 (hrestD_cs d hd).1 hx hxd) ▸ hd)
                have hRun : ∀ (S : Fin n → Bool) (restC : List (CompData G)),
                    Reach G S₃ S →
                    (∀ x, inComps G c₁ restD x = false → S x = S₃ x) →
                    (∀ x, inAnyComp restC x = inComps G c₁ restD x) →
                    CompListValid restC →
                    (∀ d ∈ restC, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) →
                    (ls' ++ ly).length + (card comp1.1.target + sumNat (restC.map (fun d => card d.target))) ≤ Fs1 G r := by
                  intro S restC hrR hOR hIR hValR hMR
                  have hSr : S r = false := by
                    have : inComps G c₁ restD r = false := by
                      have := hr_outDk; rw [hDk_eq, inComps_cons, Bool.or_eq_false_iff] at this; exact this.2
                    rw [hOR r this, hS3_r]
                  have hSc1 : S c₁ = false := by rw [hOR c₁ (inComps_r_false G c₁ restD), hS3_c1]
                  have hVA := CompListValid_cons_comp hT hc1d1 comp1.2.1 hValR hIR hd1_not_rest (fun d hd => (hrestD_cs d hd).1)
                  have hIA : ∀ x, inAnyComp (comp1.1 :: restC) x = inComps G c₁ Dk x := by
                    intro x; change (comp1.1.emb.inSet x || inAnyComp restC x) = inComps G c₁ Dk x
                    rw [comp1.2.1, hIR, hDk_eq, inComps_cons]
                  have hMA : ∀ d ∈ comp1.1 :: restC, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a) := by
                    intro d hd a; rcases List.mem_cons.mp hd with rfl | hdR
                    · apply comp1.2.2.1 S; intro x hx
                      rw [hOR x (hdisj1 x hx)]
                      have hxl1 : x ≠ l₁ := fun h => by
                        have := hls_outDk l₁ hl1_mem; rw [hDk_eq, inComps_cons, Bool.or_eq_false_iff] at this
                        rw [← h, hx] at this; exact Bool.noConfusion this.1
                      have hxr : x ≠ r := fun h => by
                        have := hr_outDk; rw [hDk_eq, inComps_cons, Bool.or_eq_false_iff] at this
                        rw [← h, hx] at this; exact Bool.noConfusion this.1
                      have hxc1 : x ≠ c₁ := comp_ne_r hx
                      have hxy1 : x ≠ y₁ := fun h => by
                        have := hly_outDk y₁ hy1_mem; rw [hDk_eq, inComps_cons, Bool.or_eq_false_iff] at this
                        rw [← h, hx] at this; exact Bool.noConfusion this.1
                      dsimp only [S₃]; by_cases hxd1 : x = d₁
                      · subst hxd1; simp [moveCfg_x]
                      · rw [moveCfg_other S₂ hxd1 hxc1 hxy1]
                        dsimp only [S₂]; rw [moveCfg_other S₁ hxl1 hxr hxc1]
                        dsimp only [S₁]; rw [moveCfg_other S₀ hxy1 hxc1 hxr, hS0_Dk d₁ (hDk_eq ▸ List.mem_cons_self) x hx]
                        simp [hxd1]
                    · exact hMR d hdR a
                  have hnd_pegs : (ls' ++ ly).Nodup := List.nodup_append.mpr
                    ⟨hnd_ls', nodup_leafNeighborsEdge G c₁ r, fun x hxs y hxy heq => hly_disj_ls x (hls_eq ▸ List.mem_cons_of_mem _ hxs) (heq ▸ hxy)⟩
                  have hpegs : ∀ p ∈ ls' ++ ly, inAnyComp (comp1.1 :: restC) p = false ∧ S p = true := by
                    intro p hp; rcases List.mem_append.mp hp with hps | hpy
                    · have hp_ls : p ∈ ls := hls_eq ▸ List.mem_cons_of_mem _ hps
                      have hp_outD : inComps G c₁ Dk p = false := hls_outDk p hp_ls
                      have hp_outR : inComps G c₁ restD p = false := by
                        rw [hDk_eq, inComps_cons, Bool.or_eq_false_iff] at hp_outD; exact hp_outD.2
                      have hp_d1 : p ≠ d₁ := fun h => by
                        rw [h, hDk_eq, inComps_cons, comp_self hc1d1] at hp_outD; simp at hp_outD
                      have hp_c1 : p ≠ c₁ := fun h => hc1_not_ls (h ▸ hp_ls)
                      have hp_y1 : p ≠ y₁ := fun h => hly_disj_ls p hp_ls (h ▸ hy1_mem)
                      have hp_l1 : p ≠ l₁ := fun h => hl1_not_ls' (h ▸ hps)
                      have hp_r : p ≠ r := (G.ne_of_adj (mem_leafNeighbors.mp hp_ls).1).symm
                      refine ⟨by rw [hIA, hp_outD], ?_⟩
                      rw [hOR p hp_outR]; dsimp [S₃]; rw [moveCfg_other S₂ hp_d1 hp_c1 hp_y1]
                      dsimp [S₂]; rw [moveCfg_other S₁ hp_l1 hp_r hp_c1]
                      dsimp [S₁]; rw [moveCfg_other S₀ hp_y1 hp_c1 hp_r, hS0_ls p hp_ls]
                    · have hp_outD : inComps G c₁ Dk p = false := hly_outDk p hpy
                      have hp_outR : inComps G c₁ restD p = false := by
                        rw [hDk_eq, inComps_cons, Bool.or_eq_false_iff] at hp_outD; exact hp_outD.2
                      have hp_d1 : p ≠ d₁ := fun h => by
                        rw [h, hDk_eq, inComps_cons, comp_self hc1d1] at hp_outD; simp at hp_outD
                      have hp_c1 : p ≠ c₁ := (G.ne_of_adj (mem_leafNeighborsEdge.mp hpy).1).symm
                      have hp_l1 : p ≠ l₁ := fun h => hly_disj_ls l₁ hl1_mem (h ▸ hpy)
                      have hp_r : p ≠ r := (mem_leafNeighborsEdge.mp hpy).2.2
                      refine ⟨by rw [hIA, hp_outD], ?_⟩
                      rw [hOR p hp_outR]
                      by_cases hpy1 : p = y₁
                      · subst hpy1; exact moveCfg_z S₂ hp_d1.symm hy1_ne_c1.symm
                      · dsimp [S₃]; rw [moveCfg_other S₂ hp_d1 hp_c1 hpy1]
                        dsimp [S₂]; rw [moveCfg_other S₁ hp_l1 hp_r hp_c1]
                        dsimp [S₁]; rw [moveCfg_other S₀ hpy1 hp_c1 hp_r, hS0_ly p hpy]
                  have hle := vertex_c1_combine_bound hT hrc1 hCr_eq (hr3.trans hrR) (comp1.1 :: restC) hVA hIA hMA hSc1
                    (fun l _ ⟨hSr', _⟩ => by rw [hSr] at hSr'; exact Bool.noConfusion hSr') (ls' ++ ly) hnd_pegs hpegs
                  simp only [List.map_cons, sumNat_cons] at hle; exact hle
                have hA := hRun SA restA hrRestA (fun x hx => (hOutRest x hx).1) hInRestA hValRestA hMatchRestA
                have hB := hRun SB restB hrRestB (fun x hx => (hOutRest x hx).2) hInRestB hValRestB hMatchRestB
                have hls_len : ls.length = ls'.length + 1 := by rw [hls_eq]; simp
                have hDk_sum : sumNat (Dk.map (fun d => alpha (induceGraph G (comp G c₁ d)))) =
                    alpha (induceGraph G (comp G c₁ d₁)) + sumNat (restD.map (fun d => alpha (induceGraph G (comp G c₁ d)))) := by
                  rw [hDk_eq, List.map_cons, sumNat_cons]
                rw [sumNat_map_add_one] at hSumRest
                dsimp only [Cr] at hCr_eq
                rw [hCr_eq] at halpha
                simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at halpha
                simp only [List.length_append] at hA hB
                dsimp only [ls, ly, Dk, Fs1] at *
                have hs1_ne0 : (leafNeighborsEdge G c₁ r).length ≠ 0 := by omega
                simp only [hs1_ne0, ↓reduceIte] at halpha_C1
                omega
              · -- s₁ = 0 (ly = [])
                have hs1_0 : ly.length = 0 := by omega
                have hly_nil : ly = [] := List.eq_nil_of_length_eq_zero hs1_0
                by_cases ht1_3 : 3 ≤ Dk.length
                · -- 4d: t₁ ≥ 3 odd, s₁ = 0 -> G8
                  obtain ⟨d₁', d₂, d₃, restD', hDk_eq'⟩ := exists_three_of_len_ge_three (show 3 ≤ Dk.length from ht1_3)
                  have hnd_Dk' : (d₁' :: d₂ :: d₃ :: restD').Nodup := hDk_eq' ▸ nodup_nontrivNeighborsEdge G c₁ r
                  have hnd1 : d₁' ∉ d₂ :: d₃ :: restD' := (List.nodup_cons.mp hnd_Dk').1
                  have hnd2 : d₂ ∉ d₃ :: restD' := (List.nodup_cons.mp (List.nodup_cons.mp hnd_Dk').2).1
                  have hnd3 : d₃ ∉ restD' := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd_Dk').2).2).1
                  have hnd_rest' : restD'.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd_Dk').2).2).2
                  have hrest'_even : restD'.length % 2 = 0 := by
                    have hlen : Dk.length = restD'.length + 3 := by rw [hDk_eq']; simp
                    dsimp only [Dk] at hlen ht1_odd; rw [hlen] at ht1_odd; omega
                  have hd1'_info := hDk_cs d₁' (hDk_eq' ▸ List.mem_cons_self)
                  have hd2_info := hDk_cs d₂ (hDk_eq' ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                  have hd3_info := hDk_cs d₃ (hDk_eq' ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  have hrest'_cs : ∀ d ∈ restD', G.adj c₁ d ∧ 2 ≤ G.deg d :=
                    fun d hd => hDk_cs d (hDk_eq' ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)))
                  have hd12_ne : d₁' ≠ d₂ := fun h => hnd1 (h ▸ List.mem_cons_self)
                  have hd13_ne : d₁' ≠ d₃ := fun h => hnd1 (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
                  have hd23_ne : d₂ ≠ d₃ := fun h => hnd2 (h ▸ List.mem_cons_self)
                  have hl1_outD' : inComps G c₁ Dk l₁ = false := hls_outDk l₁ hl1_mem
                  have hl1_ne_d1' : l₁ ≠ d₁' := fun h => by
                    rw [h, hDk_eq', inComps_cons, comp_self hd1'_info.1] at hl1_outD'; simp at hl1_outD'
                  have hl1_ne_d2 : l₁ ≠ d₂ := fun h => by
                    rw [h, hDk_eq', inComps_cons, inComps_cons, comp_self hd2_info.1] at hl1_outD'; simp at hl1_outD'
                  have hl1_ne_d3 : l₁ ≠ d₃ := fun h => by
                    rw [h, hDk_eq', inComps_cons, inComps_cons, inComps_cons, comp_self hd3_info.1] at hl1_outD'; simp at hl1_outD'
                  let p2 := ihPairedComp hT ih hd2_info.1 hd2_info.2
                  let p3 := ihPairedComp hT ih hd3_info.1 hd3_info.2
                  have hp3'_ne_r : p3.c' ≠ r := fun h => by
                    rw [hDk_eq', inComps_cons, inComps_cons, inComps_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hr_outDk
                    rw [← h, p3.mem_c'] at hr_outDk; exact Bool.noConfusion hr_outDk.2.2.1
                  have hp2'_ne_r : p2.c' ≠ r := fun h => by
                    rw [hDk_eq', inComps_cons, inComps_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hr_outDk
                    rw [← h, p2.mem_c'] at hr_outDk; exact Bool.noConfusion hr_outDk.2.1
                  -- Prefixes A and B
                  let S1A := setTrue (clearHoles S₀ [c₁, l₁, d₁', d₂]) r
                  have hr1A : Reach G S₀ S1A :=
                    gadget_G8_prefix hl1_info.1 hrc1 hd1'_info.1 hd2_info.1 hS0_r (hS0_ls l₁ hl1_mem) hS0_c1
                      (hS0_Dk d₁' (hDk_eq' ▸ List.mem_cons_self) d₁' (comp_self hd1'_info.1))
                      (hS0_Dk d₂ (hDk_eq' ▸ List.mem_cons_of_mem _ List.mem_cons_self) d₂ (comp_self hd2_info.1))
                      hl1_ne_c1 hl1_ne_d1' hl1_ne_d2 hd12_ne
                  let S1B := setTrue (clearHoles S₀ [c₁, l₁, d₁', d₃]) r
                  have hr1B : Reach G S₀ S1B :=
                    gadget_G8_prefix hl1_info.1 hrc1 hd1'_info.1 hd3_info.1 hS0_r (hS0_ls l₁ hl1_mem) hS0_c1
                      (hS0_Dk d₁' (hDk_eq' ▸ List.mem_cons_self) d₁' (comp_self hd1'_info.1))
                      (hS0_Dk d₃ (hDk_eq' ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) d₃ (comp_self hd3_info.1))
                      hl1_ne_c1 hl1_ne_d1' hl1_ne_d3 hd13_ne
                  have hd1'_disj_rest : ∀ x, comp G c₁ d₁' x = true → inComps G c₁ restD' x = false := by
                    intro x hx; rw [Bool.eq_false_iff]; intro hin
                    obtain ⟨d, hd, hxd⟩ := (inComps_iff G c₁ restD' x).mp hin
                    exact hnd1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((comp_unique hT hd1'_info.1 (hrest'_cs d hd).1 hx hxd) ▸ hd)))
                  have hd2_disj_rest : ∀ x, comp G c₁ d₂ x = true → inComps G c₁ restD' x = false := by
                    intro x hx; rw [Bool.eq_false_iff]; intro hin
                    obtain ⟨d, hd, hxd⟩ := (inComps_iff G c₁ restD' x).mp hin
                    exact hnd2 (List.mem_cons_of_mem _ ((comp_unique hT hd2_info.1 (hrest'_cs d hd).1 hx hxd) ▸ hd))
                  have hd3_disj_rest : ∀ x, comp G c₁ d₃ x = true → inComps G c₁ restD' x = false := by
                    intro x hx; rw [Bool.eq_false_iff]; intro hin
                    obtain ⟨d, hd, hxd⟩ := (inComps_iff G c₁ restD' x).mp hin
                    exact hnd3 ((comp_unique hT hd3_info.1 (hrest'_cs d hd).1 hx hxd) ▸ hd)
                  have hc1_ne_d1' := G.ne_of_adj hd1'_info.1
                  have hc1_ne_d2 := G.ne_of_adj hd2_info.1
                  have hc1_ne_d3 := G.ne_of_adj hd3_info.1
                  have hS1A_c1 : S1A c₁ = false := by dsimp [S1A]; rw [setTrue_ne _ (G.ne_of_adj hrc1).symm, clearHoles_mem _ (by simp)]
                  have hS1B_c1 : S1B c₁ = false := by dsimp [S1B]; rw [setTrue_ne _ (G.ne_of_adj hrc1).symm, clearHoles_mem _ (by simp)]
                  have hS1_rest : ∀ (d0 : Fin n) (hd0 : d0 = d₂ ∨ d0 = d₃) (S1 : Fin n → Bool),
                      S1 = setTrue (clearHoles S₀ [c₁, l₁, d₁', d0]) r →
                      ∀ d ∈ restD', ∀ x, comp G c₁ d x = true → S1 x = true := by
                    intro d0 hd0 S1 hS1 d hd x hx
                    have hxr : x ≠ r := fun h => by
                      rw [hDk_eq', inComps_cons, inComps_cons, inComps_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hr_outDk
                      have hin : inComps G c₁ restD' r = true := (inComps_iff G c₁ restD' r).mpr ⟨d, hd, h ▸ hx⟩
                      rw [hr_outDk.2.2.2] at hin; exact Bool.noConfusion hin
                    have hxc1 : x ≠ c₁ := comp_ne_r hx
                    have hxl1 : x ≠ l₁ := fun h => by
                      rw [hDk_eq', inComps_cons, inComps_cons, inComps_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hl1_outD'
                      have hin : inComps G c₁ restD' l₁ = true := (inComps_iff G c₁ restD' l₁).mpr ⟨d, hd, h ▸ hx⟩
                      rw [hl1_outD'.2.2.2] at hin; exact Bool.noConfusion hin
                    have hxd1' : x ≠ d₁' := fun h => by
                      have := hd1'_disj_rest d₁' (comp_self hd1'_info.1)
                      have hin : inComps G c₁ restD' d₁' = true := (inComps_iff G c₁ restD' d₁').mpr ⟨d, hd, h ▸ hx⟩
                      rw [this] at hin; exact Bool.noConfusion hin
                    have hxd0 : x ≠ d0 := fun h => by
                      rcases hd0 with hd0_eq | hd0_eq
                      · have := hd2_disj_rest d₂ (comp_self hd2_info.1)
                        have hin : inComps G c₁ restD' d₂ = true := (inComps_iff G c₁ restD' d₂).mpr ⟨d, hd, hd0_eq ▸ (h ▸ hx)⟩
                        rw [this] at hin; exact Bool.noConfusion hin
                      · have := hd3_disj_rest d₃ (comp_self hd3_info.1)
                        have hin : inComps G c₁ restD' d₃ = true := (inComps_iff G c₁ restD' d₃).mpr ⟨d, hd, hd0_eq ▸ (h ▸ hx)⟩
                        rw [this] at hin; exact Bool.noConfusion hin
                    rw [hS1, setTrue_ne _ hxr, clearHoles_not_mem _ (by simp [hxc1, hxl1, hxd1', hxd0])]
                    exact hS0_Dk d (hDk_eq' ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))) x hx
                  obtain ⟨S2A, S2B, restA, restB, hr2A, hr2B, hOut2, hIn2A, hIn2B,
                    hVal2A, hVal2B, hMatch2A, hMatch2B, hSum2⟩ :=
                    pairEven_two_runs hT c₁ restD' hnd_rest' hrest'_even (fun d hd => (hrest'_cs d hd).1)
                      (ihPairedList hT ih hrest'_cs) S1A S1B hS1A_c1 hS1B_c1
                      (hS1_rest d₂ (Or.inl rfl) S1A rfl) (hS1_rest d₃ (Or.inr rfl) S1B rfl)
                  -- Suffixes:
                  have hr_outRest : inComps G c₁ restD' r = false := by
                    rw [hDk_eq', inComps_cons, inComps_cons, inComps_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hr_outDk
                    exact hr_outDk.2.2.2
                  have hl1_outRest : inComps G c₁ restD' l₁ = false := by
                    rw [hDk_eq', inComps_cons, inComps_cons, inComps_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hl1_outD'
                    exact hl1_outD'.2.2.2
                  have hc1_outRest : inComps G c₁ restD' c₁ = false := inComps_r_false G c₁ restD'
                  -- Shared suffix + combine helper for Run A (`d_hole = d₂, d_fill = d₃`) and Run B (`d_hole = d₃, d_fill = d₂`)
                  have hd2_disj_d3 : ∀ x, comp G c₁ d₂ x = true → comp G c₁ d₃ x = false := fun x hx => by
                    rw [Bool.eq_false_iff]; intro hy; exact hd23_ne (comp_unique hT hd2_info.1 hd3_info.1 hx hy)
                  have hd1'_disj_d2 : ∀ x, comp G c₁ d₁' x = true → comp G c₁ d₂ x = false := fun x hx => by
                    rw [Bool.eq_false_iff]; intro hy; exact hd12_ne (comp_unique hT hd1'_info.1 hd2_info.1 hx hy)
                  have hd1'_disj_d3 : ∀ x, comp G c₁ d₁' x = true → comp G c₁ d₃ x = false := fun x hx => by
                    rw [Bool.eq_false_iff]; intro hy; exact hd13_ne (comp_unique hT hd1'_info.1 hd3_info.1 hx hy)
                  let comp1' := mkCompP3 hT hd1'_info.1
                  have hP3_1' : 2 * card comp1'.1.target ≥ alpha (induceGraph G (comp G c₁ d₁')) - 1 := by
                    rw [comp1'.2.2.2]; exact (ihClaimsComp hT ih hd1'_info.1 hd1'_info.2).P3 _
                  let cD2_at := mkCompAt hT hd2_info.1 p2.ac
                  let cD2_pair := mkCompPair hT hd2_info.1 p2.ac p2.ac'
                  let cD3_at := mkCompAt hT hd3_info.1 p3.ac
                  let cD3_pair := mkCompPair hT hd3_info.1 p3.ac p3.ac'
                  have hd2_ne_r : d₂ ≠ r := fun h => by
                    rw [hDk_eq', inComps_cons, inComps_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hr_outDk
                    rw [← h, comp_self hd2_info.1] at hr_outDk; exact Bool.noConfusion hr_outDk.2.1
                  have hd3_ne_r : d₃ ≠ r := fun h => by
                    rw [hDk_eq', inComps_cons, inComps_cons, inComps_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hr_outDk
                    rw [← h, comp_self hd3_info.1] at hr_outDk; exact Bool.noConfusion hr_outDk.2.2.1
                  have hd1'_ne_r : d₁' ≠ r := fun h => by
                    rw [hDk_eq', inComps_cons, Bool.or_eq_false_iff] at hr_outDk
                    rw [← h, comp_self hd1'_info.1] at hr_outDk; exact Bool.noConfusion hr_outDk.1
                  have hcD3_adj : (induceGraph G (comp G c₁ d₃)).adj p3.ac p3.ac' :=
                    (induceEmb G (comp G c₁ d₃)).map_adj.mpr (by rw [p3.ac_eq, p3.ac'_eq]; exact p3.adj_cc')
                  have hcD2_adj : (induceGraph G (comp G c₁ d₂)).adj p2.ac p2.ac' :=
                    (induceEmb G (comp G c₁ d₂)).map_adj.mpr (by rw [p2.ac_eq, p2.ac'_eq]; exact p2.adj_cc')
                  have hD3_2 : Fs1 (induceGraph G (comp G c₁ d₂)) p2.ac +
                      Fs2 (induceGraph G (comp G c₁ d₂)) p2.ac p2.ac' ≥ alpha (induceGraph G (comp G c₁ d₂)) := by
                    rw [Fs2_symm]; exact (ihClaimsComp hT ih hd2_info.1 hd2_info.2).D3 p2.ac' p2.ac ((induceGraph G _).symm hcD2_adj)
                  have hD3_3 : Fs1 (induceGraph G (comp G c₁ d₃)) p3.ac +
                      Fs2 (induceGraph G (comp G c₁ d₃)) p3.ac p3.ac' ≥ alpha (induceGraph G (comp G c₁ d₃)) := by
                    rw [Fs2_symm]; exact (ihClaimsComp hT ih hd3_info.1 hd3_info.2).D3 p3.ac' p3.ac ((induceGraph G _).symm hcD3_adj)
                  -- Run A: suffix (r, l₁, c₁, d₃, p3.c')
                  let S3A := setTrue (clearHoles S2A [r, d₃, p3.c']) l₁
                  have hr3A : Reach G S2A S3A :=
                    gadget_G8_suffix hl1_info.1 hrc1 hd3_info.1 p3.adj_cc'
                      ((hOut2 r hr_outRest).1.trans (setTrue_self _ r))
                      ((hOut2 l₁ hl1_outRest).1.trans (by dsimp [S1A]; rw [setTrue_ne _ hl1_ne_r, clearHoles_mem _ (by simp)]))
                      ((hOut2 c₁ hc1_outRest).1.trans hS1A_c1)
                      ((hOut2 d₃ (hd3_disj_rest d₃ (comp_self hd3_info.1))).1.trans (by
                        dsimp [S1A]; rw [setTrue_ne _ hd3_ne_r, clearHoles_not_mem _ (by simp [hc1_ne_d3.symm, hl1_ne_d3.symm, hd13_ne.symm, hd23_ne.symm])]
                        exact hS0_Dk d₃ (hDk_eq' ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) d₃ (comp_self hd3_info.1)))
                      ((hOut2 p3.c' (hd3_disj_rest p3.c' p3.mem_c')).1.trans (by
                        have hp3'_ne_c1 : p3.c' ≠ c₁ := comp_ne_r p3.mem_c'
                        have hp3'_ne_l1 : p3.c' ≠ l₁ := fun h => by
                          rw [hDk_eq', inComps_cons, inComps_cons, inComps_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hl1_outD'
                          rw [← h, p3.mem_c'] at hl1_outD'; exact Bool.noConfusion hl1_outD'.2.2.1
                        have hp3'_ne_d1' : p3.c' ≠ d₁' := fun h => by
                          exact Bool.noConfusion ((hd1'_disj_d3 d₁' (comp_self hd1'_info.1)).symm.trans (h ▸ p3.mem_c'))
                        have hp3'_ne_d2 : p3.c' ≠ d₂ := fun h => by
                          exact Bool.noConfusion ((hd2_disj_d3 d₂ (comp_self hd2_info.1)).symm.trans (h ▸ p3.mem_c'))
                        dsimp [S1A]; rw [setTrue_ne _ hp3'_ne_r, clearHoles_not_mem _ (by simp [hp3'_ne_c1, hp3'_ne_l1, hp3'_ne_d1', hp3'_ne_d2])]
                        exact hS0_Dk d₃ (hDk_eq' ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) p3.c' p3.mem_c'))
                      hl1_ne_c1 hd3_ne_r hp3'_ne_r
                  -- Run B: suffix (r, l₁, c₁, d₂, p2.c')
                  let S3B := setTrue (clearHoles S2B [r, d₂, p2.c']) l₁
                  have hr3B : Reach G S2B S3B :=
                    gadget_G8_suffix hl1_info.1 hrc1 hd2_info.1 p2.adj_cc'
                      ((hOut2 r hr_outRest).2.trans (setTrue_self _ r))
                      ((hOut2 l₁ hl1_outRest).2.trans (by dsimp [S1B]; rw [setTrue_ne _ hl1_ne_r, clearHoles_mem _ (by simp)]))
                      ((hOut2 c₁ hc1_outRest).2.trans hS1B_c1)
                      ((hOut2 d₂ (hd2_disj_rest d₂ (comp_self hd2_info.1))).2.trans (by
                        dsimp [S1B]; rw [setTrue_ne _ hd2_ne_r, clearHoles_not_mem _ (by simp [hc1_ne_d2.symm, hl1_ne_d2.symm, hd12_ne.symm, hd23_ne])]
                        exact hS0_Dk d₂ (hDk_eq' ▸ List.mem_cons_of_mem _ List.mem_cons_self) d₂ (comp_self hd2_info.1)))
                      ((hOut2 p2.c' (hd2_disj_rest p2.c' p2.mem_c')).2.trans (by
                        have hp2'_ne_c1 : p2.c' ≠ c₁ := comp_ne_r p2.mem_c'
                        have hp2'_ne_l1 : p2.c' ≠ l₁ := fun h => by
                          rw [hDk_eq', inComps_cons, inComps_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hl1_outD'
                          rw [← h, p2.mem_c'] at hl1_outD'; exact Bool.noConfusion hl1_outD'.2.1
                        have hp2'_ne_d1' : p2.c' ≠ d₁' := fun h => by
                          exact Bool.noConfusion ((hd1'_disj_d2 d₁' (comp_self hd1'_info.1)).symm.trans (h ▸ p2.mem_c'))
                        have hp2'_ne_d3 : p2.c' ≠ d₃ := fun h =>
                          Bool.noConfusion ((hd2_disj_d3 p2.c' p2.mem_c').symm.trans
                            (by rw [h]; exact comp_self hd3_info.1 : comp G c₁ d₃ p2.c' = true))
                        dsimp [S1B]; rw [setTrue_ne _ hp2'_ne_r, clearHoles_not_mem _ (by simp [hp2'_ne_c1, hp2'_ne_l1, hp2'_ne_d1', hp2'_ne_d3])]
                        exact hS0_Dk d₂ (hDk_eq' ▸ List.mem_cons_of_mem _ List.mem_cons_self) p2.c' p2.mem_c'))
                      hl1_ne_c1 hd2_ne_r hp2'_ne_r
                  -- Valid + combine helper for G8 runs
                  have hCombineG8 : ∀ (d_hole d_fill : Fin n) (hd_hole_ne : d_hole ≠ d_fill)
                      (cHole cFill : CompData G)
                      (hCH_in : ∀ x, cHole.emb.inSet x = comp G c₁ d_hole x)
                      (hCF_in : ∀ x, cFill.emb.inSet x = comp G c₁ d_fill x)
                      (S1 S2 S3 : Fin n → Bool) (restC : List (CompData G)) (p_fill : PairedComp G c₁ d_fill),
                      Reach G S₀ S3 →
                      (S3 = setTrue (clearHoles S2 [r, d_fill, p_fill.c']) l₁) →
                      (∀ x, inComps G c₁ restD' x = false → S2 x = S1 x) →
                      (S1 = setTrue (clearHoles S₀ [c₁, l₁, d₁', d_hole]) r) →
                      (∀ x, inAnyComp restC x = inComps G c₁ restD' x) →
                      CompListValid restC →
                      (∀ d ∈ restC, ∀ a : Fin d.m, S2 (d.emb.toFun a) = !(d.hole a)) →
                      ((d_hole = d₂ ∧ d_fill = d₃) ∨ (d_hole = d₃ ∧ d_fill = d₂)) →
                      G.adj c₁ d_hole → G.adj c₁ d_fill →
                      d₁' ≠ d_hole → d₁' ≠ d_fill →
                      (∀ x, comp G c₁ d_hole x = true → inComps G c₁ restD' x = false) →
                      (∀ x, comp G c₁ d_fill x = true → inComps G c₁ restD' x = false) →
                      (∀ a : Fin cHole.m, S3 (cHole.emb.toFun a) = !(cHole.hole a)) →
                      (∀ a : Fin cFill.m, S3 (cFill.emb.toFun a) = !(cFill.hole a)) →
                      ls.length + (card comp1'.1.target + card cHole.target + card cFill.target +
                        sumNat (restC.map (fun d => card d.target))) ≤ Fs1 G r := by
                    intro d_hole d_fill hd_ne cHole cFill hCH_in hCF_in S1 S2 S3 restC p_fill
                      hr3 hS3_eq hO2 hS1_eq hIR hValR hMR hd_mem hadj_h hadj_f h1h h1f hhr hfr hMH hMF
                    let c_list := comp1'.1 :: cHole :: cFill :: restC
                    have hf_not_rest : d_fill ∉ restD' := by
                      rcases hd_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩
                      · exact hnd3
                      · exact fun h => hnd2 (List.mem_cons_of_mem _ h)
                    have hh_not_rest : d_hole ∉ restD' := by
                      rcases hd_mem with ⟨rfl, _⟩ | ⟨rfl, _⟩
                      · exact fun h => hnd2 (List.mem_cons_of_mem _ h)
                      · exact hnd3
                    have hval_cf : CompListValid (cFill :: restC) :=
                      CompListValid_cons_comp hT hadj_f hCF_in hValR hIR hf_not_rest (fun d hd => (hrest'_cs d hd).1)
                    have hval_ch : CompListValid (cHole :: cFill :: restC) :=
                      CompListValid_cons_comp hT hadj_h hCH_in hval_cf
                        (fun x => by
                          change (cFill.emb.inSet x || inAnyComp restC x) = inComps G c₁ (d_fill :: restD') x
                          rw [hCF_in, hIR, inComps_cons])
                        (fun h => by rcases List.mem_cons.mp h with h | h; exact hd_ne h; exact hh_not_rest h)
                        (fun d hd => by rcases List.mem_cons.mp hd with rfl | hdr; exact hadj_f; exact (hrest'_cs d hdr).1)
                    have hval_all : CompListValid c_list :=
                      CompListValid_cons_comp hT hd1'_info.1 comp1'.2.1 hval_ch
                        (fun x => by
                          change (cHole.emb.inSet x || (cFill.emb.inSet x || inAnyComp restC x)) =
                            inComps G c₁ (d_hole :: d_fill :: restD') x
                          rw [hCH_in, hCF_in, hIR, inComps_cons, inComps_cons])
                        (fun h => by
                          rcases List.mem_cons.mp h with h | h
                          · exact h1h h
                          · rcases List.mem_cons.mp h with h | h
                            · exact h1f h
                            · exact hnd1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
                        (fun d hd => by
                          rcases List.mem_cons.mp hd with rfl | hd'
                          · exact hadj_h
                          · rcases List.mem_cons.mp hd' with rfl | hdr; exact hadj_f; exact (hrest'_cs d hdr).1)
                    have hIC : ∀ x, inAnyComp c_list x = inComps G c₁ Dk x := by
                      intro x
                      have hperm : ∀ x, inComps G c₁ (d₁' :: d_hole :: d_fill :: restD') x = inComps G c₁ Dk x := by
                        intro x; rw [hDk_eq']
                        rcases hd_mem with ⟨hd_h, hd_f⟩ | ⟨hd_h, hd_f⟩
                        · rw [hd_h, hd_f]
                        · rw [hd_h, hd_f]; simp only [inComps_cons]
                          cases comp G c₁ d₁' x <;> cases comp G c₁ d₃ x <;> cases comp G c₁ d₂ x <;> rfl
                      change (comp1'.1.emb.inSet x || (cHole.emb.inSet x || (cFill.emb.inSet x || inAnyComp restC x))) = inComps G c₁ Dk x
                      rw [comp1'.2.1, hCH_in, hCF_in, hIR, ← hperm x, inComps_cons, inComps_cons, inComps_cons]
                    have hS3_r : S3 r = false := by
                      rw [hS3_eq, setTrue_ne _ hl1_ne_r.symm, clearHoles_mem _ (by simp)]
                    have hS3_c1 : S3 c₁ = false := by
                      have hc1_ne_pfill : c₁ ≠ p_fill.c' := (comp_ne_r p_fill.mem_c').symm
                      rw [hS3_eq, setTrue_ne _ hl1_ne_c1.symm, clearHoles_not_mem _ (by simp [(G.ne_of_adj hrc1).symm, G.ne_of_adj hadj_f, hc1_ne_pfill])]
                      rw [hO2 c₁ hc1_outRest, hS1_eq, setTrue_ne _ (G.ne_of_adj hrc1).symm, clearHoles_mem _ (by simp)]
                    have hMC : ∀ d ∈ c_list, ∀ a : Fin d.m, S3 (d.emb.toFun a) = !(d.hole a) := by
                      intro d hd a; simp only [c_list, List.mem_cons] at hd
                      rcases hd with rfl | rfl | rfl | hdR
                      · apply comp1'.2.2.1 S3; intro x hx
                        have hx_ne_l1 : x ≠ l₁ := fun h => by
                          have := hls_outDk l₁ hl1_mem; rw [hDk_eq', inComps_cons, ← h, hx] at this; exact Bool.noConfusion this
                        have hx_ne_r : x ≠ r := fun h => by
                          have := hr_outDk; rw [hDk_eq', inComps_cons, ← h, hx] at this; exact Bool.noConfusion this
                        have hx_ne_df : x ≠ d_fill := fun h => h1f (comp_unique hT hd1'_info.1 hadj_f hx (h.symm ▸ comp_self hadj_f))
                        have hx_ne_pf : x ≠ p_fill.c' := fun h => h1f (comp_unique hT hd1'_info.1 hadj_f hx (h.symm ▸ p_fill.mem_c'))
                        have hx_ne_c1 : x ≠ c₁ := comp_ne_r hx
                        have hx_ne_dh : x ≠ d_hole := fun h => h1h (comp_unique hT hd1'_info.1 hadj_h hx (h.symm ▸ comp_self hadj_h))
                        rw [hS3_eq, setTrue_ne _ hx_ne_l1, clearHoles_not_mem _ (by simp [hx_ne_r, hx_ne_df, hx_ne_pf])]
                        rw [hO2 x (hd1'_disj_rest x hx), hS1_eq, setTrue_ne _ hx_ne_r]
                        by_cases hxd1' : x = d₁'
                        · subst hxd1'; rw [clearHoles_mem _ (by simp)]; simp
                        · rw [clearHoles_not_mem _ (by simp [hx_ne_c1, hx_ne_l1, hxd1', hx_ne_dh])]
                          rw [hS0_Dk d₁' (hDk_eq' ▸ List.mem_cons_self) x hx]; simp [hxd1']
                      · exact hMH a
                      · exact hMF a
                      · have hmemR : inComps G c₁ restD' (d.emb.toFun a) = true := by
                          rw [← hIR]; simp only [inAnyComp, List.any_eq_true]; exact ⟨d, hdR, d.emb.inSet_toFun a⟩
                        have hnin : d.emb.toFun a ∉ [r, d_fill, p_fill.c'] := by
                          simp only [List.mem_cons, List.not_mem_nil, or_false]
                          rintro (h | h | h)
                          · rw [h, hr_outRest] at hmemR; exact Bool.noConfusion hmemR
                          · rw [h, hfr d_fill (comp_self hadj_f)] at hmemR; exact Bool.noConfusion hmemR
                          · rw [h, hfr p_fill.c' p_fill.mem_c'] at hmemR; exact Bool.noConfusion hmemR
                        have hne_l1 : d.emb.toFun a ≠ l₁ := fun h => by
                          rw [h, hl1_outRest] at hmemR; exact Bool.noConfusion hmemR
                        rw [hS3_eq, setTrue_ne _ hne_l1, clearHoles_not_mem _ hnin]; exact hMR d hdR a
                    have hpegs : ∀ p ∈ ls, inAnyComp c_list p = false ∧ S3 p = true := by
                      intro p hp
                      refine ⟨by rw [hIC, hls_outDk p hp], ?_⟩
                      by_cases hpl1 : p = l₁
                      · subst hpl1; rw [hS3_eq, setTrue_self]
                      · have hp_outR : inComps G c₁ restD' p = false := by
                          have ho := hls_outDk p hp; rw [hDk_eq', inComps_cons, inComps_cons, inComps_cons,
                            Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at ho
                          exact ho.2.2.2
                        have hp_outD := hls_outDk p hp
                        have hp_ne_r : p ≠ r := (G.ne_of_adj (mem_leafNeighbors.mp hp).1).symm
                        have hp_ne_c1 : p ≠ c₁ := fun h => hc1_not_ls (h ▸ hp)
                        have hp_ne_df : p ≠ d_fill := fun h => by
                          have ho := hp_outD; rw [hDk_eq'] at ho
                          rcases hd_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩
                          · rw [inComps_cons, inComps_cons, inComps_cons, h, comp_self hadj_f] at ho; simp at ho
                          · rw [inComps_cons, inComps_cons, h, comp_self hadj_f] at ho; simp at ho
                        have hp_ne_pf : p ≠ p_fill.c' := fun h => by
                          have ho := hp_outD; rw [hDk_eq'] at ho
                          rcases hd_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩
                          · rw [inComps_cons, inComps_cons, inComps_cons, h, p_fill.mem_c'] at ho; simp at ho
                          · rw [inComps_cons, inComps_cons, h, p_fill.mem_c'] at ho; simp at ho
                        have hp_ne_d1' : p ≠ d₁' := fun h => by
                          have ho := hp_outD; rw [hDk_eq', inComps_cons, h, comp_self hd1'_info.1] at ho; simp at ho
                        have hp_ne_dh : p ≠ d_hole := fun h => by
                          have ho := hp_outD; rw [hDk_eq'] at ho
                          rcases hd_mem with ⟨rfl, _⟩ | ⟨rfl, _⟩
                          · rw [inComps_cons, inComps_cons, h, comp_self hadj_h] at ho; simp at ho
                          · rw [inComps_cons, inComps_cons, inComps_cons, h, comp_self hadj_h] at ho; simp at ho
                        rw [hS3_eq, setTrue_ne _ hpl1, clearHoles_not_mem _ (by simp [hp_ne_r, hp_ne_df, hp_ne_pf])]
                        rw [hO2 p hp_outR, hS1_eq, setTrue_ne _ hp_ne_r,
                          clearHoles_not_mem _ (by simp [hp_ne_c1, hpl1, hp_ne_d1', hp_ne_dh])]
                        exact hS0_ls p hp
                    have hle := vertex_c1_combine_bound hT hrc1 hCr_eq hr3 c_list hval_all hIC hMC hS3_c1
                      (fun l _ ⟨hSr', _⟩ => by rw [hS3_r] at hSr'; exact Bool.noConfusion hSr')
                      ls (nodup_leafNeighbors G r) hpegs
                    simp only [c_list, List.map_cons, sumNat_cons] at hle
                    dsimp only [Fs1] at hle ⊢; omega
                  have hA := hCombineG8 d₂ d₃ hd23_ne cD2_at.1 cD3_pair.1 cD2_at.2.1 cD3_pair.2.1
                    S1A S2A S3A restA p3 (hr1A.trans (hr2A.trans hr3A)) rfl
                    (fun x hx => (hOut2 x hx).1) rfl hIn2A hVal2A hMatch2A
                    (Or.inl ⟨rfl, rfl⟩) hd2_info.1 hd3_info.1 hd12_ne hd13_ne hd2_disj_rest hd3_disj_rest
                    (fun a => by
                      apply cD2_at.2.2.1 S3A; intro x hx
                      have hx_ne_l1 : x ≠ l₁ := fun h => by
                        rw [hDk_eq', inComps_cons, inComps_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hl1_outD'
                        rw [← h, hx] at hl1_outD'; exact Bool.noConfusion hl1_outD'.2.1
                      have hx_ne_r : x ≠ r := fun h => by
                        rw [hDk_eq', inComps_cons, inComps_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hr_outDk
                        rw [← h, hx] at hr_outDk; exact Bool.noConfusion hr_outDk.2.1
                      have hx_ne_d3 : x ≠ d₃ := fun h =>
                        Bool.noConfusion ((hd2_disj_d3 x hx).symm.trans
                          (by rw [h]; exact comp_self hd3_info.1 : comp G c₁ d₃ x = true))
                      have hx_ne_p3' : x ≠ p3.c' := fun h => Bool.noConfusion ((hd2_disj_d3 x hx).symm.trans (h ▸ p3.mem_c'))
                      have hx_ne_c1 : x ≠ c₁ := comp_ne_r hx
                      have hx_ne_d1' : x ≠ d₁' := fun h => Bool.noConfusion ((hd1'_disj_d2 d₁' (comp_self hd1'_info.1)).symm.trans (h ▸ hx))
                      rw [p2.ac_eq]; dsimp only [S3A]; rw [setTrue_ne _ hx_ne_l1, clearHoles_not_mem _ (by simp [hx_ne_r, hx_ne_d3, hx_ne_p3'])]
                      rw [(hOut2 x (hd2_disj_rest x hx)).1]; dsimp only [S1A]; rw [setTrue_ne _ hx_ne_r]
                      by_cases hxd2 : x = d₂
                      · subst hxd2; rw [clearHoles_mem _ (by simp)]; simp
                      · rw [clearHoles_not_mem _ (by simp [hx_ne_c1, hx_ne_l1, hx_ne_d1', hxd2])]
                        rw [hS0_Dk d₂ (hDk_eq' ▸ List.mem_cons_of_mem _ List.mem_cons_self) x hx]; simp [hxd2])
                    (fun a => by
                      apply cD3_pair.2.2.1 S3A; intro x hx
                      have hx_ne_l1 : x ≠ l₁ := fun h => by
                        rw [hDk_eq', inComps_cons, inComps_cons, inComps_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hl1_outD'
                        rw [← h, hx] at hl1_outD'; exact Bool.noConfusion hl1_outD'.2.2.1
                      have hx_ne_r : x ≠ r := fun h => by
                        rw [hDk_eq', inComps_cons, inComps_cons, inComps_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hr_outDk
                        rw [← h, hx] at hr_outDk; exact Bool.noConfusion hr_outDk.2.2.1
                      have hx_ne_c1 : x ≠ c₁ := comp_ne_r hx
                      have hx_ne_d1' : x ≠ d₁' := fun h => Bool.noConfusion ((hd1'_disj_d3 d₁' (comp_self hd1'_info.1)).symm.trans (h ▸ hx))
                      have hx_ne_d2 : x ≠ d₂ := fun h => Bool.noConfusion ((hd2_disj_d3 d₂ (comp_self hd2_info.1)).symm.trans (h ▸ hx))
                      rw [p3.ac_eq, p3.ac'_eq]; dsimp only [S3A]; rw [setTrue_ne _ hx_ne_l1]
                      by_cases hxd3 : x = d₃ ∨ x = p3.c'
                      · simp only [hxd3, ↓reduceIte]; rcases hxd3 with rfl | rfl <;> exact clearHoles_mem _ (by simp)
                      · have h1 : x ≠ d₃ ∧ x ≠ p3.c' := ⟨fun h => hxd3 (Or.inl h), fun h => hxd3 (Or.inr h)⟩
                        simp only [hxd3, ↓reduceIte]
                        rw [clearHoles_not_mem _ (by simp [hx_ne_r, h1.1, h1.2]), (hOut2 x (hd3_disj_rest x hx)).1]
                        dsimp only [S1A]; rw [setTrue_ne _ hx_ne_r, clearHoles_not_mem _ (by simp [hx_ne_c1, hx_ne_l1, hx_ne_d1', hx_ne_d2])]
                        exact hS0_Dk d₃ (hDk_eq' ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) x hx)
                  have hB := hCombineG8 d₃ d₂ hd23_ne.symm cD3_at.1 cD2_pair.1 cD3_at.2.1 cD2_pair.2.1
                    S1B S2B S3B restB p2 (hr1B.trans (hr2B.trans hr3B)) rfl
                    (fun x hx => (hOut2 x hx).2) rfl hIn2B hVal2B hMatch2B
                    (Or.inr ⟨rfl, rfl⟩) hd3_info.1 hd2_info.1 hd13_ne hd12_ne hd3_disj_rest hd2_disj_rest
                    (fun a => by
                      apply cD3_at.2.2.1 S3B; intro x hx
                      have hx_ne_l1 : x ≠ l₁ := fun h => by
                        rw [hDk_eq', inComps_cons, inComps_cons, inComps_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hl1_outD'
                        rw [← h, hx] at hl1_outD'; exact Bool.noConfusion hl1_outD'.2.2.1
                      have hx_ne_r : x ≠ r := fun h => by
                        rw [hDk_eq', inComps_cons, inComps_cons, inComps_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hr_outDk
                        rw [← h, hx] at hr_outDk; exact Bool.noConfusion hr_outDk.2.2.1
                      have hx_ne_d2 : x ≠ d₂ := fun h => Bool.noConfusion ((hd2_disj_d3 d₂ (comp_self hd2_info.1)).symm.trans (h ▸ hx))
                      have hx_ne_p2' : x ≠ p2.c' := fun h => Bool.noConfusion ((hd2_disj_d3 p2.c' p2.mem_c').symm.trans (h ▸ hx))
                      have hx_ne_c1 : x ≠ c₁ := comp_ne_r hx
                      have hx_ne_d1' : x ≠ d₁' := fun h => Bool.noConfusion ((hd1'_disj_d3 d₁' (comp_self hd1'_info.1)).symm.trans (h ▸ hx))
                      rw [p3.ac_eq]; dsimp only [S3B]; rw [setTrue_ne _ hx_ne_l1, clearHoles_not_mem _ (by simp [hx_ne_r, hx_ne_d2, hx_ne_p2'])]
                      rw [(hOut2 x (hd3_disj_rest x hx)).2]; dsimp only [S1B]; rw [setTrue_ne _ hx_ne_r]
                      by_cases hxd3 : x = d₃
                      · subst hxd3; rw [clearHoles_mem _ (by simp)]; simp
                      · rw [clearHoles_not_mem _ (by simp [hx_ne_c1, hx_ne_l1, hx_ne_d1', hxd3])]
                        rw [hS0_Dk d₃ (hDk_eq' ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) x hx]; simp [hxd3])
                    (fun a => by
                      apply cD2_pair.2.2.1 S3B; intro x hx
                      have hx_ne_l1 : x ≠ l₁ := fun h => by
                        rw [hDk_eq', inComps_cons, inComps_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hl1_outD'
                        rw [← h, hx] at hl1_outD'; exact Bool.noConfusion hl1_outD'.2.1
                      have hx_ne_r : x ≠ r := fun h => by
                        rw [hDk_eq', inComps_cons, inComps_cons, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hr_outDk
                        rw [← h, hx] at hr_outDk; exact Bool.noConfusion hr_outDk.2.1
                      have hx_ne_c1 : x ≠ c₁ := comp_ne_r hx
                      have hx_ne_d1' : x ≠ d₁' := fun h => Bool.noConfusion ((hd1'_disj_d2 d₁' (comp_self hd1'_info.1)).symm.trans (h ▸ hx))
                      have hx_ne_d3 : x ≠ d₃ := fun h =>
                        Bool.noConfusion ((hd2_disj_d3 x hx).symm.trans
                          (by rw [h]; exact comp_self hd3_info.1 : comp G c₁ d₃ x = true))
                      rw [p2.ac_eq, p2.ac'_eq]; dsimp only [S3B]; rw [setTrue_ne _ hx_ne_l1]
                      by_cases hxd2 : x = d₂ ∨ x = p2.c'
                      · simp only [hxd2, ↓reduceIte]; rcases hxd2 with rfl | rfl <;> exact clearHoles_mem _ (by simp)
                      · have h1 : x ≠ d₂ ∧ x ≠ p2.c' := ⟨fun h => hxd2 (Or.inl h), fun h => hxd2 (Or.inr h)⟩
                        simp only [hxd2, ↓reduceIte]
                        rw [clearHoles_not_mem _ (by simp [hx_ne_r, h1.1, h1.2]), (hOut2 x (hd2_disj_rest x hx)).2]
                        dsimp only [S1B]; rw [setTrue_ne _ hx_ne_r, clearHoles_not_mem _ (by simp [hx_ne_c1, hx_ne_l1, hx_ne_d1', hx_ne_d3])]
                        exact hS0_Dk d₂ (hDk_eq' ▸ List.mem_cons_of_mem _ List.mem_cons_self) x hx)
                  rw [← cD2_at.2.2.2, ← cD2_pair.2.2.2] at hD3_2
                  rw [← cD3_at.2.2.2, ← cD3_pair.2.2.2] at hD3_3
                  rw [sumNat_map_add_one] at hSum2
                  have hDk_sum : sumNat (Dk.map (fun d => alpha (induceGraph G (comp G c₁ d)))) =
                      alpha (induceGraph G (comp G c₁ d₁')) + alpha (induceGraph G (comp G c₁ d₂)) +
                      alpha (induceGraph G (comp G c₁ d₃)) + sumNat (restD'.map (fun d => alpha (induceGraph G (comp G c₁ d)))) := by
                    rw [hDk_eq']; simp only [List.map_cons, sumNat_cons]; omega
                  dsimp only [Cr] at hCr_eq
                  rw [hCr_eq] at halpha
                  simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at halpha
                  dsimp only [ls, ly, Dk, Fs1] at *
                  simp only [hs1_0, ↓reduceIte] at halpha_C1
                  omega
                · -- 4e: t₁ = 1, s₁ = 0 (`Dk = [d₁]`)
                  have ht1_1 : Dk.length = 1 := by omega
                  have hrestD_nil : restD = [] := by
                    have hlen : Dk.length = restD.length + 1 := by rw [hDk_eq]; simp
                    dsimp only [Dk] at hlen ht1_1; rw [hlen] at ht1_1; exact List.eq_nil_of_length_eq_zero (by omega)
                  have hDk_sing : Dk = [d₁] := by rw [hDk_eq, hrestD_nil]
                  have hC1_deg2 := alpha_Tu_deg2_le hT (G.symm hrc1) hc1d1 hly_nil hDk_sing
                  have hD1_eq : comp G r c₁ = comp G r c₁ := rfl
                  let lz := leafNeighborsEdge G d₁ c₁
                  let Ek := nontrivNeighborsEdge G d₁ c₁
                  have hEk_cs : ∀ e ∈ Ek, G.adj d₁ e ∧ 2 ≤ G.deg e := fun e he =>
                    ⟨(mem_nontrivNeighborsEdge.mp he).1, (mem_nontrivNeighborsEdge.mp he).2.1⟩
                  have hS0_d1 : S₀ d₁ = true := hS0_Dk d₁ (hDk_sing ▸ List.mem_cons_self) d₁ (comp_self hc1d1)
                  have hS0_lz : ∀ z ∈ lz, S₀ z = true := fun z hz =>
                    hS0_Dk d₁ (hDk_sing ▸ List.mem_cons_self) z
                      (comp_walkOn_mem (comp_self hc1d1) (.cons (decide_eq_true (G.ne_of_adj hc1d1).symm)
                        (mem_leafNeighborsEdge.mp hz).1 (.nil (decide_eq_true (mem_leafNeighborsEdge.mp hz).2.2))))
                  have hS0_Ek : ∀ e ∈ Ek, ∀ x, comp G d₁ e x = true → S₀ x = true := fun e he x hx =>
                    hS0_Dk d₁ (hDk_sing ▸ List.mem_cons_self) x
                      (comp_sub_edge hT (G.symm hc1d1) (hEk_cs e he).1 (mem_nontrivNeighborsEdge.mp he).2.2 hx)
                  have hls_disj_lz : ∀ x, x ∈ ls → x ∈ lz → False := fun x hxr hxz => by
                    have hx_ne_c1 : x ≠ c₁ := fun h => by have := (mem_leafNeighbors.mp hxr).2; rw [h] at this; omega
                    have hx_r : comp G c₁ r x = true := comp_walkOn_mem (comp_self (G.symm hrc1))
                      (.cons (decide_eq_true (G.ne_of_adj hrc1)) (mem_leafNeighbors.mp hxr).1
                        (.nil (decide_eq_true hx_ne_c1)))
                    have hx_d1 : comp G c₁ d₁ x = true := comp_walkOn_mem (comp_self hc1d1)
                      (.cons (decide_eq_true (G.ne_of_adj hc1d1).symm) (mem_leafNeighborsEdge.mp hxz).1
                        (.nil (decide_eq_true (mem_leafNeighborsEdge.mp hxz).2.2)))
                    exact hd1_ne_r (comp_unique hT hc1d1 (G.symm hrc1) hx_d1 hx_r)
                  have hlz_outEk : ∀ z ∈ lz, inComps G d₁ Ek z = false := by
                    intro z hz; rw [Bool.eq_false_iff]; intro hin
                    obtain ⟨e, he, hze⟩ := (inComps_iff G d₁ Ek z).mp hin
                    have hz_deg1 : G.deg z = 1 := (mem_leafNeighborsEdge.mp hz).2.1
                    have hle := comp_unique_neighbor hT (hEk_cs e he).1 hze (mem_leafNeighborsEdge.mp hz).1
                    subst hle; have := (hEk_cs z he).2; omega
                  have hls_outEk : ∀ l ∈ ls, inComps G d₁ Ek l = false := by
                    intro l hl; rw [Bool.eq_false_iff]; intro hin
                    obtain ⟨e, he, hle⟩ := (inComps_iff G d₁ Ek l).mp hin
                    have hl_ne_c1 : l ≠ c₁ := fun h => by have := (mem_leafNeighbors.mp hl).2; rw [h] at this; omega
                    have hx_d1 : comp G c₁ d₁ l = true :=
                      comp_sub_edge hT (G.symm hc1d1) (hEk_cs e he).1 (mem_nontrivNeighborsEdge.mp he).2.2 hle
                    have hx_r : comp G c₁ r l = true := comp_walkOn_mem (comp_self (G.symm hrc1))
                      (.cons (decide_eq_true (G.ne_of_adj hrc1)) (mem_leafNeighbors.mp hl).1
                        (.nil (decide_eq_true hl_ne_c1)))
                    exact hd1_ne_r (comp_unique hT hc1d1 (G.symm hrc1) hx_d1 hx_r)
                  have hr_outEk : inComps G d₁ Ek r = false := by
                    rw [Bool.eq_false_iff]; intro hin
                    obtain ⟨e, he, hre⟩ := (inComps_iff G d₁ Ek r).mp hin
                    have hx_d1 : comp G c₁ d₁ r = true :=
                      comp_sub_edge hT (G.symm hc1d1) (hEk_cs e he).1 (mem_nontrivNeighborsEdge.mp he).2.2 hre
                    exact hd1_ne_r (comp_unique hT hc1d1 (G.symm hrc1) hx_d1 (comp_self (G.symm hrc1)))
                  have hc1_outEk : inComps G d₁ Ek c₁ = false := by
                    rw [Bool.eq_false_iff]; intro hin
                    obtain ⟨e, he, hce⟩ := (inComps_iff G d₁ Ek c₁).mp hin
                    exact (mem_nontrivNeighborsEdge.mp he).2.2
                      (comp_unique hT (hEk_cs e he).1 (G.symm hc1d1) hce (comp_self (G.symm hc1d1)))
                  have hd1_not_ls : d₁ ∉ ls := fun h => by have := (mem_leafNeighbors.mp h).2; omega
                  have hd1_not_lz : d₁ ∉ lz := fun h => G.loopless d₁ (mem_leafNeighborsEdge.mp h).1
                  have hr_not_lz : r ∉ lz := fun h =>
                    hd1_ne_r (comp_unique hT hc1d1 (G.symm hrc1)
                      (comp_walkOn_mem (comp_self hc1d1) (.cons (decide_eq_true (G.ne_of_adj hc1d1).symm)
                        (mem_leafNeighborsEdge.mp h).1 (.nil (decide_eq_true (mem_leafNeighborsEdge.mp h).2.2))))
                      (comp_self (G.symm hrc1)))
                  have hc1_not_lz : c₁ ∉ lz := fun h => (mem_leafNeighborsEdge.mp h).2.2 rfl
                  have hl1_ne_d1 : l₁ ≠ d₁ := fun h => hd1_not_ls (h ▸ hl1_mem)
                  -- First 2 moves shared by t₂ even and t₂ odd s₂ ≥ 1: d₁ → c₁ → r, l₁ → r → c₁
                  let S1' := moveCfg S₀ d₁ c₁ r
                  have hr1' : Reach G S₀ S1' :=
                    (Reach.refl S₀).move d₁ c₁ r (G.symm hc1d1) (G.symm hrc1) hS0_d1 hS0_c1 hS0_r
                  have hS1'_l1 : S1' l₁ = true := by
                    dsimp [S1']; rw [moveCfg_other S₀ hl1_ne_d1 hl1_ne_c1 hl1_ne_r, hS0_ls l₁ hl1_mem]
                  have hS1'_r : S1' r = true := moveCfg_z S₀ hd1_ne_r (G.ne_of_adj hrc1).symm
                  have hS1'_c1 : S1' c₁ = false := moveCfg_y S₀ (G.ne_of_adj hc1d1).symm
                  let S2' := moveCfg S1' l₁ r c₁
                  have hr2' : Reach G S₀ S2' := hr1'.move l₁ r c₁ (G.symm hl1_info.1) hrc1 hS1'_l1 hS1'_r hS1'_c1
                  have hS2'_r : S2' r = false := moveCfg_y S1' hl1_ne_r
                  have hS2'_l1 : S2' l₁ = false := moveCfg_x S1' _ _ _
                  have hS2'_c1 : S2' c₁ = true := moveCfg_z S1' hl1_ne_c1 (G.ne_of_adj hrc1)
                  have hS2'_d1 : S2' d₁ = false := by
                    dsimp [S2']; rw [moveCfg_other S1' hl1_ne_d1.symm hd1_ne_r (G.ne_of_adj hc1d1).symm]
                    exact moveCfg_x S₀ _ _ _
                  have hS2'_Ek : ∀ e ∈ Ek, ∀ x, comp G d₁ e x = true → S2' x = true := fun e he x hx => by
                    have hxd1 : x ≠ d₁ := comp_ne_r hx
                    have hxc1 : x ≠ c₁ := fun h => by
                      have := hc1_outEk; rw [Bool.eq_false_iff] at this
                      exact this ((inComps_iff G d₁ Ek c₁).mpr ⟨e, he, h ▸ hx⟩)
                    have hxr : x ≠ r := fun h => by
                      have := hr_outEk; rw [Bool.eq_false_iff] at this
                      exact this ((inComps_iff G d₁ Ek r).mpr ⟨e, he, h ▸ hx⟩)
                    have hxl1 : x ≠ l₁ := fun h => by
                      have := hls_outEk l₁ hl1_mem; rw [Bool.eq_false_iff] at this
                      exact this ((inComps_iff G d₁ Ek l₁).mpr ⟨e, he, h ▸ hx⟩)
                    dsimp [S2']; rw [moveCfg_other S1' hxl1 hxr hxc1]
                    dsimp [S1']; rw [moveCfg_other S₀ hxd1 hxc1 hxr, hS0_Ek e he x hx]
                  by_cases ht2_even : Ek.length % 2 = 0
                  · -- 4e-i: t₂ even -> pair Ek at hole d₁ from S2'
                    obtain ⟨SA, SB, compsA, compsB, hrA, hrB, hOut, hInA, hInB,
                      hValA, hValB, hMA, hMB, hSum⟩ :=
                      pairEven_sum_bound hT d₁ Ek (nodup_nontrivNeighborsEdge G d₁ c₁) ht2_even
                        (fun e he => (hEk_cs e he).1) (ihPairedList hT ih hEk_cs) S2' (by
                          dsimp [S2']; rw [moveCfg_other S1' hl1_ne_d1.symm hd1_ne_r (G.ne_of_adj hc1d1).symm]; exact moveCfg_x S₀ _ _ _) hS2'_Ek
                    have hRun : ∀ (S : Fin n → Bool) (cE : List (CompData G)),
                        Reach G S2' S →
                        (∀ x, inComps G d₁ Ek x = false → S x = S2' x) →
                        (∀ x, inAnyComp cE x = inComps G d₁ Ek x) →
                        CompListValid cE →
                        (∀ d ∈ cE, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) →
                        (c₁ :: (ls' ++ lz)).length + sumNat (cE.map (fun d => card d.target)) ≤ Fs1 G r := by
                      intro S cE hrE hOE hIE hValE hME
                      have hSd1 : S d₁ = false := by
                        rw [hOE d₁ (inComps_r_false G d₁ Ek)]
                        dsimp [S2']; rw [moveCfg_other S1' hl1_ne_d1.symm hd1_ne_r (G.ne_of_adj hc1d1).symm]; exact moveCfg_x S₀ _ _ _
                      have hSr : S r = false := by rw [hOE r hr_outEk, hS2'_r]
                      have hnd_pegs : (c₁ :: (ls' ++ lz)).Nodup := by
                        refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hnd_ls', nodup_leafNeighborsEdge G d₁ c₁,
                          fun x hxs y hyz heq => hls_disj_lz x (hls_eq ▸ List.mem_cons_of_mem _ hxs) (heq ▸ hyz)⟩⟩
                        simp only [List.mem_append]; rintro (h | h)
                        · exact hc1_not_ls (hls_eq ▸ List.mem_cons_of_mem _ h)
                        · exact hc1_not_lz h
                      have hpegs : ∀ p ∈ c₁ :: (ls' ++ lz), inAnyComp cE p = false ∧ S p = true := by
                        intro p hp; simp only [List.mem_cons, List.mem_append] at hp
                        rcases hp with hpc1 | hps | hpz
                        · rw [hpc1]; refine ⟨by rw [hIE, hc1_outEk], ?_⟩; rw [hOE c₁ hc1_outEk, hS2'_c1]
                        · have hp_ls : p ∈ ls := hls_eq ▸ List.mem_cons_of_mem _ hps
                          have hp_d1 : p ≠ d₁ := fun h => hd1_not_ls (h ▸ hp_ls)
                          have hp_c1 : p ≠ c₁ := fun h => hc1_not_ls (h ▸ hp_ls)
                          have hp_r : p ≠ r := (G.ne_of_adj (mem_leafNeighbors.mp hp_ls).1).symm
                          have hp_l1 : p ≠ l₁ := fun h => hl1_not_ls' (h ▸ hps)
                          refine ⟨by rw [hIE, hls_outEk p hp_ls], ?_⟩
                          rw [hOE p (hls_outEk p hp_ls)]
                          dsimp [S2']; rw [moveCfg_other S1' hp_l1 hp_r hp_c1]
                          dsimp [S1']; rw [moveCfg_other S₀ hp_d1 hp_c1 hp_r, hS0_ls p hp_ls]
                        · have hp_d1 : p ≠ d₁ := (G.ne_of_adj (mem_leafNeighborsEdge.mp hpz).1).symm
                          have hp_c1 : p ≠ c₁ := (mem_leafNeighborsEdge.mp hpz).2.2
                          have hp_r : p ≠ r := fun h => hr_not_lz (h ▸ hpz)
                          have hp_l1 : p ≠ l₁ := fun h => hls_disj_lz l₁ hl1_mem (h ▸ hpz)
                          refine ⟨by rw [hIE, hlz_outEk p hpz], ?_⟩
                          rw [hOE p (hlz_outEk p hpz)]
                          dsimp [S2']; rw [moveCfg_other S1' hp_l1 hp_r hp_c1]
                          dsimp [S1']; rw [moveCfg_other S₀ hp_d1 hp_c1 hp_r, hS0_lz p hpz]
                      exact vertex_d1_combine_bound hT hrc1 hc1d1 hCr_eq hly_nil hDk_sing (hr2'.trans hrE)
                        cE hValE hIE hME (Or.inr ⟨hSr, hSd1⟩) hSd1
                        (fun l _ ⟨hSr', _⟩ => by rw [hSr] at hSr'; exact Bool.noConfusion hSr')
                        (c₁ :: (ls' ++ lz)) hnd_pegs hpegs
                    have hA := hRun SA compsA hrA (fun x hx => (hOut x hx).1) hInA hValA hMA
                    have hB := hRun SB compsB hrB (fun x hx => (hOut x hx).2) hInB hValB hMB
                    have hls_len : ls.length = ls'.length + 1 := by rw [hls_eq]; simp
                    rw [sumNat_map_add_one] at hSum
                    dsimp only [Cr] at hCr_eq
                    rw [hCr_eq] at halpha
                    simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at halpha
                    simp only [List.length_cons, List.length_append] at hA hB
                    dsimp only [ls, lz, Ek] at *
                    omega
                  · -- t₂ ≥ 1 odd
                    have ht2_odd : Ek.length % 2 = 1 := by omega
                    have hEk_ne : Ek ≠ [] := by intro h; rw [h] at ht2_even; simp at ht2_even
                    obtain ⟨e₁, restE, hEk_eq⟩ := List.exists_cons_of_ne_nil hEk_ne
                    have he1_not_rest : e₁ ∉ restE := (List.nodup_cons.mp (by rw [← hEk_eq]; exact nodup_nontrivNeighborsEdge G d₁ c₁)).1
                    have hnd_restE : restE.Nodup := (List.nodup_cons.mp (by rw [← hEk_eq]; exact nodup_nontrivNeighborsEdge G d₁ c₁)).2
                    have hrestE_even : restE.length % 2 = 0 := by
                      have hlen : Ek.length = restE.length + 1 := by rw [hEk_eq]; simp
                      dsimp only [Ek] at hlen ht2_odd; omega
                    have he1_info := hEk_cs e₁ (hEk_eq ▸ List.mem_cons_self)
                    have hd1e1 : G.adj d₁ e₁ := he1_info.1
                    have he1_deg : 2 ≤ G.deg e₁ := he1_info.2
                    have he1_ne_c1 : e₁ ≠ c₁ := (mem_nontrivNeighborsEdge.mp (hEk_eq ▸ List.mem_cons_self)).2.2
                    have hrestE_cs : ∀ e ∈ restE, G.adj d₁ e ∧ 2 ≤ G.deg e :=
                      fun e he => hEk_cs e (hEk_eq ▸ List.mem_cons_of_mem _ he)
                    let pE := ihPairedComp hT ih hd1e1 he1_deg
                    have hS2'_d1' : S2' d₁ = false := by
                      dsimp [S2']; rw [moveCfg_other S1' hl1_ne_d1.symm hd1_ne_r (G.ne_of_adj hc1d1).symm]; exact moveCfg_x S₀ _ _ _
                    by_cases hs2_pos : 1 ≤ lz.length
                    · -- 4e-ii: t₂ ≥ 1 odd, s₂ ≥ 1 -> e₁' → e₁ → d₁, d₁ → c₁ → r (+ l₂ → r → c₁ if s ≥ 2) + (⋄₂) on E₁ + pair restE
                      have he1_out_ls : e₁ ∉ ls := fun h => by
                        have := hls_outEk e₁ h; rw [hEk_eq, inComps_cons, comp_self hd1e1] at this; simp at this
                      have he1'_out_ls : pE.c' ∉ ls := fun h => by
                        have := hls_outEk pE.c' h; rw [hEk_eq, inComps_cons, pE.mem_c'] at this; simp at this
                      have he1_ne_r : e₁ ≠ r := fun h => by
                        have := hr_outEk; rw [hEk_eq, inComps_cons, ← h, comp_self hd1e1] at this; simp at this
                      have he1'_ne_r : pE.c' ≠ r := fun h => by
                        have := hr_outEk; rw [hEk_eq, inComps_cons, ← h, pE.mem_c'] at this; simp at this
                      have he1'_ne_c1 : pE.c' ≠ c₁ := fun h => by
                        have := hc1_outEk; rw [hEk_eq, inComps_cons, ← h, pE.mem_c'] at this; simp at this
                      have he1'_ne_d1 : pE.c' ≠ d₁ := comp_ne_r pE.mem_c'
                      have hS2'_e1 : S2' e₁ = true := hS2'_Ek e₁ (hEk_eq ▸ List.mem_cons_self) e₁ (comp_self hd1e1)
                      have hS2'_e1' : S2' pE.c' = true := hS2'_Ek e₁ (hEk_eq ▸ List.mem_cons_self) pE.c' pE.mem_c'
                      let S3' := moveCfg S2' pE.c' e₁ d₁
                      have hr3' : Reach G S2' S3' :=
                        (Reach.refl S2').move pE.c' e₁ d₁ (G.symm pE.adj_cc') (G.symm hd1e1) hS2'_e1' hS2'_e1 hS2'_d1'
                      have hS3'_d1 : S3' d₁ = true := moveCfg_z S2' he1'_ne_d1 (G.ne_of_adj hd1e1).symm
                      have hS3'_c1 : S3' c₁ = true := by
                        dsimp [S3']; rw [moveCfg_other S2' he1'_ne_c1.symm he1_ne_c1.symm (G.ne_of_adj hc1d1), hS2'_c1]
                      have hS3'_r : S3' r = false := by
                        dsimp [S3']; rw [moveCfg_other S2' he1'_ne_r.symm he1_ne_r.symm hd1_ne_r.symm, hS2'_r]
                      let S4' := moveCfg S3' d₁ c₁ r
                      have hr4' : Reach G S2' S4' := hr3'.move d₁ c₁ r (G.symm hc1d1) (G.symm hrc1) hS3'_d1 hS3'_c1 hS3'_r
                      have hS4'_d1 : S4' d₁ = false := moveCfg_x S3' _ _ _
                      have hS4'_c1 : S4' c₁ = false := moveCfg_y S3' (G.ne_of_adj hc1d1).symm
                      have hS4'_r : S4' r = true := moveCfg_z S3' hd1_ne_r (G.ne_of_adj hrc1).symm
                      have he1_disj_rest : ∀ x, comp G d₁ e₁ x = true → inComps G d₁ restE x = false := by
                        intro x hx; rw [Bool.eq_false_iff]; intro hin
                        obtain ⟨e, he, hxe⟩ := (inComps_iff G d₁ restE x).mp hin
                        exact he1_not_rest ((comp_unique hT hd1e1 (hrestE_cs e he).1 hx hxe) ▸ he)
                      let dE1 := mkCompPair hT hd1e1 pE.ac pE.ac'
                      have hdE1_adj : (induceGraph G (comp G d₁ e₁)).adj pE.ac pE.ac' :=
                        (induceEmb G (comp G d₁ e₁)).map_adj.mpr (by rw [pE.ac_eq, pE.ac'_eq]; exact pE.adj_cc')
                      have hD2_E1 : 2 * card dE1.1.target ≥ alpha (induceGraph G (comp G d₁ e₁)) - 1 := by
                        rw [dE1.2.2.2]; exact (ihClaimsComp hT ih hd1e1 he1_deg).D2 pE.ac pE.ac' hdE1_adj
                      have hrest_after4 : ∀ e ∈ restE, ∀ x, comp G d₁ e x = true → S4' x = true := fun e he x hx => by
                        have hxd1 : x ≠ d₁ := comp_ne_r hx
                        have hxc1 : x ≠ c₁ := fun h => by
                          have := hc1_outEk; rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at this
                          have hin : inComps G d₁ restE c₁ = true := (inComps_iff G d₁ restE c₁).mpr ⟨e, he, h ▸ hx⟩
                          rw [this.2] at hin; exact Bool.noConfusion hin
                        have hxr : x ≠ r := fun h => by
                          have := hr_outEk; rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at this
                          have hin : inComps G d₁ restE r = true := (inComps_iff G d₁ restE r).mpr ⟨e, he, h ▸ hx⟩
                          rw [this.2] at hin; exact Bool.noConfusion hin
                        have hxe1 : x ≠ e₁ := fun h => he1_not_rest ((comp_unique hT hd1e1 (hrestE_cs e he).1 (by rw [h]; exact comp_self hd1e1) hx) ▸ he)
                        have hxe1' : x ≠ pE.c' := fun h => by
                          have := he1_disj_rest pE.c' pE.mem_c'
                          have hin : inComps G d₁ restE pE.c' = true := (inComps_iff G d₁ restE pE.c').mpr ⟨e, he, h ▸ hx⟩
                          rw [this] at hin; exact Bool.noConfusion hin
                        dsimp [S4']; rw [moveCfg_other S3' hxd1 hxc1 hxr]
                        dsimp [S3']; rw [moveCfg_other S2' hxe1' hxe1 hxd1]
                        exact hS2'_Ek e (hEk_eq ▸ List.mem_cons_of_mem _ he) x hx
                      cases hls'_eq : ls' with
                      | nil =>
                        -- s = 1: r stays filled (1), lz filled (s₂)
                        have hls_len1 : ls.length = 1 := by rw [hls_eq, hls'_eq]; simp
                        obtain ⟨SA, SB, restA, restB, hrA, hrB, hOut, hInA, hInB,
                          hValA, hValB, hMA, hMB, hSum⟩ :=
                          pairEven_sum_bound hT d₁ restE hnd_restE hrestE_even (fun e he => (hrestE_cs e he).1)
                            (ihPairedList hT ih hrestE_cs) S4' hS4'_d1 hrest_after4
                        have hRun : ∀ (S : Fin n → Bool) (restC : List (CompData G)),
                            Reach G S4' S →
                            (∀ x, inComps G d₁ restE x = false → S x = S4' x) →
                            (∀ x, inAnyComp restC x = inComps G d₁ restE x) →
                            CompListValid restC →
                            (∀ d ∈ restC, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) →
                            (r :: lz).length + (card dE1.1.target + sumNat (restC.map (fun d => card d.target))) ≤ Fs1 G r := by
                          intro S restC hrR hOR hIR hValR hMR
                          have hSd1 : S d₁ = false := by rw [hOR d₁ (inComps_r_false G d₁ restE), hS4'_d1]
                          have hc1_outR : inComps G d₁ restE c₁ = false := by
                            have := hc1_outEk; rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at this; exact this.2
                          have hr_outR : inComps G d₁ restE r = false := by
                            have := hr_outEk; rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at this; exact this.2
                          have hSc1 : S c₁ = false := by rw [hOR c₁ hc1_outR, hS4'_c1]
                          have hSr : S r = true := by rw [hOR r hr_outR, hS4'_r]
                          have hSl1 : S l₁ = false := by
                            have hl1_outR : inComps G d₁ restE l₁ = false := by
                              have := hls_outEk l₁ hl1_mem; rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at this; exact this.2
                            rw [hOR l₁ hl1_outR]
                            dsimp [S4']; rw [moveCfg_other S3' hl1_ne_d1 hl1_ne_c1 hl1_ne_r]
                            dsimp [S3']; rw [moveCfg_other S2' (fun h : l₁ = pE.c' => he1'_out_ls (h ▸ hl1_mem)) (fun h : l₁ = e₁ => he1_out_ls (h ▸ hl1_mem)) hl1_ne_d1, hS2'_l1]
                          have hVA := CompListValid_cons_comp hT hd1e1 dE1.2.1 hValR hIR he1_not_rest (fun e he => (hrestE_cs e he).1)
                          have hIA : ∀ x, inAnyComp (dE1.1 :: restC) x = inComps G d₁ Ek x := by
                            intro x; change (dE1.1.emb.inSet x || inAnyComp restC x) = inComps G d₁ Ek x
                            rw [dE1.2.1, hIR, hEk_eq, inComps_cons]
                          have hMA : ∀ d ∈ dE1.1 :: restC, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a) := by
                            intro d hd a; rcases List.mem_cons.mp hd with rfl | hdR
                            · apply dE1.2.2.1 S; intro x hx
                              rw [hOR x (he1_disj_rest x hx)]
                              have hxd1 : x ≠ d₁ := comp_ne_r hx
                              have hxc1 : x ≠ c₁ := fun h => by
                                have := hc1_outEk; rw [hEk_eq, inComps_cons, ← h, hx] at this; simp at this
                              have hxr : x ≠ r := fun h => by
                                have := hr_outEk; rw [hEk_eq, inComps_cons, ← h, hx] at this; simp at this
                              have hxl1 : x ≠ l₁ := fun h => by
                                have := hls_outEk l₁ hl1_mem; rw [hEk_eq, inComps_cons, ← h, hx] at this; simp at this
                              rw [pE.ac_eq, pE.ac'_eq]; dsimp only [S4']; rw [moveCfg_other S3' hxd1 hxc1 hxr]
                              dsimp only [S3']
                              by_cases hxe : x = e₁ ∨ x = pE.c'
                              · simp only [hxe, ↓reduceIte]
                                rcases hxe with rfl | rfl
                                · exact moveCfg_y S2' (G.ne_of_adj pE.adj_cc').symm
                                · exact moveCfg_x S2' _ _ _
                              · simp only [hxe, ↓reduceIte]
                                have h1 : x ≠ e₁ ∧ x ≠ pE.c' := ⟨fun h => hxe (Or.inl h), fun h => hxe (Or.inr h)⟩
                                rw [moveCfg_other S2' h1.2 h1.1 hxd1]
                                exact hS2'_Ek e₁ (hEk_eq ▸ List.mem_cons_self) x hx
                            · exact hMR d hdR a
                          have hnd_pegs : (r :: lz).Nodup := List.nodup_cons.mpr ⟨hr_not_lz, nodup_leafNeighborsEdge G d₁ c₁⟩
                          have hpegs : ∀ p ∈ r :: lz, inAnyComp (dE1.1 :: restC) p = false ∧ S p = true := by
                            intro p hp; simp only [List.mem_cons] at hp
                            rcases hp with rfl | hpz
                            · exact ⟨by rw [hIA, hr_outEk], hSr⟩
                            · have hp_outE := hlz_outEk p hpz
                              have hp_outR : inComps G d₁ restE p = false := by
                                rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at hp_outE; exact hp_outE.2
                              have hp_d1 : p ≠ d₁ := (G.ne_of_adj (mem_leafNeighborsEdge.mp hpz).1).symm
                              have hp_c1 : p ≠ c₁ := (mem_leafNeighborsEdge.mp hpz).2.2
                              have hp_r : p ≠ r := fun h => hr_not_lz (h ▸ hpz)
                              have hp_l1 : p ≠ l₁ := fun h => hls_disj_lz l₁ hl1_mem (h ▸ hpz)
                              have hp_e1 : p ≠ e₁ := fun h => by
                                rw [h, hEk_eq, inComps_cons, comp_self hd1e1] at hp_outE; simp at hp_outE
                              have hp_e1' : p ≠ pE.c' := fun h => by
                                rw [h, hEk_eq, inComps_cons, pE.mem_c'] at hp_outE; simp at hp_outE
                              refine ⟨by rw [hIA, hp_outE], ?_⟩
                              rw [hOR p hp_outR]
                              dsimp [S4']; rw [moveCfg_other S3' hp_d1 hp_c1 hp_r]
                              dsimp [S3']; rw [moveCfg_other S2' hp_e1' hp_e1 hp_d1]
                              dsimp [S2']; rw [moveCfg_other S1' hp_l1 hp_r hp_c1]
                              dsimp [S1']; rw [moveCfg_other S₀ hp_d1 hp_c1 hp_r, hS0_lz p hpz]
                          have hle := vertex_d1_combine_bound hT hrc1 hc1d1 hCr_eq hly_nil hDk_sing
                            ((hr2'.trans hr4').trans hrR) (dE1.1 :: restC) hVA hIA hMA (Or.inl hSc1) hSd1
                            (fun l hl => by
                              have : l = l₁ := by dsimp only [ls] at hls_eq; rw [hls_eq, hls'_eq] at hl; exact List.mem_singleton.mp hl
                              subst this; intro ⟨_, h2⟩; rw [hSl1] at h2; exact Bool.noConfusion h2)
                            (r :: lz) hnd_pegs hpegs
                          simp only [List.map_cons, sumNat_cons] at hle; exact hle
                        have hA := hRun SA restA hrA (fun x hx => (hOut x hx).1) hInA hValA hMA
                        have hB := hRun SB restB hrB (fun x hx => (hOut x hx).2) hInB hValB hMB
                        simp only [List.length_cons] at hA hB
                        rw [sumNat_map_add_one] at hSum
                        dsimp only [Cr] at hCr_eq
                        rw [hCr_eq] at halpha
                        simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at halpha
                        rw [hls_len1] at halpha
                        have hEk_sum : sumNat (Ek.map (fun e => alpha (induceGraph G (comp G d₁ e)))) =
                            alpha (induceGraph G (comp G d₁ e₁)) + sumNat (restE.map (fun e => alpha (induceGraph G (comp G d₁ e)))) := by
                          rw [hEk_eq, List.map_cons, sumNat_cons]
                        dsimp only [ls, lz, Ek] at *
                        omega
                      | cons l₂ ls'' =>
                        -- s ≥ 2: jump l₂ → r → c₁ from S4', leaving c₁ filled, r hole, ls'' ++ lz filled
                        have hl2_mem : l₂ ∈ ls := by rw [hls_eq, hls'_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
                        have hl2_info := mem_leafNeighbors.mp hl2_mem
                        have hl2_ne_r : l₂ ≠ r := (G.ne_of_adj hl2_info.1).symm
                        have hl2_ne_c1 : l₂ ≠ c₁ := fun h => hc1_not_ls (h ▸ hl2_mem)
                        have hl2_ne_l1 : l₂ ≠ l₁ := fun h => hl1_not_ls' (hls'_eq ▸ (h ▸ List.mem_cons_self))
                        have hl2_ne_d1 : l₂ ≠ d₁ := fun h => hd1_not_ls (h ▸ hl2_mem)
                        have hl2_ne_e1 : l₂ ≠ e₁ := fun h => by
                          have := hls_outEk l₂ hl2_mem; rw [h, hEk_eq, inComps_cons, comp_self hd1e1] at this; simp at this
                        have hl2_ne_e1' : l₂ ≠ pE.c' := fun h => by
                          have := hls_outEk l₂ hl2_mem; rw [h, hEk_eq, inComps_cons, pE.mem_c'] at this; simp at this
                        have hS4'_l2 : S4' l₂ = true := by
                          dsimp [S4']; rw [moveCfg_other S3' hl2_ne_d1 hl2_ne_c1 hl2_ne_r]
                          dsimp [S3']; rw [moveCfg_other S2' hl2_ne_e1' hl2_ne_e1 hl2_ne_d1]
                          dsimp [S2']; rw [moveCfg_other S1' hl2_ne_l1 hl2_ne_r hl2_ne_c1]
                          dsimp [S1']; rw [moveCfg_other S₀ hl2_ne_d1 hl2_ne_c1 hl2_ne_r, hS0_ls l₂ hl2_mem]
                        let S5' := moveCfg S4' l₂ r c₁
                        have hr5' : Reach G S2' S5' := hr4'.move l₂ r c₁ (G.symm hl2_info.1) hrc1 hS4'_l2 hS4'_r hS4'_c1
                        have hS5'_r : S5' r = false := moveCfg_y S4' hl2_ne_r
                        have hS5'_c1 : S5' c₁ = true := moveCfg_z S4' hl2_ne_c1 (G.ne_of_adj hrc1)
                        have hS5'_d1 : S5' d₁ = false := by
                          dsimp [S5']; rw [moveCfg_other S4' hl2_ne_d1.symm hd1_ne_r (G.ne_of_adj hc1d1).symm, hS4'_d1]
                        have hS5'_Ek : ∀ e ∈ restE, ∀ x, comp G d₁ e x = true → S5' x = true := fun e he x hx => by
                          have hxl2 : x ≠ l₂ := fun h => by
                            have := hls_outEk l₂ hl2_mem; rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at this
                            have hin : inComps G d₁ restE l₂ = true := (inComps_iff G d₁ restE l₂).mpr ⟨e, he, h ▸ hx⟩
                            rw [this.2] at hin; exact Bool.noConfusion hin
                          have hxr : x ≠ r := fun h => by
                            have := hr_outEk; rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at this
                            have hin : inComps G d₁ restE r = true := (inComps_iff G d₁ restE r).mpr ⟨e, he, h ▸ hx⟩
                            rw [this.2] at hin; exact Bool.noConfusion hin
                          have hxc1 : x ≠ c₁ := fun h => by
                            have := hc1_outEk; rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at this
                            have hin : inComps G d₁ restE c₁ = true := (inComps_iff G d₁ restE c₁).mpr ⟨e, he, h ▸ hx⟩
                            rw [this.2] at hin; exact Bool.noConfusion hin
                          dsimp [S5']; rw [moveCfg_other S4' hxl2 hxr hxc1]
                          exact hrest_after4 e he x hx
                        obtain ⟨SA, SB, restA, restB, hrA, hrB, hOut, hInA, hInB,
                          hValA, hValB, hMA, hMB, hSum⟩ :=
                          pairEven_sum_bound hT d₁ restE hnd_restE hrestE_even (fun e he => (hrestE_cs e he).1)
                            (ihPairedList hT ih hrestE_cs) S5' hS5'_d1 hS5'_Ek
                        have hl2_not_ls'' : l₂ ∉ ls'' := (List.nodup_cons.mp (hls'_eq ▸ hnd_ls')).1
                        have hnd_ls'' : ls''.Nodup := (List.nodup_cons.mp (hls'_eq ▸ hnd_ls')).2
                        have hRun : ∀ (S : Fin n → Bool) (restC : List (CompData G)),
                            Reach G S5' S →
                            (∀ x, inComps G d₁ restE x = false → S x = S5' x) →
                            (∀ x, inAnyComp restC x = inComps G d₁ restE x) →
                            CompListValid restC →
                            (∀ d ∈ restC, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) →
                            (c₁ :: (ls'' ++ lz)).length + (card dE1.1.target + sumNat (restC.map (fun d => card d.target))) ≤ Fs1 G r := by
                          intro S restC hrR hOR hIR hValR hMR
                          have hSd1 : S d₁ = false := by rw [hOR d₁ (inComps_r_false G d₁ restE), hS5'_d1]
                          have hc1_outR : inComps G d₁ restE c₁ = false := by
                            have := hc1_outEk; rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at this; exact this.2
                          have hr_outR : inComps G d₁ restE r = false := by
                            have := hr_outEk; rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at this; exact this.2
                          have hSr : S r = false := by rw [hOR r hr_outR, hS5'_r]
                          have hSc1 : S c₁ = true := by rw [hOR c₁ hc1_outR, hS5'_c1]
                          have hVA := CompListValid_cons_comp hT hd1e1 dE1.2.1 hValR hIR he1_not_rest (fun e he => (hrestE_cs e he).1)
                          have hIA : ∀ x, inAnyComp (dE1.1 :: restC) x = inComps G d₁ Ek x := by
                            intro x; change (dE1.1.emb.inSet x || inAnyComp restC x) = inComps G d₁ Ek x
                            rw [dE1.2.1, hIR, hEk_eq, inComps_cons]
                          have hMA : ∀ d ∈ dE1.1 :: restC, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a) := by
                            intro d hd a; rcases List.mem_cons.mp hd with rfl | hdR
                            · apply dE1.2.2.1 S; intro x hx
                              rw [hOR x (he1_disj_rest x hx)]
                              have hxl2 : x ≠ l₂ := fun h => by
                                have := hls_outEk l₂ hl2_mem; rw [hEk_eq, inComps_cons, ← h, hx] at this; simp at this
                              have hxr : x ≠ r := fun h => by
                                have := hr_outEk; rw [hEk_eq, inComps_cons, ← h, hx] at this; simp at this
                              have hxc1 : x ≠ c₁ := fun h => by
                                have := hc1_outEk; rw [hEk_eq, inComps_cons, ← h, hx] at this; simp at this
                              have hxd1 : x ≠ d₁ := comp_ne_r hx
                              rw [pE.ac_eq, pE.ac'_eq]; dsimp only [S5']; rw [moveCfg_other S4' hxl2 hxr hxc1]
                              dsimp only [S4']; rw [moveCfg_other S3' hxd1 hxc1 hxr]
                              dsimp only [S3']
                              by_cases hxe : x = e₁ ∨ x = pE.c'
                              · simp only [hxe, ↓reduceIte]
                                rcases hxe with rfl | rfl
                                · exact moveCfg_y S2' (G.ne_of_adj pE.adj_cc').symm
                                · exact moveCfg_x S2' _ _ _
                              · simp only [hxe, ↓reduceIte]
                                have h1 : x ≠ e₁ ∧ x ≠ pE.c' := ⟨fun h => hxe (Or.inl h), fun h => hxe (Or.inr h)⟩
                                rw [moveCfg_other S2' h1.2 h1.1 hxd1]
                                exact hS2'_Ek e₁ (hEk_eq ▸ List.mem_cons_self) x hx
                            · exact hMR d hdR a
                          have hnd_pegs : (c₁ :: (ls'' ++ lz)).Nodup := by
                            refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hnd_ls'', nodup_leafNeighborsEdge G d₁ c₁,
                              fun x hxs y hyz heq => hls_disj_lz x (hls_eq ▸ List.mem_cons_of_mem _ (hls'_eq ▸ List.mem_cons_of_mem _ hxs)) (heq ▸ hyz)⟩⟩
                            simp only [List.mem_append]; rintro (h | h)
                            · exact hc1_not_ls (hls_eq ▸ List.mem_cons_of_mem _ (hls'_eq ▸ List.mem_cons_of_mem _ h))
                            · exact hc1_not_lz h
                          have hpegs : ∀ p ∈ c₁ :: (ls'' ++ lz), inAnyComp (dE1.1 :: restC) p = false ∧ S p = true := by
                            intro p hp; simp only [List.mem_cons, List.mem_append] at hp
                            rcases hp with rfl | hps | hpz
                            · exact ⟨by rw [hIA, hc1_outEk], hSc1⟩
                            · have hp_ls : p ∈ ls := hls_eq ▸ List.mem_cons_of_mem _ (hls'_eq ▸ List.mem_cons_of_mem _ hps)
                              have hp_outE := hls_outEk p hp_ls
                              have hp_outR : inComps G d₁ restE p = false := by
                                rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at hp_outE; exact hp_outE.2
                              have hp_l2 : p ≠ l₂ := fun h => hl2_not_ls'' (h ▸ hps)
                              have hp_l1 : p ≠ l₁ := fun h => hl1_not_ls' (hls'_eq ▸ List.mem_cons_of_mem _ (h ▸ hps))
                              have hp_r : p ≠ r := (G.ne_of_adj (mem_leafNeighbors.mp hp_ls).1).symm
                              have hp_c1 : p ≠ c₁ := fun h => hc1_not_ls (h ▸ hp_ls)
                              have hp_d1 : p ≠ d₁ := fun h => hd1_not_ls (h ▸ hp_ls)
                              have hp_e1 : p ≠ e₁ := fun h => by rw [h, hEk_eq, inComps_cons, comp_self hd1e1] at hp_outE; simp at hp_outE
                              have hp_e1' : p ≠ pE.c' := fun h => by rw [h, hEk_eq, inComps_cons, pE.mem_c'] at hp_outE; simp at hp_outE
                              refine ⟨by rw [hIA, hp_outE], ?_⟩
                              rw [hOR p hp_outR]
                              dsimp [S5']; rw [moveCfg_other S4' hp_l2 hp_r hp_c1]
                              dsimp [S4']; rw [moveCfg_other S3' hp_d1 hp_c1 hp_r]
                              dsimp [S3']; rw [moveCfg_other S2' hp_e1' hp_e1 hp_d1]
                              dsimp [S2']; rw [moveCfg_other S1' hp_l1 hp_r hp_c1]
                              dsimp [S1']; rw [moveCfg_other S₀ hp_d1 hp_c1 hp_r, hS0_ls p hp_ls]
                            · have hp_outE := hlz_outEk p hpz
                              have hp_outR : inComps G d₁ restE p = false := by
                                rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at hp_outE; exact hp_outE.2
                              have hp_l2 : p ≠ l₂ := fun h => hls_disj_lz l₂ hl2_mem (h ▸ hpz)
                              have hp_l1 : p ≠ l₁ := fun h => hls_disj_lz l₁ hl1_mem (h ▸ hpz)
                              have hp_r : p ≠ r := fun h => hr_not_lz (h ▸ hpz)
                              have hp_c1 : p ≠ c₁ := (mem_leafNeighborsEdge.mp hpz).2.2
                              have hp_d1 : p ≠ d₁ := (G.ne_of_adj (mem_leafNeighborsEdge.mp hpz).1).symm
                              have hp_e1 : p ≠ e₁ := fun h => by rw [h, hEk_eq, inComps_cons, comp_self hd1e1] at hp_outE; simp at hp_outE
                              have hp_e1' : p ≠ pE.c' := fun h => by rw [h, hEk_eq, inComps_cons, pE.mem_c'] at hp_outE; simp at hp_outE
                              refine ⟨by rw [hIA, hp_outE], ?_⟩
                              rw [hOR p hp_outR]
                              dsimp [S5']; rw [moveCfg_other S4' hp_l2 hp_r hp_c1]
                              dsimp [S4']; rw [moveCfg_other S3' hp_d1 hp_c1 hp_r]
                              dsimp [S3']; rw [moveCfg_other S2' hp_e1' hp_e1 hp_d1]
                              dsimp [S2']; rw [moveCfg_other S1' hp_l1 hp_r hp_c1]
                              dsimp [S1']; rw [moveCfg_other S₀ hp_d1 hp_c1 hp_r, hS0_lz p hpz]
                          have hle := vertex_d1_combine_bound hT hrc1 hc1d1 hCr_eq hly_nil hDk_sing
                            ((hr2'.trans hr5').trans hrR) (dE1.1 :: restC) hVA hIA hMA (Or.inr ⟨hSr, hSd1⟩) hSd1
                            (fun l _ ⟨hSr', _⟩ => by rw [hSr] at hSr'; exact Bool.noConfusion hSr')
                            (c₁ :: (ls'' ++ lz)) hnd_pegs hpegs
                          simp only [List.map_cons, sumNat_cons] at hle; exact hle
                        have hA := hRun SA restA hrA (fun x hx => (hOut x hx).1) hInA hValA hMA
                        have hB := hRun SB restB hrB (fun x hx => (hOut x hx).2) hInB hValB hMB
                        have hls_len : ls.length = ls''.length + 2 := by rw [hls_eq, hls'_eq]; simp
                        simp only [List.length_cons, List.length_append] at hA hB
                        rw [sumNat_map_add_one] at hSum
                        dsimp only [Cr] at hCr_eq
                        rw [hCr_eq] at halpha
                        simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at halpha
                        have hEk_sum : sumNat (Ek.map (fun e => alpha (induceGraph G (comp G d₁ e)))) =
                            alpha (induceGraph G (comp G d₁ e₁)) + sumNat (restE.map (fun e => alpha (induceGraph G (comp G d₁ e)))) := by
                          rw [hEk_eq, List.map_cons, sumNat_cons]
                        dsimp only [ls, lz, Ek] at *
                        omega
                    · -- 4e-iii: t₂ ≥ 1 odd, s₂ = 0 -> G9!
                      have hs2_0 : lz.length = 0 := by omega
                      have he1_out_ls : e₁ ∉ ls := fun h => by
                        have := hls_outEk e₁ h; rw [hEk_eq, inComps_cons, comp_self hd1e1] at this; simp at this
                      have he1'_out_ls : pE.c' ∉ ls := fun h => by
                        have := hls_outEk pE.c' h; rw [hEk_eq, inComps_cons, pE.mem_c'] at this; simp at this
                      have he1_ne_r : e₁ ≠ r := fun h => by
                        have := hr_outEk; rw [hEk_eq, inComps_cons, ← h, comp_self hd1e1] at this; simp at this
                      have he1'_ne_r : pE.c' ≠ r := fun h => by
                        have := hr_outEk; rw [hEk_eq, inComps_cons, ← h, pE.mem_c'] at this; simp at this
                      have he1_ne_c1 : e₁ ≠ c₁ := fun h => by
                        have := hc1_outEk; rw [hEk_eq, inComps_cons, ← h, comp_self hd1e1] at this; simp at this
                      have he1'_ne_c1 : pE.c' ≠ c₁ := fun h => by
                        have := hc1_outEk; rw [hEk_eq, inComps_cons, ← h, pE.mem_c'] at this; simp at this
                      have he1'_ne_d1 : pE.c' ≠ d₁ := comp_ne_r pE.mem_c'
                      let S1g := clearHoles S₀ [l₁, e₁, pE.c']
                      have hr1g : Reach G S₀ S1g :=
                        gadget_G9_prefix hl1_info.1 hrc1 hc1d1 hd1e1 pE.adj_cc' hS0_r (hS0_ls l₁ hl1_mem)
                          hS0_c1 hS0_d1 (hS0_Ek e₁ (hEk_eq ▸ List.mem_cons_self) e₁ (comp_self hd1e1))
                          (hS0_Ek e₁ (hEk_eq ▸ List.mem_cons_self) pE.c' pE.mem_c')
                          hl1_ne_c1 hl1_ne_d1 (fun h => he1_out_ls (h ▸ hl1_mem))
                          (fun h => he1'_out_ls (h ▸ hl1_mem)) he1_ne_c1.symm he1'_ne_c1.symm he1'_ne_d1.symm
                      have hS1g_c1 : S1g c₁ = true := by
                        dsimp [S1g]; rw [clearHoles_not_mem _ (by simp [hl1_ne_c1.symm, he1_ne_c1.symm, he1'_ne_c1.symm]), hS0_c1]
                      have hS1g_d1 : S1g d₁ = true := by
                        dsimp [S1g]; rw [clearHoles_not_mem _ (by simp [hl1_ne_d1.symm, (G.ne_of_adj hd1e1), he1'_ne_d1.symm]), hS0_d1]
                      have hS1g_r : S1g r = false := by
                        dsimp [S1g]; rw [clearHoles_not_mem _ (by simp [hl1_ne_r.symm, he1_ne_r.symm, he1'_ne_r.symm]), hS0_r]
                      have hS1g_e1 : S1g e₁ = false := by dsimp [S1g]; rw [clearHoles_mem _ (by simp)]
                      let S2B₀ := setTrue (clearHoles S1g [c₁, d₁]) e₁
                      have hr2B₀ : Reach G S1g S2B₀ :=
                        gadget_G9_optB hc1d1 hd1e1 hS1g_c1 hS1g_d1 hS1g_e1
                      have hS2B_d1 : S2B₀ d₁ = false := by
                        dsimp [S2B₀]; rw [setTrue_ne _ (G.ne_of_adj hd1e1), clearHoles_mem _ (by simp)]
                      have he1_disj_rest : ∀ x, comp G d₁ e₁ x = true → inComps G d₁ restE x = false := by
                        intro x hx; rw [Bool.eq_false_iff]; intro hin
                        obtain ⟨e, he, hxe⟩ := (inComps_iff G d₁ restE x).mp hin
                        exact he1_not_rest ((comp_unique hT hd1e1 (hrestE_cs e he).1 hx hxe) ▸ he)
                      have hS2_rest_gen : ∀ (S : Fin n → Bool) (extra : List (Fin n)),
                          (∀ x, inComps G d₁ restE x = true → x ∉ extra ∧ x ∉ [l₁, e₁, pE.c', c₁, d₁]) →
                          (∀ x, (x ∉ extra ∧ x ∉ [l₁, e₁, pE.c', c₁, d₁]) → S x = S₀ x) →
                          ∀ e ∈ restE, ∀ x, comp G d₁ e x = true → S x = true := by
                        intro S extra hnin hEq e he x hx
                        have hinR : inComps G d₁ restE x = true := (inComps_iff G d₁ restE x).mpr ⟨e, he, hx⟩
                        rw [hEq x (hnin x hinR)]
                        exact hS0_Ek e (hEk_eq ▸ List.mem_cons_of_mem _ he) x hx
                      let dE_pair := mkCompPair hT hd1e1 pE.ac pE.ac'
                      let dE_at := mkCompAt hT hd1e1 pE.ac'
                      have hdE_adj : (induceGraph G (comp G d₁ e₁)).adj pE.ac pE.ac' :=
                        (induceEmb G (comp G d₁ e₁)).map_adj.mpr (by rw [pE.ac_eq, pE.ac'_eq]; exact pE.adj_cc')
                      have hD3_E1 : Fs1 (induceGraph G (comp G d₁ e₁)) pE.ac' +
                          Fs2 (induceGraph G (comp G d₁ e₁)) pE.ac pE.ac' ≥ alpha (induceGraph G (comp G d₁ e₁)) :=
                        (ihClaimsComp hT ih hd1e1 he1_deg).D3 pE.ac pE.ac' hdE_adj
                      rw [← dE_at.2.2.2, ← dE_pair.2.2.2] at hD3_E1
                      have hc1_outR : inComps G d₁ restE c₁ = false := by
                        have := hc1_outEk; rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at this; exact this.2
                      have hr_outR : inComps G d₁ restE r = false := by
                        have := hr_outEk; rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at this; exact this.2
                      have hl1_outR : inComps G d₁ restE l₁ = false := by
                        have := hls_outEk l₁ hl1_mem; rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at this; exact this.2
                      have hS2B_rest : ∀ e ∈ restE, ∀ x, comp G d₁ e x = true → S2B₀ x = true := fun e he x hx => by
                        have hxe1 : x ≠ e₁ := fun h => he1_not_rest ((comp_unique hT hd1e1 (hrestE_cs e he).1 (by rw [h]; exact comp_self hd1e1) hx) ▸ he)
                        have hxe1' : x ≠ pE.c' := fun h => by
                          have := he1_disj_rest pE.c' pE.mem_c'
                          have hin : inComps G d₁ restE pE.c' = true := (inComps_iff G d₁ restE pE.c').mpr ⟨e, he, h ▸ hx⟩
                          rw [this] at hin; exact Bool.noConfusion hin
                        have hxc1 : x ≠ c₁ := fun h => by
                          have hin : inComps G d₁ restE c₁ = true := (inComps_iff G d₁ restE c₁).mpr ⟨e, he, h ▸ hx⟩
                          rw [hc1_outR] at hin; exact Bool.noConfusion hin
                        have hxd1 : x ≠ d₁ := comp_ne_r hx
                        have hxl1 : x ≠ l₁ := fun h => by
                          have hin : inComps G d₁ restE l₁ = true := (inComps_iff G d₁ restE l₁).mpr ⟨e, he, h ▸ hx⟩
                          rw [hl1_outR] at hin; exact Bool.noConfusion hin
                        dsimp [S2B₀]; rw [setTrue_ne _ hxe1, clearHoles_not_mem _ (by simp [hxc1, hxd1])]
                        dsimp [S1g]; rw [clearHoles_not_mem _ (by simp [hxl1, hxe1, hxe1']), hS0_Ek e (hEk_eq ▸ List.mem_cons_of_mem _ he) x hx]
                      cases hls'_eq : ls' with
                      | nil =>
                        -- s = 1: Opt A gives r filled (+1), Opt B gives 0 pegs
                        let S2A₀ := setTrue (clearHoles S1g [c₁, d₁]) r
                        have hr2A₀ : Reach G S1g S2A₀ := gadget_G9_optA hrc1 hc1d1 hS1g_d1 hS1g_c1 hS1g_r
                        have hS2A_d1 : S2A₀ d₁ = false := by dsimp [S2A₀]; rw [setTrue_ne _ hd1_ne_r, clearHoles_mem _ (by simp)]
                        have hS2A_rest : ∀ e ∈ restE, ∀ x, comp G d₁ e x = true → S2A₀ x = true := fun e he x hx => by
                          have hxe1 : x ≠ e₁ := fun h => he1_not_rest ((comp_unique hT hd1e1 (hrestE_cs e he).1 (by rw [h]; exact comp_self hd1e1) hx) ▸ he)
                          have hxe1' : x ≠ pE.c' := fun h => by
                            have := he1_disj_rest pE.c' pE.mem_c'
                            have hin : inComps G d₁ restE pE.c' = true := (inComps_iff G d₁ restE pE.c').mpr ⟨e, he, h ▸ hx⟩
                            rw [this] at hin; exact Bool.noConfusion hin
                          have hxr : x ≠ r := fun h => by
                            have hin : inComps G d₁ restE r = true := (inComps_iff G d₁ restE r).mpr ⟨e, he, h ▸ hx⟩
                            rw [hr_outR] at hin; exact Bool.noConfusion hin
                          have hxc1 : x ≠ c₁ := fun h => by
                            have hin : inComps G d₁ restE c₁ = true := (inComps_iff G d₁ restE c₁).mpr ⟨e, he, h ▸ hx⟩
                            rw [hc1_outR] at hin; exact Bool.noConfusion hin
                          have hxd1 : x ≠ d₁ := comp_ne_r hx
                          have hxl1 : x ≠ l₁ := fun h => by
                            have hin : inComps G d₁ restE l₁ = true := (inComps_iff G d₁ restE l₁).mpr ⟨e, he, h ▸ hx⟩
                            rw [hl1_outR] at hin; exact Bool.noConfusion hin
                          dsimp [S2A₀]; rw [setTrue_ne _ hxr, clearHoles_not_mem _ (by simp [hxc1, hxd1])]
                          dsimp [S1g]; rw [clearHoles_not_mem _ (by simp [hxl1, hxe1, hxe1']), hS0_Ek e (hEk_eq ▸ List.mem_cons_of_mem _ he) x hx]
                        obtain ⟨SA, SB, restA, restB, hrA, hrB, hOut, hInA, hInB,
                          hValA, hValB, hMA, hMB, hSum⟩ :=
                          pairEven_two_runs hT d₁ restE hnd_restE hrestE_even (fun e he => (hrestE_cs e he).1)
                            (ihPairedList hT ih hrestE_cs) S2A₀ S2B₀ hS2A_d1 hS2B_d1 hS2A_rest hS2B_rest
                        -- Combine A
                        have hA : 1 + (card dE_pair.1.target + sumNat (restA.map (fun d => card d.target))) ≤ Fs1 G r := by
                          have hVA := CompListValid_cons_comp hT hd1e1 dE_pair.2.1 hValA hInA he1_not_rest (fun e he => (hrestE_cs e he).1)
                          have hIA : ∀ x, inAnyComp (dE_pair.1 :: restA) x = inComps G d₁ Ek x := by
                            intro x; change (dE_pair.1.emb.inSet x || inAnyComp restA x) = inComps G d₁ Ek x
                            rw [dE_pair.2.1, hInA, hEk_eq, inComps_cons]
                          have hSc1 : SA c₁ = false := by
                            rw [(hOut c₁ hc1_outR).1]; dsimp [S2A₀]; rw [setTrue_ne _ (G.ne_of_adj hrc1).symm, clearHoles_mem _ (by simp)]
                          have hSd1 : SA d₁ = false := (hOut d₁ (inComps_r_false G d₁ restE)).1.trans hS2A_d1
                          have hSl1 : SA l₁ = false := by
                            rw [(hOut l₁ hl1_outR).1]; dsimp [S2A₀]; rw [setTrue_ne _ hl1_ne_r, clearHoles_not_mem _ (by simp [hl1_ne_c1, hl1_ne_d1])]
                            dsimp [S1g]; rw [clearHoles_mem _ (by simp)]
                          have hSr : SA r = true := by rw [(hOut r hr_outR).1]; dsimp [S2A₀]; rw [setTrue_self]
                          have hMA' : ∀ d ∈ dE_pair.1 :: restA, ∀ a : Fin d.m, SA (d.emb.toFun a) = !(d.hole a) := by
                            intro d hd a; rcases List.mem_cons.mp hd with rfl | hdR
                            · apply dE_pair.2.2.1 SA; intro x hx
                              rw [(hOut x (he1_disj_rest x hx)).1]
                              have hxr : x ≠ r := fun h => by have := hr_outEk; rw [hEk_eq, inComps_cons, ← h, hx] at this; simp at this
                              have hxc1 : x ≠ c₁ := fun h => by have := hc1_outEk; rw [hEk_eq, inComps_cons, ← h, hx] at this; simp at this
                              have hxd1 : x ≠ d₁ := comp_ne_r hx
                              have hxl1 : x ≠ l₁ := fun h => by have := hls_outEk l₁ hl1_mem; rw [hEk_eq, inComps_cons, ← h, hx] at this; simp at this
                              rw [pE.ac_eq, pE.ac'_eq]; dsimp only [S2A₀]; rw [setTrue_ne _ hxr, clearHoles_not_mem _ (by simp [hxc1, hxd1])]
                              dsimp only [S1g]
                              by_cases h1 : x = e₁ ∨ x = pE.c'
                              · simp only [h1, ↓reduceIte]; rcases h1 with rfl | rfl <;> exact clearHoles_mem _ (by simp)
                              · have h1' : x ≠ e₁ ∧ x ≠ pE.c' := ⟨fun h => h1 (Or.inl h), fun h => h1 (Or.inr h)⟩
                                simp only [h1, ↓reduceIte]
                                rw [clearHoles_not_mem _ (by simp [hxl1, h1'.1, h1'.2]), hS0_Ek e₁ (hEk_eq ▸ List.mem_cons_self) x hx]
                            · exact hMA d hdR a
                          have hle := vertex_d1_combine_bound hT hrc1 hc1d1 hCr_eq hly_nil hDk_sing
                            (hr1g.trans (hr2A₀.trans hrA)) (dE_pair.1 :: restA) hVA hIA hMA' (Or.inl hSc1) hSd1
                            (fun l hl => by
                              have : l = l₁ := by dsimp only [ls] at hls_eq; rw [hls_eq, hls'_eq] at hl; exact List.mem_singleton.mp hl
                              subst this; intro ⟨_, h2⟩; rw [hSl1] at h2; exact Bool.noConfusion h2)
                            [r] (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) (fun p hp => by
                              rw [List.mem_singleton.mp hp]; exact ⟨by rw [hIA, hr_outEk], hSr⟩)
                          simp only [List.length_singleton, List.map_cons, sumNat_cons] at hle; exact hle
                        -- Combine B
                        have hB : card dE_at.1.target + sumNat (restB.map (fun d => card d.target)) ≤ Fs1 G r := by
                          have hVB := CompListValid_cons_comp hT hd1e1 dE_at.2.1 hValB hInB he1_not_rest (fun e he => (hrestE_cs e he).1)
                          have hIB : ∀ x, inAnyComp (dE_at.1 :: restB) x = inComps G d₁ Ek x := by
                            intro x; change (dE_at.1.emb.inSet x || inAnyComp restB x) = inComps G d₁ Ek x
                            rw [dE_at.2.1, hInB, hEk_eq, inComps_cons]
                          have hSc1 : SB c₁ = false := by
                            rw [(hOut c₁ hc1_outR).2]; dsimp [S2B₀]; rw [setTrue_ne _ he1_ne_c1.symm, clearHoles_mem _ (by simp)]
                          have hSd1 : SB d₁ = false := (hOut d₁ (inComps_r_false G d₁ restE)).2.trans hS2B_d1
                          have hSr : SB r = false := by
                            rw [(hOut r hr_outR).2]; dsimp [S2B₀]; rw [setTrue_ne _ he1_ne_r.symm, clearHoles_not_mem _ (by simp [G.ne_of_adj hrc1, hd1_ne_r.symm]), hS1g_r]
                          have hMB' : ∀ d ∈ dE_at.1 :: restB, ∀ a : Fin d.m, SB (d.emb.toFun a) = !(d.hole a) := by
                            intro d hd a; rcases List.mem_cons.mp hd with rfl | hdR
                            · apply dE_at.2.2.1 SB; intro x hx
                              rw [(hOut x (he1_disj_rest x hx)).2]
                              have hxc1 : x ≠ c₁ := fun h => by have := hc1_outEk; rw [hEk_eq, inComps_cons, ← h, hx] at this; simp at this
                              have hxd1 : x ≠ d₁ := comp_ne_r hx
                              have hxl1 : x ≠ l₁ := fun h => by have := hls_outEk l₁ hl1_mem; rw [hEk_eq, inComps_cons, ← h, hx] at this; simp at this
                              rw [pE.ac'_eq]; dsimp only [S2B₀]
                              by_cases hxe1 : x = e₁
                              · subst hxe1; rw [setTrue_self]; simp [G.ne_of_adj pE.adj_cc']
                              · rw [setTrue_ne _ hxe1, clearHoles_not_mem _ (by simp [hxc1, hxd1])]
                                dsimp only [S1g]
                                by_cases hxe1' : x = pE.c'
                                · subst hxe1'; rw [clearHoles_mem _ (by simp)]; simp
                                · rw [clearHoles_not_mem _ (by simp [hxl1, hxe1, hxe1']), hS0_Ek e₁ (hEk_eq ▸ List.mem_cons_self) x hx]
                                  simp [hxe1']
                            · exact hMB d hdR a
                          have hle := vertex_d1_combine_bound hT hrc1 hc1d1 hCr_eq hly_nil hDk_sing
                            (hr1g.trans (hr2B₀.trans hrB)) (dE_at.1 :: restB) hVB hIB hMB' (Or.inl hSc1) hSd1
                            (fun l _ ⟨hSr', _⟩ => by rw [hSr] at hSr'; exact Bool.noConfusion hSr')
                            [] List.nodup_nil (fun _ h => by simp at h)
                          simp only [List.length_nil, Nat.zero_add, List.map_cons, sumNat_cons] at hle; exact hle
                        have hls_len1 : ls.length = 1 := by rw [hls_eq, hls'_eq]; simp
                        rw [sumNat_map_add_one] at hSum
                        dsimp only [Cr] at hCr_eq
                        rw [hCr_eq] at halpha
                        simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at halpha
                        rw [hls_len1] at halpha
                        have hEk_sum : sumNat (Ek.map (fun e => alpha (induceGraph G (comp G d₁ e)))) =
                            alpha (induceGraph G (comp G d₁ e₁)) + sumNat (restE.map (fun e => alpha (induceGraph G (comp G d₁ e)))) := by
                          rw [hEk_eq, List.map_cons, sumNat_cons]
                        dsimp only [ls, lz, Ek] at *
                        omega
                      | cons l₂ ls'' =>
                        -- s ≥ 2: Opt A' gives l₁ :: ls'' (s-1 pegs), Opt B gives l₂ :: ls'' (s-1 pegs)
                        have hl2_mem : l₂ ∈ ls := by rw [hls_eq, hls'_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
                        have hl2_info := mem_leafNeighbors.mp hl2_mem
                        have hl2_ne_r : l₂ ≠ r := (G.ne_of_adj hl2_info.1).symm
                        have hl2_ne_c1 : l₂ ≠ c₁ := fun h => hc1_not_ls (h ▸ hl2_mem)
                        have hl2_ne_d1 : l₂ ≠ d₁ := fun h => hd1_not_ls (h ▸ hl2_mem)
                        have hl2_ne_l1 : l₂ ≠ l₁ := fun h => hl1_not_ls' (hls'_eq ▸ (h ▸ List.mem_cons_self))
                        have hl2_ne_e1 : l₂ ≠ e₁ := fun h => he1_out_ls (h ▸ hl2_mem)
                        have hl2_ne_e1' : l₂ ≠ pE.c' := fun h => he1'_out_ls (h ▸ hl2_mem)
                        have hS1g_l2 : S1g l₂ = true := by
                          dsimp [S1g]; rw [clearHoles_not_mem _ (by simp [hl2_ne_l1, hl2_ne_e1, hl2_ne_e1']), hS0_ls l₂ hl2_mem]
                        have hS1g_l1 : S1g l₁ = false := by dsimp [S1g]; rw [clearHoles_mem _ (by simp)]
                        let S2A₀ := setTrue (clearHoles S1g [c₁, d₁, l₂]) l₁
                        have hr2A₀ : Reach G S1g S2A₀ :=
                          gadget_G9_optA' hrc1 hc1d1 hl2_info.1 hl1_info.1 hS1g_d1 hS1g_c1 hS1g_r hS1g_l2 hS1g_l1
                            hl2_ne_d1 hl2_ne_c1 hl1_ne_c1
                        have hS2A_d1 : S2A₀ d₁ = false := by
                          dsimp [S2A₀]; rw [setTrue_ne _ hl1_ne_d1.symm, clearHoles_mem _ (by simp)]
                        have hS2A_rest : ∀ e ∈ restE, ∀ x, comp G d₁ e x = true → S2A₀ x = true := fun e he x hx => by
                          have hxe1 : x ≠ e₁ := fun h => he1_not_rest ((comp_unique hT hd1e1 (hrestE_cs e he).1 (by rw [h]; exact comp_self hd1e1) hx) ▸ he)
                          have hxe1' : x ≠ pE.c' := fun h => by
                            have := he1_disj_rest pE.c' pE.mem_c'
                            have hin : inComps G d₁ restE pE.c' = true := (inComps_iff G d₁ restE pE.c').mpr ⟨e, he, h ▸ hx⟩
                            rw [this] at hin; exact Bool.noConfusion hin
                          have hxc1 : x ≠ c₁ := fun h => by
                            have hin : inComps G d₁ restE c₁ = true := (inComps_iff G d₁ restE c₁).mpr ⟨e, he, h ▸ hx⟩
                            rw [hc1_outR] at hin; exact Bool.noConfusion hin
                          have hxd1 : x ≠ d₁ := comp_ne_r hx
                          have hxl1 : x ≠ l₁ := fun h => by
                            have hin : inComps G d₁ restE l₁ = true := (inComps_iff G d₁ restE l₁).mpr ⟨e, he, h ▸ hx⟩
                            rw [hl1_outR] at hin; exact Bool.noConfusion hin
                          have hxl2 : x ≠ l₂ := fun h => by
                            have := hls_outEk l₂ hl2_mem; rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at this
                            have hin : inComps G d₁ restE l₂ = true := (inComps_iff G d₁ restE l₂).mpr ⟨e, he, h ▸ hx⟩
                            rw [this.2] at hin; exact Bool.noConfusion hin
                          dsimp [S2A₀]; rw [setTrue_ne _ hxl1, clearHoles_not_mem _ (by simp [hxc1, hxd1, hxl2])]
                          dsimp [S1g]; rw [clearHoles_not_mem _ (by simp [hxl1, hxe1, hxe1']), hS0_Ek e (hEk_eq ▸ List.mem_cons_of_mem _ he) x hx]
                        obtain ⟨SA, SB, restA, restB, hrA, hrB, hOut, hInA, hInB,
                          hValA, hValB, hMA, hMB, hSum⟩ :=
                          pairEven_two_runs hT d₁ restE hnd_restE hrestE_even (fun e he => (hrestE_cs e he).1)
                            (ihPairedList hT ih hrestE_cs) S2A₀ S2B₀ hS2A_d1 hS2B_d1 hS2A_rest hS2B_rest
                        have hl2_not_ls'' : l₂ ∉ ls'' := (List.nodup_cons.mp (hls'_eq ▸ hnd_ls')).1
                        have hnd_ls'' : ls''.Nodup := (List.nodup_cons.mp (hls'_eq ▸ hnd_ls')).2
                        -- Combine A
                        have hA : (l₁ :: ls'').length + (card dE_pair.1.target + sumNat (restA.map (fun d => card d.target))) ≤ Fs1 G r := by
                          have hVA := CompListValid_cons_comp hT hd1e1 dE_pair.2.1 hValA hInA he1_not_rest (fun e he => (hrestE_cs e he).1)
                          have hIA : ∀ x, inAnyComp (dE_pair.1 :: restA) x = inComps G d₁ Ek x := by
                            intro x; change (dE_pair.1.emb.inSet x || inAnyComp restA x) = inComps G d₁ Ek x
                            rw [dE_pair.2.1, hInA, hEk_eq, inComps_cons]
                          have hSc1 : SA c₁ = false := by
                            rw [(hOut c₁ hc1_outR).1]; dsimp [S2A₀]; rw [setTrue_ne _ hl1_ne_c1.symm, clearHoles_mem _ (by simp)]
                          have hSd1 : SA d₁ = false := (hOut d₁ (inComps_r_false G d₁ restE)).1.trans hS2A_d1
                          have hSr : SA r = false := by
                            rw [(hOut r hr_outR).1]; dsimp [S2A₀]; rw [setTrue_ne _ hl1_ne_r.symm,
                              clearHoles_not_mem _ (by simp [G.ne_of_adj hrc1, hd1_ne_r.symm, hl2_ne_r.symm]), hS1g_r]
                          have hMA' : ∀ d ∈ dE_pair.1 :: restA, ∀ a : Fin d.m, SA (d.emb.toFun a) = !(d.hole a) := by
                            intro d hd a; rcases List.mem_cons.mp hd with rfl | hdR
                            · apply dE_pair.2.2.1 SA; intro x hx
                              rw [(hOut x (he1_disj_rest x hx)).1]
                              have hxc1 : x ≠ c₁ := fun h => by have := hc1_outEk; rw [hEk_eq, inComps_cons, ← h, hx] at this; simp at this
                              have hxd1 : x ≠ d₁ := comp_ne_r hx
                              have hxl1 : x ≠ l₁ := fun h => by have := hls_outEk l₁ hl1_mem; rw [hEk_eq, inComps_cons, ← h, hx] at this; simp at this
                              have hxl2 : x ≠ l₂ := fun h => by have := hls_outEk l₂ hl2_mem; rw [hEk_eq, inComps_cons, ← h, hx] at this; simp at this
                              rw [pE.ac_eq, pE.ac'_eq]; dsimp only [S2A₀]; rw [setTrue_ne _ hxl1, clearHoles_not_mem _ (by simp [hxc1, hxd1, hxl2])]
                              dsimp only [S1g]
                              by_cases h1 : x = e₁ ∨ x = pE.c'
                              · simp only [h1, ↓reduceIte]; rcases h1 with rfl | rfl <;> exact clearHoles_mem _ (by simp)
                              · have h1' : x ≠ e₁ ∧ x ≠ pE.c' := ⟨fun h => h1 (Or.inl h), fun h => h1 (Or.inr h)⟩
                                simp only [h1, ↓reduceIte]
                                rw [clearHoles_not_mem _ (by simp [hxl1, h1'.1, h1'.2]), hS0_Ek e₁ (hEk_eq ▸ List.mem_cons_self) x hx]
                            · exact hMA d hdR a
                          have hnd_pegs : (l₁ :: ls'').Nodup := List.nodup_cons.mpr
                            ⟨fun h => hl1_not_ls' (hls'_eq ▸ List.mem_cons_of_mem _ h), hnd_ls''⟩
                          have hpegs : ∀ p ∈ l₁ :: ls'', inAnyComp (dE_pair.1 :: restA) p = false ∧ SA p = true := by
                            intro p hp; simp only [List.mem_cons] at hp
                            rcases hp with hpl1 | hps
                            · refine ⟨by rw [hIA, hpl1, hls_outEk l₁ hl1_mem], ?_⟩
                              rw [hpl1, (hOut l₁ hl1_outR).1]; dsimp [S2A₀]; rw [setTrue_self]
                            · have hp_ls : p ∈ ls := hls_eq ▸ List.mem_cons_of_mem _ (hls'_eq ▸ List.mem_cons_of_mem _ hps)
                              have hp_outE := hls_outEk p hp_ls
                              have hp_outR : inComps G d₁ restE p = false := by
                                rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at hp_outE; exact hp_outE.2
                              have hp_l1 : p ≠ l₁ := fun h => hl1_not_ls' (hls'_eq ▸ List.mem_cons_of_mem _ (h ▸ hps))
                              have hp_l2 : p ≠ l₂ := fun h => hl2_not_ls'' (h ▸ hps)
                              have hp_c1 : p ≠ c₁ := fun h => hc1_not_ls (h ▸ hp_ls)
                              have hp_d1 : p ≠ d₁ := fun h => hd1_not_ls (h ▸ hp_ls)
                              have hp_e1 : p ≠ e₁ := fun h => by rw [h, hEk_eq, inComps_cons, comp_self hd1e1] at hp_outE; simp at hp_outE
                              have hp_e1' : p ≠ pE.c' := fun h => by rw [h, hEk_eq, inComps_cons, pE.mem_c'] at hp_outE; simp at hp_outE
                              refine ⟨by rw [hIA, hp_outE], ?_⟩
                              rw [(hOut p hp_outR).1]; dsimp [S2A₀]; rw [setTrue_ne _ hp_l1, clearHoles_not_mem _ (by simp [hp_c1, hp_d1, hp_l2])]
                              dsimp [S1g]; rw [clearHoles_not_mem _ (by simp [hp_l1, hp_e1, hp_e1']), hS0_ls p hp_ls]
                          have hle := vertex_d1_combine_bound hT hrc1 hc1d1 hCr_eq hly_nil hDk_sing
                            (hr1g.trans (hr2A₀.trans hrA)) (dE_pair.1 :: restA) hVA hIA hMA' (Or.inl hSc1) hSd1
                            (fun l _ ⟨hSr', _⟩ => by rw [hSr] at hSr'; exact Bool.noConfusion hSr')
                            (l₁ :: ls'') hnd_pegs hpegs
                          simp only [List.map_cons, sumNat_cons] at hle; exact hle
                        -- Combine B
                        have hB : (l₂ :: ls'').length + (card dE_at.1.target + sumNat (restB.map (fun d => card d.target))) ≤ Fs1 G r := by
                          have hVB := CompListValid_cons_comp hT hd1e1 dE_at.2.1 hValB hInB he1_not_rest (fun e he => (hrestE_cs e he).1)
                          have hIB : ∀ x, inAnyComp (dE_at.1 :: restB) x = inComps G d₁ Ek x := by
                            intro x; change (dE_at.1.emb.inSet x || inAnyComp restB x) = inComps G d₁ Ek x
                            rw [dE_at.2.1, hInB, hEk_eq, inComps_cons]
                          have hSc1 : SB c₁ = false := by
                            rw [(hOut c₁ hc1_outR).2]; dsimp [S2B₀]; rw [setTrue_ne _ he1_ne_c1.symm, clearHoles_mem _ (by simp)]
                          have hSd1 : SB d₁ = false := (hOut d₁ (inComps_r_false G d₁ restE)).2.trans hS2B_d1
                          have hSr : SB r = false := by
                            rw [(hOut r hr_outR).2]; dsimp [S2B₀]; rw [setTrue_ne _ he1_ne_r.symm, clearHoles_not_mem _ (by simp [G.ne_of_adj hrc1, hd1_ne_r.symm]), hS1g_r]
                          have hMB' : ∀ d ∈ dE_at.1 :: restB, ∀ a : Fin d.m, SB (d.emb.toFun a) = !(d.hole a) := by
                            intro d hd a; rcases List.mem_cons.mp hd with rfl | hdR
                            · apply dE_at.2.2.1 SB; intro x hx
                              rw [(hOut x (he1_disj_rest x hx)).2]
                              have hxc1 : x ≠ c₁ := fun h => by have := hc1_outEk; rw [hEk_eq, inComps_cons, ← h, hx] at this; simp at this
                              have hxd1 : x ≠ d₁ := comp_ne_r hx
                              have hxl1 : x ≠ l₁ := fun h => by have := hls_outEk l₁ hl1_mem; rw [hEk_eq, inComps_cons, ← h, hx] at this; simp at this
                              rw [pE.ac'_eq]; dsimp only [S2B₀]
                              by_cases hxe1 : x = e₁
                              · subst hxe1; rw [setTrue_self]; simp [G.ne_of_adj pE.adj_cc']
                              · rw [setTrue_ne _ hxe1, clearHoles_not_mem _ (by simp [hxc1, hxd1])]
                                dsimp only [S1g]
                                by_cases hxe1' : x = pE.c'
                                · subst hxe1'; rw [clearHoles_mem _ (by simp)]; simp
                                · rw [clearHoles_not_mem _ (by simp [hxl1, hxe1, hxe1']), hS0_Ek e₁ (hEk_eq ▸ List.mem_cons_self) x hx]
                                  simp [hxe1']
                            · exact hMB d hdR a
                          have hpegs : ∀ p ∈ l₂ :: ls'', inAnyComp (dE_at.1 :: restB) p = false ∧ SB p = true := by
                            intro p hp
                            have hp_ls : p ∈ ls := hls_eq ▸ List.mem_cons_of_mem _ (hls'_eq ▸ hp)
                            have hp_outE := hls_outEk p hp_ls
                            have hp_outR : inComps G d₁ restE p = false := by
                              rw [hEk_eq, inComps_cons, Bool.or_eq_false_iff] at hp_outE; exact hp_outE.2
                            have hp_l1 : p ≠ l₁ := fun h => hl1_not_ls' (hls'_eq ▸ (h ▸ hp))
                            have hp_c1 : p ≠ c₁ := fun h => hc1_not_ls (h ▸ hp_ls)
                            have hp_d1 : p ≠ d₁ := fun h => hd1_not_ls (h ▸ hp_ls)
                            have hp_e1 : p ≠ e₁ := fun h => by rw [h, hEk_eq, inComps_cons, comp_self hd1e1] at hp_outE; simp at hp_outE
                            have hp_e1' : p ≠ pE.c' := fun h => by rw [h, hEk_eq, inComps_cons, pE.mem_c'] at hp_outE; simp at hp_outE
                            refine ⟨by rw [hIB, hp_outE], ?_⟩
                            rw [(hOut p hp_outR).2]; dsimp [S2B₀]; rw [setTrue_ne _ hp_e1, clearHoles_not_mem _ (by simp [hp_c1, hp_d1])]
                            dsimp [S1g]; rw [clearHoles_not_mem _ (by simp [hp_l1, hp_e1, hp_e1']), hS0_ls p hp_ls]
                          have hle := vertex_d1_combine_bound hT hrc1 hc1d1 hCr_eq hly_nil hDk_sing
                            (hr1g.trans (hr2B₀.trans hrB)) (dE_at.1 :: restB) hVB hIB hMB' (Or.inl hSc1) hSd1
                            (fun l _ ⟨hSr', _⟩ => by rw [hSr] at hSr'; exact Bool.noConfusion hSr')
                            (l₂ :: ls'') (hls'_eq ▸ hnd_ls') hpegs
                          simp only [List.map_cons, sumNat_cons] at hle; exact hle
                        have hls_len : ls.length = ls''.length + 2 := by rw [hls_eq, hls'_eq]; simp
                        simp only [List.length_cons] at hA hB
                        rw [sumNat_map_add_one] at hSum
                        dsimp only [Cr] at hCr_eq
                        rw [hCr_eq] at halpha
                        simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at halpha
                        have hEk_sum : sumNat (Ek.map (fun e => alpha (induceGraph G (comp G d₁ e)))) =
                            alpha (induceGraph G (comp G d₁ e₁)) + sumNat (restE.map (fun e => alpha (induceGraph G (comp G d₁ e)))) := by
                          rw [hEk_eq, List.map_cons, sumNat_cons]
                        dsimp only [ls, lz, Ek] at *
                        omega




/-! ### Part 3: Proof of `(D3)` (`Fs1 G v + Fs2 G u v ≥ alpha G`) -/

private theorem mem_split_aux {α : Type} {a : α} : ∀ {l : List α}, a ∈ l → ∃ s t : List α, l = s ++ a :: t
  | _ :: l, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨[], l, rfl⟩
    · obtain ⟨s, t, rfl⟩ := mem_split_aux h'
      exact ⟨_ :: s, t, rfl⟩

private theorem nodup_sumNat_eq_of_iff {α : Type} (f : α → Nat) :
    ∀ {L₁ L₂ : List α}, L₁.Nodup → L₂.Nodup → (∀ x, x ∈ L₁ ↔ x ∈ L₂) →
      sumNat (L₁.map f) = sumNat (L₂.map f)
  | [], L₂, _, _, hiff => by
    cases L₂ with
    | nil => rfl
    | cons x _ => exact absurd ((hiff x).mpr List.mem_cons_self) (by simp)
  | a :: L₁', L₂, hnd1, hnd2, hiff => by
    have ha_not_L1 : a ∉ L₁' := (List.nodup_cons.mp hnd1).1
    have hnd1' : L₁'.Nodup := (List.nodup_cons.mp hnd1).2
    have ha_L2 : a ∈ L₂ := (hiff a).mp List.mem_cons_self
    obtain ⟨s, t, rfl⟩ := mem_split_aux ha_L2
    have hnd_st : (s ++ t).Nodup := by
      rw [List.nodup_append] at hnd2 ⊢
      have hnd_at := (List.nodup_cons.mp hnd2.2.1)
      refine ⟨hnd2.1, hnd_at.2, fun x hxs y hyt heq => ?_⟩
      exact hnd2.2.2 x hxs y (List.mem_cons_of_mem _ hyt) heq
    have ha_not_s : a ∉ s := fun h => by
      rw [List.nodup_append] at hnd2
      exact hnd2.2.2 a h a List.mem_cons_self rfl
    have ha_not_t : a ∉ t := by
      rw [List.nodup_append] at hnd2
      exact (List.nodup_cons.mp hnd2.2.1).1
    have hiff' : ∀ x, x ∈ L₁' ↔ x ∈ s ++ t := by
      intro x
      have hx_ne : x ∈ L₁' → x ≠ a := fun h heq => ha_not_L1 (heq ▸ h)
      have hx_ne2 : x ∈ s ++ t → x ≠ a := fun h heq => by
        subst heq; rcases List.mem_append.mp h with hs | ht
        · exact ha_not_s hs
        · exact ha_not_t ht
      constructor
      · intro hx
        have h2 := (hiff x).mp (List.mem_cons_of_mem _ hx)
        simp only [List.mem_append, List.mem_cons] at h2 ⊢
        rcases h2 with hs | rfl | ht
        · exact Or.inl hs
        · exact absurd rfl (hx_ne hx)
        · exact Or.inr ht
      · intro hx
        have h2 : x ∈ s ++ a :: t := by
          simp only [List.mem_append, List.mem_cons] at hx ⊢
          rcases hx with hs | ht
          · exact Or.inl hs
          · exact Or.inr (Or.inr ht)
        rcases List.mem_cons.mp ((hiff x).mpr h2) with rfl | h1
        · exact absurd rfl (hx_ne2 hx)
        · exact h1
    have ih := nodup_sumNat_eq_of_iff f hnd1' hnd_st hiff'
    simp only [List.map_cons, sumNat_cons, List.map_append, sumNat_append] at ih ⊢
    omega

private theorem nodup_length_eq_of_iff {α : Type} {L₁ L₂ : List α}
    (h1 : L₁.Nodup) (h2 : L₂.Nodup) (hiff : ∀ x, x ∈ L₁ ↔ x ∈ L₂) :
    L₁.length = L₂.length := by
  have h := nodup_sumNat_eq_of_iff (fun _ => 1) h1 h2 hiff
  have hsum : ∀ (L : List α), sumNat (L.map (fun _ => 1)) = L.length := by
    intro L; induction L with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, sumNat_cons, List.length_cons]; omega
  rw [hsum L₁, hsum L₂] at h
  exact h

/-- Generalized edge combine bound with arbitrary nodup `pegs` outside `cu ++ cv`,
    allowing `u` or `v` to be `true` when isolated. -/
private theorem edge_pegs_combine_bound {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v) {H S : Fin n → Bool} (hreach : Reach G (initCfg H) S)
    (cu cv : List (CompData G))
    (hVA : CompListValid cu) (hVB : CompListValid cv)
    (hIA : ∀ x, inAnyComp cu x = inComps G u (nontrivNeighborsEdge G u v) x)
    (hIB : ∀ x, inAnyComp cv x = inComps G v (nontrivNeighborsEdge G v u) x)
    (hMA : ∀ d ∈ cu, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a))
    (hMB : ∀ d ∈ cv, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a))
    (hSu_iso : ∀ y, S u = true → G.adj u y → S y = false ∧ inAnyComp (cu ++ cv) y = false)
    (hSv_iso : ∀ y, S v = true → G.adj v y → S y = false ∧ inAnyComp (cu ++ cv) y = false)
    (pegs : List (Fin n)) (hnd : pegs.Nodup)
    (hpegs : ∀ p ∈ pegs, inAnyComp (cu ++ cv) p = false ∧ S p = true) :
    pegs.length + sumNat (cu.map (fun d => card d.target)) +
      sumNat (cv.map (fun d => card d.target)) ≤ Fs G H := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  let Au := nontrivNeighborsEdge G u v
  let Bv := nontrivNeighborsEdge G v u
  have hA_sub : ∀ x, inAnyComp cu x = true → comp G v u x = true ∧ x ≠ u := by
    intro x hx; rw [hIA] at hx
    obtain ⟨a, ha, hxa⟩ := (inComps_iff G u Au x).mp hx
    have ha_info := mem_nontrivNeighborsEdge.mp ha
    exact ⟨comp_sub_edge hT huv ha_info.1 ha_info.2.2 hxa, comp_ne_r hxa⟩
  have hB_sub : ∀ x, inAnyComp cv x = true → comp G u v x = true ∧ x ≠ v := by
    intro x hx; rw [hIB] at hx
    obtain ⟨b, hb, hxb⟩ := (inComps_iff G v Bv x).mp hx
    have hb_info := mem_nontrivNeighborsEdge.mp hb
    exact ⟨comp_sub_edge hT (G.symm huv) hb_info.1 hb_info.2.2 hxb, comp_ne_r hxb⟩
  have hval := CompListValid_edge_append hT huv hVA hVB hA_sub hB_sub
  have hmatch : ∀ d ∈ cu ++ cv, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a) := by
    intro d hd a
    rcases List.mem_append.mp hd with hdu | hdv
    · exact hMA d hdu a
    · exact hMB d hdv a
  have hiso : ∀ x y, inAnyComp (cu ++ cv) x = false → S x = true → G.adj x y →
      S y = false ∧ inAnyComp (cu ++ cv) y = false := by
    intro x y hxOut hxS hxy
    by_cases hxu : x = u
    · subst hxu; exact hSu_iso y hxS hxy
    · by_cases hxv : x = v
      · subst hxv; exact hSv_iso y hxS hxy
      · rw [inAnyComp_append, hIA, hIB, Bool.or_eq_false_iff] at hxOut
        rcases comp_edge_cover hT huv x with hxTu | hxTv
        · obtain ⟨a, hua, hxa⟩ := comp_cover hT hxu
          have hav : a ≠ v := fun h => comp_edge_disjoint hT huv x ⟨hxTu, h ▸ hxa⟩
          have hdeg := deg_pos_of_adj (G.symm hua)
          have ha_deg1 : G.deg a = 1 := by
            by_cases hd1 : G.deg a = 1
            · exact hd1
            · exfalso
              have ha_mem : a ∈ Au := mem_nontrivNeighborsEdge.mpr ⟨hua, by omega, hav⟩
              have hin : inComps G u Au x = true := (inComps_iff G u Au x).mpr ⟨a, ha_mem, hxa⟩
              rw [hxOut.1] at hin; exact Bool.noConfusion hin
          have hxa_eq := comp_eq_singleton_of_deg_one hua ha_deg1 x hxa
          subst hxa_eq
          obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff x).mp ha_deg1
          have hyu : y = u := huniq y hxy |>.trans (huniq u (G.symm hua)).symm
          subst hyu
          have hySu : S y = false := by
            cases hSy : S y
            · rfl
            · exfalso; exact Bool.noConfusion ((hSu_iso x hSy (G.symm hxy)).1.symm.trans hxS)
          have hyB : inComps G v Bv y = false := by
            rw [Bool.eq_false_iff]; intro hin
            exact comp_edge_disjoint hT huv y ⟨comp_self (G.symm huv), (hB_sub y (by rw [hIB]; exact hin)).1⟩
          refine ⟨hySu, ?_⟩
          rw [inAnyComp_append, hIA, hIB, inComps_r_false, hyB]; rfl
        · obtain ⟨b, hvb, hxb⟩ := comp_cover hT hxv
          have hbu : b ≠ u := fun h => comp_edge_disjoint hT huv x ⟨h ▸ hxb, hxTv⟩
          have hdeg := deg_pos_of_adj (G.symm hvb)
          have hb_deg1 : G.deg b = 1 := by
            by_cases hd1 : G.deg b = 1
            · exact hd1
            · exfalso
              have hb_mem : b ∈ Bv := mem_nontrivNeighborsEdge.mpr ⟨hvb, by omega, hbu⟩
              have hin : inComps G v Bv x = true := (inComps_iff G v Bv x).mpr ⟨b, hb_mem, hxb⟩
              rw [hxOut.2] at hin; exact Bool.noConfusion hin
          have hxb_eq := comp_eq_singleton_of_deg_one hvb hb_deg1 x hxb
          subst hxb_eq
          obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff x).mp hb_deg1
          have hyv : y = v := huniq y hxy |>.trans (huniq v (G.symm hvb)).symm
          subst hyv
          have hySv : S y = false := by
            cases hSy : S y
            · rfl
            · exfalso; exact Bool.noConfusion ((hSv_iso x hSy (G.symm hxy)).1.symm.trans hxS)
          have hyA : inComps G u Au y = false := by
            rw [Bool.eq_false_iff]; intro hin
            exact comp_edge_disjoint hT huv y ⟨(hA_sub y (by rw [hIA]; exact hin)).1, comp_self huv⟩
          refine ⟨hySv, ?_⟩
          rw [inAnyComp_append, hIA, hIB, hyA, inComps_r_false]; rfl
  have hle := le_Fs_of_combine_isolated hreach (cu ++ cv) hval hmatch hiso
  have hpegs_sub : ∀ p ∈ pegs, !inAnyComp (cu ++ cv) p && S p = true := by
    intro p hp; rw [(hpegs p hp).1, (hpegs p hp).2]; rfl
  have hcnt := countP_ge_length_of_subset (fun w => !inAnyComp (cu ++ cv) w && S w) pegs hnd hpegs_sub
  rw [List.map_append, sumNat_append] at hle
  omega

/-- Apply G3 at `(v, u; x; b₁, b₂)` (`u` is filled with leaf `x`, `v` is a hole, `b₁ :: b₂ :: rest`
    is an even list of nontrivial neighbors at `v`) and pair `rest` via G1. -/
private theorem apply_G3_even_tail {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    {u v x b₁ b₂ : Fin n} {rest : List (Fin n)}
    (huv : G.adj u v) (hux : G.adj u x) (hx_ne_v : x ≠ v)
    (hnd : (b₁ :: b₂ :: rest).Nodup) (heven : rest.length % 2 = 0)
    (hcs : ∀ b ∈ b₁ :: b₂ :: rest, G.adj v b ∧ 2 ≤ G.deg b)
    (hb_ne_u : ∀ b ∈ b₁ :: b₂ :: rest, b ≠ u)
    (S₀ : Fin n → Bool) (hSv : S₀ v = false) (hSu : S₀ u = true) (hSx : S₀ x = true)
    (hSfull : ∀ b ∈ b₁ :: b₂ :: rest, ∀ z, comp G v b z = true → S₀ z = true) :
    ∃ (S_A S_B : Fin n → Bool) (comps_A comps_B : List (CompData G)),
      Reach G S₀ S_A ∧ Reach G S₀ S_B ∧
      S_A u = false ∧ S_B u = false ∧ S_A v = false ∧ S_B v = false ∧
      (∀ z, z ≠ u → z ≠ v → inComps G v (b₁ :: b₂ :: rest) z = false → S_A z = S₀ z ∧ S_B z = S₀ z) ∧
      (∀ z, inAnyComp comps_A z = inComps G v (b₁ :: b₂ :: rest) z) ∧
      (∀ z, inAnyComp comps_B z = inComps G v (b₁ :: b₂ :: rest) z) ∧
      CompListValid comps_A ∧ CompListValid comps_B ∧
      (∀ d ∈ comps_A, ∀ a : Fin d.m, S_A (d.emb.toFun a) = !(d.hole a)) ∧
      (∀ d ∈ comps_B, ∀ a : Fin d.m, S_B (d.emb.toFun a) = !(d.hole a)) ∧
      sumNat (comps_A.map (fun d => card d.target)) +
        sumNat (comps_B.map (fun d => card d.target)) ≥
        alpha (induceGraph G (comp G v b₁)) + alpha (induceGraph G (comp G v b₂)) +
        sumNat (rest.map (fun b => alpha (induceGraph G (comp G v b)) + 1)) := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hnd1 : b₁ ∉ b₂ :: rest := (List.nodup_cons.mp hnd).1
  have hnd2 : b₂ ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have hnd_rest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
  have hne12 : b₁ ≠ b₂ := fun h => hnd1 (h ▸ List.mem_cons_self)
  have hb1_info := hcs b₁ List.mem_cons_self
  have hb2_info := hcs b₂ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hcs_rest : ∀ b ∈ rest, G.adj v b ∧ 2 ≤ G.deg b :=
    fun b hb => hcs b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  have hb1_ne_u : b₁ ≠ u := hb_ne_u b₁ List.mem_cons_self
  have hb2_ne_u : b₂ ≠ u := hb_ne_u b₂ (List.mem_cons_of_mem _ List.mem_cons_self)
  let p₁ := ihPairedComp hT ih hb1_info.1 hb1_info.2
  let p₂ := ihPairedComp hT ih hb2_info.1 hb2_info.2
  have hx_Tu : comp G v u x = true :=
    comp_walkOn_mem (comp_self (G.symm huv)) (.cons (decide_eq_true huv_ne) hux (.nil (decide_eq_true hx_ne_v)))
  have hb_Tv : ∀ b ∈ b₁ :: b₂ :: rest, ∀ z, comp G v b z = true → comp G u v z = true :=
    fun b hb z hz => comp_sub_edge hT (G.symm huv) (hcs b hb).1 (hb_ne_u b hb) hz
  have hb1_ne_p2' : b₁ ≠ p₂.c' := by
    intro h
    have := comp_unique hT hb1_info.1 hb2_info.1 (comp_self hb1_info.1) (h ▸ p₂.mem_c')
    exact hne12 this
  have hb2_ne_p1' : b₂ ≠ p₁.c' := by
    intro h
    have := comp_unique hT hb2_info.1 hb1_info.1 (comp_self hb2_info.1) (h ▸ p₁.mem_c')
    exact hne12 this.symm
  have hx_ne_b1 : x ≠ b₁ := fun h => comp_edge_disjoint hT huv x ⟨hx_Tu, h ▸ hb_Tv b₁ List.mem_cons_self b₁ (comp_self hb1_info.1)⟩
  have hx_ne_b2 : x ≠ b₂ := fun h => comp_edge_disjoint hT huv x ⟨hx_Tu, h ▸ hb_Tv b₂ (List.mem_cons_of_mem _ List.mem_cons_self) b₂ (comp_self hb2_info.1)⟩
  have hx_ne_p1' : x ≠ p₁.c' := fun h => comp_edge_disjoint hT huv x ⟨hx_Tu, h ▸ hb_Tv b₁ List.mem_cons_self p₁.c' p₁.mem_c'⟩
  have hx_ne_p2' : x ≠ p₂.c' := fun h => comp_edge_disjoint hT huv x ⟨hx_Tu, h ▸ hb_Tv b₂ (List.mem_cons_of_mem _ List.mem_cons_self) p₂.c' p₂.mem_c'⟩
  have hu_ne_p1' : u ≠ p₁.c' := fun h => hb1_ne_u (comp_unique hT hb1_info.1 (G.symm huv) p₁.mem_c' (h ▸ comp_self (G.symm huv)))
  have hu_ne_p2' : u ≠ p₂.c' := fun h => hb2_ne_u (comp_unique hT hb2_info.1 (G.symm huv) p₂.mem_c' (h ▸ comp_self (G.symm huv)))
  have hp1'_ne_v : p₁.c' ≠ v := comp_ne_r p₁.mem_c'
  have hp2'_ne_v : p₂.c' ≠ v := comp_ne_r p₂.mem_c'
  let SA₀ := clearHoles S₀ [u, b₁, b₂, p₂.c']
  let SB₀ := clearHoles S₀ [u, b₂, b₁, p₁.c']
  have hrA₀ : Reach G S₀ SA₀ :=
    gadget_G3 huv (G.symm hux) hb1_info.1 hb2_info.1 p₂.adj_cc'
      hSv hSu hSx
      (hSfull b₁ List.mem_cons_self b₁ (comp_self hb1_info.1))
      (hSfull b₂ (List.mem_cons_of_mem _ List.mem_cons_self) b₂ (comp_self hb2_info.1))
      (hSfull b₂ (List.mem_cons_of_mem _ List.mem_cons_self) p₂.c' p₂.mem_c')
      hx_ne_b1 hx_ne_b2 hx_ne_p2' hb1_ne_u.symm hb2_ne_u.symm hu_ne_p2' hne12 hb1_ne_p2' hp2'_ne_v
  have hrB₀ : Reach G S₀ SB₀ :=
    gadget_G3 huv (G.symm hux) hb2_info.1 hb1_info.1 p₁.adj_cc'
      hSv hSu hSx
      (hSfull b₂ (List.mem_cons_of_mem _ List.mem_cons_self) b₂ (comp_self hb2_info.1))
      (hSfull b₁ List.mem_cons_self b₁ (comp_self hb1_info.1))
      (hSfull b₁ List.mem_cons_self p₁.c' p₁.mem_c')
      hx_ne_b2 hx_ne_b1 hx_ne_p1' hb2_ne_u.symm hb1_ne_u.symm hu_ne_p1' hne12.symm hb2_ne_p1' hp1'_ne_v
  have hSAv : SA₀ v = false := by
    dsimp [SA₀]; rw [clearHoles_not_mem _ (by simp [huv_ne.symm, G.ne_of_adj hb1_info.1, G.ne_of_adj hb2_info.1, hp2'_ne_v.symm]), hSv]
  have hSBv : SB₀ v = false := by
    dsimp [SB₀]; rw [clearHoles_not_mem _ (by simp [huv_ne.symm, G.ne_of_adj hb2_info.1, G.ne_of_adj hb1_info.1, hp1'_ne_v.symm]), hSv]
  have hSAu : SA₀ u = false := by dsimp [SA₀]; rw [clearHoles_mem _ (by simp)]
  have hSBu : SB₀ u = false := by dsimp [SB₀]; rw [clearHoles_mem _ (by simp)]
  have hdisj_b1_rest : ∀ z, comp G v b₁ z = true → inComps G v rest z = false ∧ z ≠ u ∧ z ≠ b₂ ∧ z ≠ p₂.c' := by
    intro z hz
    have hrest : inComps G v rest z = false := by
      rw [Bool.eq_false_iff]; intro hin
      obtain ⟨b, hb, hzb⟩ := (inComps_iff G v rest z).mp hin
      exact hnd1 (List.mem_cons_of_mem _ ((comp_unique hT hb1_info.1 (hcs_rest b hb).1 hz hzb) ▸ hb))
    have h2 : z ≠ b₂ := fun h => hne12 (comp_unique hT hb1_info.1 hb2_info.1 hz (by rw [h]; exact comp_self hb2_info.1))
    have h3 : z ≠ p₂.c' := fun h => hne12 (comp_unique hT hb1_info.1 hb2_info.1 hz (by rw [h]; exact p₂.mem_c'))
    have h4 : z ≠ u := fun h => hb1_ne_u (comp_unique hT hb1_info.1 (G.symm huv) hz (by rw [h]; exact comp_self (G.symm huv)))
    exact ⟨hrest, h4, h2, h3⟩
  have hdisj_b2_rest : ∀ z, comp G v b₂ z = true → inComps G v rest z = false ∧ z ≠ u ∧ z ≠ b₁ ∧ z ≠ p₁.c' := by
    intro z hz
    have hrest : inComps G v rest z = false := by
      rw [Bool.eq_false_iff]; intro hin
      obtain ⟨b, hb, hzb⟩ := (inComps_iff G v rest z).mp hin
      exact hnd2 ((comp_unique hT hb2_info.1 (hcs_rest b hb).1 hz hzb) ▸ hb)
    have h2 : z ≠ b₁ := fun h => hne12.symm (comp_unique hT hb2_info.1 hb1_info.1 hz (by rw [h]; exact comp_self hb1_info.1))
    have h3 : z ≠ p₁.c' := fun h => hne12.symm (comp_unique hT hb2_info.1 hb1_info.1 hz (by rw [h]; exact p₁.mem_c'))
    have h4 : z ≠ u := fun h => hb2_ne_u (comp_unique hT hb2_info.1 (G.symm huv) hz (by rw [h]; exact comp_self (G.symm huv)))
    exact ⟨hrest, h4, h2, h3⟩
  have hdisj_rest : ∀ b ∈ rest, ∀ z, comp G v b z = true →
      z ≠ u ∧ z ≠ b₁ ∧ z ≠ b₂ ∧ z ≠ p₁.c' ∧ z ≠ p₂.c' := by
    intro b hb z hz
    have hbu : z ≠ u := fun h => (hb_ne_u b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))
      (comp_unique hT (hcs_rest b hb).1 (G.symm huv) hz (by rw [h]; exact comp_self (G.symm huv)))
    have hnb1 : z ≠ b₁ := fun h => hnd1 (List.mem_cons_of_mem _ ((comp_unique hT (hcs_rest b hb).1 hb1_info.1 hz (by rw [h]; exact comp_self hb1_info.1)) ▸ hb))
    have hnb2 : z ≠ b₂ := fun h => hnd2 ((comp_unique hT (hcs_rest b hb).1 hb2_info.1 hz (by rw [h]; exact comp_self hb2_info.1)) ▸ hb)
    have hnp1 : z ≠ p₁.c' := fun h => hnd1 (List.mem_cons_of_mem _ ((comp_unique hT (hcs_rest b hb).1 hb1_info.1 hz (by rw [h]; exact p₁.mem_c')) ▸ hb))
    have hnp2 : z ≠ p₂.c' := fun h => hnd2 ((comp_unique hT (hcs_rest b hb).1 hb2_info.1 hz (by rw [h]; exact p₂.mem_c')) ▸ hb)
    exact ⟨hbu, hnb1, hnb2, hnp1, hnp2⟩
  have hSA_rest : ∀ b ∈ rest, ∀ z, comp G v b z = true → SA₀ z = true := fun b hb z hz => by
    have ⟨h1, h2, h3, _, h5⟩ := hdisj_rest b hb z hz
    dsimp [SA₀]; rw [clearHoles_not_mem _ (by simp [h1, h2, h3, h5])]
    exact hSfull b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) z hz
  have hSB_rest : ∀ b ∈ rest, ∀ z, comp G v b z = true → SB₀ z = true := fun b hb z hz => by
    have ⟨h1, h2, h3, h4, _⟩ := hdisj_rest b hb z hz
    dsimp [SB₀]; rw [clearHoles_not_mem _ (by simp [h1, h3, h2, h4])]
    exact hSfull b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) z hz
  obtain ⟨S_A, S_B, restA, restB, hrA, hrB, hOut, hInA, hInB, hValA, hValB, hMA, hMB, hSumRest⟩ :=
    pairEven_two_runs hT v rest hnd_rest heven (fun b hb => (hcs_rest b hb).1)
      (ihPairedList hT ih hcs_rest) SA₀ SB₀ hSAv hSBv hSA_rest hSB_rest
  let cA1 := mkCompAt hT hb1_info.1 p₁.ac
  let cA2 := mkCompPair hT hb2_info.1 p₂.ac p₂.ac'
  let cB1 := mkCompPair hT hb1_info.1 p₁.ac p₁.ac'
  let cB2 := mkCompAt hT hb2_info.1 p₂.ac
  have hcA1_in : ∀ z, cA1.1.emb.inSet z = comp G v b₁ z := cA1.2.1
  have hcA2_in : ∀ z, cA2.1.emb.inSet z = comp G v b₂ z := cA2.2.1
  have hcB1_in : ∀ z, cB1.1.emb.inSet z = comp G v b₁ z := cB1.2.1
  have hcB2_in : ∀ z, cB2.1.emb.inSet z = comp G v b₂ z := cB2.2.1
  have hu_out_rest : inComps G v rest u = false := by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨b, hb, hub⟩ := (inComps_iff G v rest u).mp hin
    exact (hb_ne_u b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))
      (comp_unique hT (hcs_rest b hb).1 (G.symm huv) hub (comp_self (G.symm huv)))
  refine ⟨S_A, S_B, cA1.1 :: cA2.1 :: restA, cB1.1 :: cB2.1 :: restB,
    hrA₀.trans hrA, hrB₀.trans hrB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hOut u hu_out_rest).1, hSAu]
  · rw [(hOut u hu_out_rest).2, hSBu]
  · rw [(hOut v (inComps_r_false G v rest)).1, hSAv]
  · rw [(hOut v (inComps_r_false G v rest)).2, hSBv]
  · intro z hzu hzv hzOut
    simp only [inComps_cons, Bool.or_eq_false_iff] at hzOut
    have hzv1 : comp G v b₁ z = false := hzOut.1
    have hzv2 : comp G v b₂ z = false := hzOut.2.1
    have hzvr : inComps G v rest z = false := hzOut.2.2
    have hnb1 : z ≠ b₁ := fun h => by rw [h, comp_self hb1_info.1] at hzv1; exact Bool.noConfusion hzv1
    have hnb2 : z ≠ b₂ := fun h => by rw [h, comp_self hb2_info.1] at hzv2; exact Bool.noConfusion hzv2
    have hnp1' : z ≠ p₁.c' := fun h => by rw [h, p₁.mem_c'] at hzv1; exact Bool.noConfusion hzv1
    have hnp2' : z ≠ p₂.c' := fun h => by rw [h, p₂.mem_c'] at hzv2; exact Bool.noConfusion hzv2
    obtain ⟨hA_eq, hB_eq⟩ := hOut z hzvr
    refine ⟨hA_eq.trans ?_, hB_eq.trans ?_⟩
    · dsimp [SA₀]; rw [clearHoles_not_mem _ (by simp [hzu, hnb1, hnb2, hnp2'])]
    · dsimp [SB₀]; rw [clearHoles_not_mem _ (by simp [hzu, hnb2, hnb1, hnp1'])]
  · intro z; change (cA1.1.emb.inSet z || (cA2.1.emb.inSet z || inAnyComp restA z)) = _
    rw [hcA1_in, hcA2_in, hInA, inComps_cons, inComps_cons]
  · intro z; change (cB1.1.emb.inSet z || (cB2.1.emb.inSet z || inAnyComp restB z)) = _
    rw [hcB1_in, hcB2_in, hInB, inComps_cons, inComps_cons]
  · refine CompListValid_cons_comp hT hb1_info.1 hcA1_in ?_ ?_ hnd1 (fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hr
      · exact hb2_info.1
      · exact (hcs_rest b hr).1)
    · exact CompListValid_cons_comp hT hb2_info.1 hcA2_in hValA hInA hnd2 (fun b hb => (hcs_rest b hb).1)
    · intro z; change (cA2.1.emb.inSet z || inAnyComp restA z) = _
      rw [hcA2_in, hInA, inComps_cons]
  · refine CompListValid_cons_comp hT hb1_info.1 hcB1_in ?_ ?_ hnd1 (fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hr
      · exact hb2_info.1
      · exact (hcs_rest b hr).1)
    · exact CompListValid_cons_comp hT hb2_info.1 hcB2_in hValB hInB hnd2 (fun b hb => (hcs_rest b hb).1)
    · intro z; change (cB2.1.emb.inSet z || inAnyComp restB z) = _
      rw [hcB2_in, hInB, inComps_cons]
  · intro d hd a
    rcases List.mem_cons.mp hd with rfl | hd
    · apply cA1.2.2.1 S_A; intro z hz
      have ⟨hzr, hzu, hzb2, hzp2'⟩ := hdisj_b1_rest z hz
      rw [(hOut z hzr).1, p₁.ac_eq]; dsimp [SA₀]
      by_cases hzb1 : z = b₁
      · subst hzb1; simp [clearHoles_mem]
      · rw [clearHoles_not_mem _ (by simp [hzu, hzb1, hzb2, hzp2']), hSfull b₁ List.mem_cons_self z hz]
        simp [hzb1]
    · rcases List.mem_cons.mp hd with rfl | hd
      · apply cA2.2.2.1 S_A; intro z hz
        have ⟨hzr, hzu, hzb1, _⟩ := hdisj_b2_rest z hz
        rw [(hOut z hzr).1, p₂.ac_eq, p₂.ac'_eq]; dsimp [SA₀]
        by_cases hzb2 : z = b₂ ∨ z = p₂.c'
        · simp only [hzb2, ↓reduceIte]; rcases hzb2 with rfl | rfl <;> exact clearHoles_mem _ (by simp)
        · have h1 : z ≠ b₂ ∧ z ≠ p₂.c' := ⟨fun h => hzb2 (Or.inl h), fun h => hzb2 (Or.inr h)⟩
          simp only [hzb2, ↓reduceIte]
          rw [clearHoles_not_mem _ (by simp [hzu, hzb1, h1.1, h1.2]),
            hSfull b₂ (List.mem_cons_of_mem _ List.mem_cons_self) z hz]
      · exact hMA d hd a
  · intro d hd a
    rcases List.mem_cons.mp hd with rfl | hd
    · apply cB1.2.2.1 S_B; intro z hz
      have ⟨hzr, hzu, hzb2, _⟩ := hdisj_b1_rest z hz
      rw [(hOut z hzr).2, p₁.ac_eq, p₁.ac'_eq]; dsimp [SB₀]
      by_cases hzb1 : z = b₁ ∨ z = p₁.c'
      · simp only [hzb1, ↓reduceIte]; rcases hzb1 with rfl | rfl <;> exact clearHoles_mem _ (by simp)
      · have h1 : z ≠ b₁ ∧ z ≠ p₁.c' := ⟨fun h => hzb1 (Or.inl h), fun h => hzb1 (Or.inr h)⟩
        simp only [hzb1, ↓reduceIte]
        rw [clearHoles_not_mem _ (by simp [hzu, hzb2, h1.1, h1.2]), hSfull b₁ List.mem_cons_self z hz]
    · rcases List.mem_cons.mp hd with rfl | hd
      · apply cB2.2.2.1 S_B; intro z hz
        have ⟨hzr, hzu, hzb1, hzp1'⟩ := hdisj_b2_rest z hz
        rw [(hOut z hzr).2, p₂.ac_eq]; dsimp [SB₀]
        by_cases hzb2 : z = b₂
        · subst hzb2; simp [clearHoles_mem]
        · rw [clearHoles_not_mem _ (by simp [hzu, hzb2, hzb1, hzp1']),
            hSfull b₂ (List.mem_cons_of_mem _ List.mem_cons_self) z hz]
          simp [hzb2]
      · exact hMB d hd a
  · have hD3_1 : Fs1 (induceGraph G (comp G v b₁)) p₁.ac +
        Fs2 (induceGraph G (comp G v b₁)) p₁.ac p₁.ac' ≥ alpha (induceGraph G (comp G v b₁)) := by
      rw [Fs2_symm (induceGraph G (comp G v b₁)) p₁.ac p₁.ac']
      have hadj : (induceGraph G (comp G v b₁)).adj p₁.ac' p₁.ac :=
        (induceEmb G (comp G v b₁)).map_adj.mpr (by rw [p₁.ac_eq, p₁.ac'_eq]; exact G.symm p₁.adj_cc')
      exact (ihClaimsComp hT ih hb1_info.1 hb1_info.2).D3 p₁.ac' p₁.ac hadj
    have hD3_2 : Fs1 (induceGraph G (comp G v b₂)) p₂.ac +
        Fs2 (induceGraph G (comp G v b₂)) p₂.ac p₂.ac' ≥ alpha (induceGraph G (comp G v b₂)) := by
      rw [Fs2_symm (induceGraph G (comp G v b₂)) p₂.ac p₂.ac']
      have hadj : (induceGraph G (comp G v b₂)).adj p₂.ac' p₂.ac :=
        (induceEmb G (comp G v b₂)).map_adj.mpr (by rw [p₂.ac_eq, p₂.ac'_eq]; exact G.symm p₂.adj_cc')
      exact (ihClaimsComp hT ih hb2_info.1 hb2_info.2).D3 p₂.ac' p₂.ac hadj
    rw [← cA1.2.2.2, ← cB1.2.2.2] at hD3_1
    rw [← cB2.2.2.2, ← cA2.2.2.2] at hD3_2
    simp only [List.map_cons, sumNat_cons] at hSumRest ⊢
    omega

/-- Apply G4 at `(u, v)` (`u` is the even side `a₁ :: a₂ :: restA` starting as a hole,
    `v` is the odd side `b₁ :: restB` starting filled), then pair `restA` at `u` and `restB` at `v`. -/
private theorem apply_G4_even_odd {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    {u v a₁ a₂ : Fin n} {restA : List (Fin n)} {b₁ : Fin n} {restB : List (Fin n)}
    (huv : G.adj u v)
    (hndA : (a₁ :: a₂ :: restA).Nodup) (hndB : (b₁ :: restB).Nodup)
    (hevenA : restA.length % 2 = 0) (hevenB : restB.length % 2 = 0)
    (hcsA : ∀ a ∈ a₁ :: a₂ :: restA, G.adj u a ∧ 2 ≤ G.deg a)
    (hcsB : ∀ b ∈ b₁ :: restB, G.adj v b ∧ 2 ≤ G.deg b)
    (ha_ne_v : ∀ a ∈ a₁ :: a₂ :: restA, a ≠ v)
    (hb_ne_u : ∀ b ∈ b₁ :: restB, b ≠ u)
    (S₀ : Fin n → Bool) (hSu : S₀ u = false) (hSv : S₀ v = true)
    (hSfullA : ∀ a ∈ a₁ :: a₂ :: restA, ∀ z, comp G u a z = true → S₀ z = true)
    (hSfullB : ∀ b ∈ b₁ :: restB, ∀ z, comp G v b z = true → S₀ z = true) :
    ∃ (S_A S_B : Fin n → Bool) (cu_A cu_B cv_A cv_B : List (CompData G)),
      Reach G S₀ S_A ∧ Reach G S₀ S_B ∧
      S_A u = false ∧ S_B u = false ∧ S_A v = false ∧ S_B v = false ∧
      (∀ z, z ≠ v → inComps G u (a₁ :: a₂ :: restA) z = false →
        inComps G v (b₁ :: restB) z = false → S_A z = S₀ z ∧ S_B z = S₀ z) ∧
      (∀ z, inAnyComp cu_A z = inComps G u (a₁ :: a₂ :: restA) z) ∧
      (∀ z, inAnyComp cu_B z = inComps G u (a₁ :: a₂ :: restA) z) ∧
      (∀ z, inAnyComp cv_A z = inComps G v (b₁ :: restB) z) ∧
      (∀ z, inAnyComp cv_B z = inComps G v (b₁ :: restB) z) ∧
      CompListValid cu_A ∧ CompListValid cu_B ∧ CompListValid cv_A ∧ CompListValid cv_B ∧
      (∀ d ∈ cu_A, ∀ a : Fin d.m, S_A (d.emb.toFun a) = !(d.hole a)) ∧
      (∀ d ∈ cu_B, ∀ a : Fin d.m, S_B (d.emb.toFun a) = !(d.hole a)) ∧
      (∀ d ∈ cv_A, ∀ a : Fin d.m, S_A (d.emb.toFun a) = !(d.hole a)) ∧
      (∀ d ∈ cv_B, ∀ a : Fin d.m, S_B (d.emb.toFun a) = !(d.hole a)) ∧
      sumNat (cu_A.map (fun d => card d.target)) + sumNat (cu_B.map (fun d => card d.target)) +
        sumNat (cv_A.map (fun d => card d.target)) + sumNat (cv_B.map (fun d => card d.target)) ≥
        sumNat ((a₁ :: a₂ :: restA).map (fun a => alpha (induceGraph G (comp G u a)) + 1)) +
        (alpha (induceGraph G (comp G v b₁)) - 1) +
        sumNat (restB.map (fun b => alpha (induceGraph G (comp G v b)) + 1)) := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hndA1 : a₁ ∉ a₂ :: restA := (List.nodup_cons.mp hndA).1
  have hndA2 : a₂ ∉ restA := (List.nodup_cons.mp (List.nodup_cons.mp hndA).2).1
  have hnd_restA : restA.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hndA).2).2
  have hndB1 : b₁ ∉ restB := (List.nodup_cons.mp hndB).1
  have hnd_restB : restB.Nodup := (List.nodup_cons.mp hndB).2
  have hne12 : a₁ ≠ a₂ := fun h => hndA1 (h ▸ List.mem_cons_self)
  have ha1_info := hcsA a₁ List.mem_cons_self
  have ha2_info := hcsA a₂ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hb1_info := hcsB b₁ List.mem_cons_self
  have hcs_restA : ∀ a ∈ restA, G.adj u a ∧ 2 ≤ G.deg a :=
    fun a ha => hcsA a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
  have hcs_restB : ∀ b ∈ restB, G.adj v b ∧ 2 ≤ G.deg b :=
    fun b hb => hcsB b (List.mem_cons_of_mem _ hb)
  have ha1_ne_v : a₁ ≠ v := ha_ne_v a₁ List.mem_cons_self
  have ha2_ne_v : a₂ ≠ v := ha_ne_v a₂ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hb1_ne_u : b₁ ≠ u := hb_ne_u b₁ List.mem_cons_self
  let p₁ := ihPairedComp hT ih ha1_info.1 ha1_info.2
  let p₂ := ihPairedComp hT ih ha2_info.1 ha2_info.2
  have hp1'_ne_v : p₁.c' ≠ v := fun h => ha1_ne_v (comp_unique hT ha1_info.1 huv p₁.mem_c' (by rw [h]; exact comp_self huv))
  have hp2'_ne_v : p₂.c' ≠ v := fun h => ha2_ne_v (comp_unique hT ha2_info.1 huv p₂.mem_c' (by rw [h]; exact comp_self huv))
  have ha_Tu : ∀ a ∈ a₁ :: a₂ :: restA, ∀ z, comp G u a z = true → comp G v u z = true :=
    fun a ha z hz => comp_sub_edge hT huv (hcsA a ha).1 (ha_ne_v a ha) hz
  have hb_Tv : ∀ b ∈ b₁ :: restB, ∀ z, comp G v b z = true → comp G u v z = true :=
    fun b hb z hz => comp_sub_edge hT (G.symm huv) (hcsB b hb).1 (hb_ne_u b hb) hz
  have hb1_ne_a1 : b₁ ≠ a₁ := fun h => comp_edge_disjoint hT huv b₁
    ⟨h ▸ ha_Tu a₁ List.mem_cons_self a₁ (comp_self ha1_info.1), hb_Tv b₁ List.mem_cons_self b₁ (comp_self hb1_info.1)⟩
  have hb1_ne_a2 : b₁ ≠ a₂ := fun h => comp_edge_disjoint hT huv b₁
    ⟨h ▸ ha_Tu a₂ (List.mem_cons_of_mem _ List.mem_cons_self) a₂ (comp_self ha2_info.1), hb_Tv b₁ List.mem_cons_self b₁ (comp_self hb1_info.1)⟩
  have hb1_ne_p1' : b₁ ≠ p₁.c' := fun h => comp_edge_disjoint hT huv b₁
    ⟨h ▸ ha_Tu a₁ List.mem_cons_self p₁.c' p₁.mem_c', hb_Tv b₁ List.mem_cons_self b₁ (comp_self hb1_info.1)⟩
  have hb1_ne_p2' : b₁ ≠ p₂.c' := fun h => comp_edge_disjoint hT huv b₁
    ⟨h ▸ ha_Tu a₂ (List.mem_cons_of_mem _ List.mem_cons_self) p₂.c' p₂.mem_c', hb_Tv b₁ List.mem_cons_self b₁ (comp_self hb1_info.1)⟩
  have ha1_ne_p2' : a₁ ≠ p₂.c' := fun h =>
    hne12 (comp_unique hT ha1_info.1 ha2_info.1 (comp_self ha1_info.1) (h ▸ p₂.mem_c'))
  have ha2_ne_p1' : a₂ ≠ p₁.c' := fun h =>
    hne12 (comp_unique hT ha1_info.1 ha2_info.1 (h ▸ p₁.mem_c') (comp_self ha2_info.1))
  let SA₁ := clearHoles S₀ [v, b₁, a₁, p₂.c']
  let SB₁ := clearHoles S₀ [v, b₁, a₂, p₁.c']
  have hrA₁ : Reach G S₀ SA₁ :=
    gadget_G4 huv ha1_info.1 ha2_info.1 p₂.adj_cc' hb1_info.1 hSu hSv
      (hSfullA a₁ List.mem_cons_self a₁ (comp_self ha1_info.1))
      (hSfullA a₂ (List.mem_cons_of_mem _ List.mem_cons_self) a₂ (comp_self ha2_info.1))
      (hSfullA a₂ (List.mem_cons_of_mem _ List.mem_cons_self) p₂.c' p₂.mem_c')
      (hSfullB b₁ List.mem_cons_self b₁ (comp_self hb1_info.1))
      ha1_ne_v.symm ha2_ne_v.symm hp2'_ne_v.symm hb1_ne_a1 hb1_ne_a2 hb1_ne_p2' hne12 ha1_ne_p2'
  have hrB₁ : Reach G S₀ SB₁ :=
    gadget_G4 huv ha2_info.1 ha1_info.1 p₁.adj_cc' hb1_info.1 hSu hSv
      (hSfullA a₂ (List.mem_cons_of_mem _ List.mem_cons_self) a₂ (comp_self ha2_info.1))
      (hSfullA a₁ List.mem_cons_self a₁ (comp_self ha1_info.1))
      (hSfullA a₁ List.mem_cons_self p₁.c' p₁.mem_c')
      (hSfullB b₁ List.mem_cons_self b₁ (comp_self hb1_info.1))
      ha2_ne_v.symm ha1_ne_v.symm hp1'_ne_v.symm hb1_ne_a2 hb1_ne_a1 hb1_ne_p1' hne12.symm ha2_ne_p1'
  have hSA1_u : SA₁ u = false := by
    dsimp [SA₁]; rw [clearHoles_not_mem _ (by simp [huv_ne, hb1_ne_u.symm, G.ne_of_adj ha1_info.1, (comp_ne_r p₂.mem_c').symm]), hSu]
  have hSB1_u : SB₁ u = false := by
    dsimp [SB₁]; rw [clearHoles_not_mem _ (by simp [huv_ne, hb1_ne_u.symm, G.ne_of_adj ha2_info.1, (comp_ne_r p₁.mem_c').symm]), hSu]
  have hdisj_restA : ∀ a ∈ restA, ∀ z, comp G u a z = true →
      z ≠ v ∧ z ≠ b₁ ∧ z ≠ a₁ ∧ z ≠ a₂ ∧ z ≠ p₁.c' ∧ z ≠ p₂.c' := by
    intro a ha z hz
    have hzv : z ≠ v := fun h => (ha_ne_v a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))
      (comp_unique hT (hcs_restA a ha).1 huv hz (by rw [h]; exact comp_self huv))
    have hzb1 : z ≠ b₁ := fun h => comp_edge_disjoint hT huv z
      ⟨ha_Tu a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)) z hz, by rw [h]; exact hb_Tv b₁ List.mem_cons_self b₁ (comp_self hb1_info.1)⟩
    have hza1 : z ≠ a₁ := fun h => hndA1 (List.mem_cons_of_mem _ ((comp_unique hT (hcs_restA a ha).1 ha1_info.1 hz (by rw [h]; exact comp_self ha1_info.1)) ▸ ha))
    have hza2 : z ≠ a₂ := fun h => hndA2 ((comp_unique hT (hcs_restA a ha).1 ha2_info.1 hz (by rw [h]; exact comp_self ha2_info.1)) ▸ ha)
    have hzp1 : z ≠ p₁.c' := fun h => hndA1 (List.mem_cons_of_mem _ ((comp_unique hT (hcs_restA a ha).1 ha1_info.1 hz (by rw [h]; exact p₁.mem_c')) ▸ ha))
    have hzp2 : z ≠ p₂.c' := fun h => hndA2 ((comp_unique hT (hcs_restA a ha).1 ha2_info.1 hz (by rw [h]; exact p₂.mem_c')) ▸ ha)
    exact ⟨hzv, hzb1, hza1, hza2, hzp1, hzp2⟩
  have hSA1_restA : ∀ a ∈ restA, ∀ z, comp G u a z = true → SA₁ z = true := fun a ha z hz => by
    have ⟨h1, h2, h3, _, _, h6⟩ := hdisj_restA a ha z hz
    dsimp [SA₁]; rw [clearHoles_not_mem _ (by simp [h1, h2, h3, h6])]
    exact hSfullA a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)) z hz
  have hSB1_restA : ∀ a ∈ restA, ∀ z, comp G u a z = true → SB₁ z = true := fun a ha z hz => by
    have ⟨h1, h2, _, h4, h5, _⟩ := hdisj_restA a ha z hz
    dsimp [SB₁]; rw [clearHoles_not_mem _ (by simp [h1, h2, h4, h5])]
    exact hSfullA a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)) z hz
  obtain ⟨SA₂, SB₂, restAA, restAB, hrAA, hrAB, hOutA, hInAA, hInAB, hValAA, hValAB, hMAA, hMAB, hSumA⟩ :=
    pairEven_two_runs hT u restA hnd_restA hevenA (fun a ha => (hcs_restA a ha).1)
      (ihPairedList hT ih hcs_restA) SA₁ SB₁ hSA1_u hSB1_u hSA1_restA hSB1_restA
  have hTv_out_restA : ∀ z, comp G u v z = true → inComps G u restA z = false := by
    intro z hz; rw [Bool.eq_false_iff]; intro hin
    obtain ⟨a, ha, hza⟩ := (inComps_iff G u restA z).mp hin
    exact comp_edge_disjoint hT huv z ⟨ha_Tu a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)) z hza, hz⟩
  have hSA2_v : SA₂ v = false := by
    rw [(hOutA v (hTv_out_restA v (comp_self huv))).1]; dsimp [SA₁]; rw [clearHoles_mem _ (by simp)]
  have hSB2_v : SB₂ v = false := by
    rw [(hOutA v (hTv_out_restA v (comp_self huv))).2]; dsimp [SB₁]; rw [clearHoles_mem _ (by simp)]
  have hdisj_restB : ∀ b ∈ restB, ∀ z, comp G v b z = true →
      inComps G u restA z = false ∧ z ≠ v ∧ z ≠ b₁ ∧ z ≠ a₁ ∧ z ≠ a₂ ∧ z ≠ p₁.c' ∧ z ≠ p₂.c' := by
    intro b hb z hz
    have hztv := hb_Tv b (List.mem_cons_of_mem _ hb) z hz
    have hnb1 : z ≠ b₁ := fun h => hndB1 ((comp_unique hT (hcs_restB b hb).1 hb1_info.1 hz (by rw [h]; exact comp_self hb1_info.1)) ▸ hb)
    have hna1 : z ≠ a₁ := fun h => comp_edge_disjoint hT huv z ⟨by rw [h]; exact ha_Tu a₁ List.mem_cons_self a₁ (comp_self ha1_info.1), hztv⟩
    have hna2 : z ≠ a₂ := fun h => comp_edge_disjoint hT huv z ⟨by rw [h]; exact ha_Tu a₂ (List.mem_cons_of_mem _ List.mem_cons_self) a₂ (comp_self ha2_info.1), hztv⟩
    have hnp1 : z ≠ p₁.c' := fun h => comp_edge_disjoint hT huv z ⟨by rw [h]; exact ha_Tu a₁ List.mem_cons_self p₁.c' p₁.mem_c', hztv⟩
    have hnp2 : z ≠ p₂.c' := fun h => comp_edge_disjoint hT huv z ⟨by rw [h]; exact ha_Tu a₂ (List.mem_cons_of_mem _ List.mem_cons_self) p₂.c' p₂.mem_c', hztv⟩
    exact ⟨hTv_out_restA z hztv, comp_ne_r hz, hnb1, hna1, hna2, hnp1, hnp2⟩
  have hSA2_restB : ∀ b ∈ restB, ∀ z, comp G v b z = true → SA₂ z = true := fun b hb z hz => by
    have ⟨hR, h1, h2, h3, _, _, h6⟩ := hdisj_restB b hb z hz
    rw [(hOutA z hR).1]; dsimp [SA₁]; rw [clearHoles_not_mem _ (by simp [h1, h2, h3, h6])]
    exact hSfullB b (List.mem_cons_of_mem _ hb) z hz
  have hSB2_restB : ∀ b ∈ restB, ∀ z, comp G v b z = true → SB₂ z = true := fun b hb z hz => by
    have ⟨hR, h1, h2, _, h4, h5, _⟩ := hdisj_restB b hb z hz
    rw [(hOutA z hR).2]; dsimp [SB₁]; rw [clearHoles_not_mem _ (by simp [h1, h2, h4, h5])]
    exact hSfullB b (List.mem_cons_of_mem _ hb) z hz
  obtain ⟨S_A, S_B, restBA, restBB, hrBA, hrBB, hOutB, hInBA, hInBB, hValBA, hValBB, hMBA, hMBB, hSumB⟩ :=
    pairEven_two_runs hT v restB hnd_restB hevenB (fun b hb => (hcs_restB b hb).1)
      (ihPairedList hT ih hcs_restB) SA₂ SB₂ hSA2_v hSB2_v hSA2_restB hSB2_restB
  have hTu_out_restB : ∀ z, comp G v u z = true → inComps G v restB z = false := by
    intro z hz; rw [Bool.eq_false_iff]; intro hin
    obtain ⟨b, hb, hzb⟩ := (inComps_iff G v restB z).mp hin
    exact comp_edge_disjoint hT huv z ⟨hz, hb_Tv b (List.mem_cons_of_mem _ hb) z hzb⟩
  let cA1 := mkCompAt hT ha1_info.1 p₁.ac
  let cA2 := mkCompAt hT ha2_info.1 p₂.ac'
  let cB1 := mkCompAt hT ha1_info.1 p₁.ac'
  let cB2 := mkCompAt hT ha2_info.1 p₂.ac
  let cB_p3 := mkCompP3 hT hb1_info.1
  have hdisj_a1 : ∀ z, comp G u a₁ z = true →
      inComps G u restA z = false ∧ inComps G v restB z = false ∧ z ≠ v ∧ z ≠ b₁ ∧ z ≠ a₂ ∧ z ≠ p₂.c' := by
    intro z hz
    have hR : inComps G u restA z = false := by
      rw [Bool.eq_false_iff]; intro hin
      obtain ⟨a, ha, hza⟩ := (inComps_iff G u restA z).mp hin
      exact hndA1 (List.mem_cons_of_mem _ ((comp_unique hT (hcs_restA a ha).1 ha1_info.1 hza hz) ▸ ha))
    have h2 : z ≠ a₂ := fun h => hne12 (comp_unique hT ha1_info.1 ha2_info.1 hz (by rw [h]; exact comp_self ha2_info.1))
    have h3 : z ≠ p₂.c' := fun h => hne12 (comp_unique hT ha1_info.1 ha2_info.1 hz (by rw [h]; exact p₂.mem_c'))
    have hztu := ha_Tu a₁ List.mem_cons_self z hz
    have h4 : z ≠ v := fun h => comp_edge_disjoint hT huv z ⟨hztu, by rw [h]; exact comp_self huv⟩
    have h5 : z ≠ b₁ := fun h => comp_edge_disjoint hT huv z ⟨hztu, by rw [h]; exact hb_Tv b₁ List.mem_cons_self b₁ (comp_self hb1_info.1)⟩
    exact ⟨hR, hTu_out_restB z hztu, h4, h5, h2, h3⟩
  have hdisj_a2 : ∀ z, comp G u a₂ z = true →
      inComps G u restA z = false ∧ inComps G v restB z = false ∧ z ≠ v ∧ z ≠ b₁ ∧ z ≠ a₁ ∧ z ≠ p₁.c' := by
    intro z hz
    have hR : inComps G u restA z = false := by
      rw [Bool.eq_false_iff]; intro hin
      obtain ⟨a, ha, hza⟩ := (inComps_iff G u restA z).mp hin
      exact hndA2 ((comp_unique hT (hcs_restA a ha).1 ha2_info.1 hza hz) ▸ ha)
    have h2 : z ≠ a₁ := fun h => hne12.symm (comp_unique hT ha2_info.1 ha1_info.1 hz (by rw [h]; exact comp_self ha1_info.1))
    have h3 : z ≠ p₁.c' := fun h => hne12.symm (comp_unique hT ha2_info.1 ha1_info.1 hz (by rw [h]; exact p₁.mem_c'))
    have hztu := ha_Tu a₂ (List.mem_cons_of_mem _ List.mem_cons_self) z hz
    have h4 : z ≠ v := fun h => comp_edge_disjoint hT huv z ⟨hztu, by rw [h]; exact comp_self huv⟩
    have h5 : z ≠ b₁ := fun h => comp_edge_disjoint hT huv z ⟨hztu, by rw [h]; exact hb_Tv b₁ List.mem_cons_self b₁ (comp_self hb1_info.1)⟩
    exact ⟨hR, hTu_out_restB z hztu, h4, h5, h2, h3⟩
  have hdisj_b1 : ∀ z, comp G v b₁ z = true →
      inComps G u restA z = false ∧ inComps G v restB z = false ∧ z ≠ v ∧ z ≠ a₁ ∧ z ≠ a₂ ∧ z ≠ p₁.c' ∧ z ≠ p₂.c' := by
    intro z hz
    have hR_B : inComps G v restB z = false := by
      rw [Bool.eq_false_iff]; intro hin
      obtain ⟨b, hb, hzb⟩ := (inComps_iff G v restB z).mp hin
      exact hndB1 ((comp_unique hT (hcs_restB b hb).1 hb1_info.1 hzb hz) ▸ hb)
    have hztv := hb_Tv b₁ List.mem_cons_self z hz
    have hna1 : z ≠ a₁ := fun h => comp_edge_disjoint hT huv z ⟨by rw [h]; exact ha_Tu a₁ List.mem_cons_self a₁ (comp_self ha1_info.1), hztv⟩
    have hna2 : z ≠ a₂ := fun h => comp_edge_disjoint hT huv z ⟨by rw [h]; exact ha_Tu a₂ (List.mem_cons_of_mem _ List.mem_cons_self) a₂ (comp_self ha2_info.1), hztv⟩
    have hnp1 : z ≠ p₁.c' := fun h => comp_edge_disjoint hT huv z ⟨by rw [h]; exact ha_Tu a₁ List.mem_cons_self p₁.c' p₁.mem_c', hztv⟩
    have hnp2 : z ≠ p₂.c' := fun h => comp_edge_disjoint hT huv z ⟨by rw [h]; exact ha_Tu a₂ (List.mem_cons_of_mem _ List.mem_cons_self) p₂.c' p₂.mem_c', hztv⟩
    exact ⟨hTv_out_restA z hztv, hR_B, comp_ne_r hz, hna1, hna2, hnp1, hnp2⟩
  refine ⟨S_A, S_B, cA1.1 :: cA2.1 :: restAA, cB1.1 :: cB2.1 :: restAB, cB_p3.1 :: restBA, cB_p3.1 :: restBB,
    hrA₁.trans (hrAA.trans hrBA), hrB₁.trans (hrAB.trans hrBB), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have huR_B : inComps G v restB u = false := hTu_out_restB u (comp_self (G.symm huv))
    rw [(hOutB u huR_B).1, (hOutA u (inComps_r_false G u restA)).1, hSA1_u]
  · have huR_B : inComps G v restB u = false := hTu_out_restB u (comp_self (G.symm huv))
    rw [(hOutB u huR_B).2, (hOutA u (inComps_r_false G u restA)).2, hSB1_u]
  · rw [(hOutB v (inComps_r_false G v restB)).1, hSA2_v]
  · rw [(hOutB v (inComps_r_false G v restB)).2, hSB2_v]
  · intro z hzv hzA hzB
    simp only [inComps_cons, Bool.or_eq_false_iff] at hzA hzB
    have hza1 : comp G u a₁ z = false := hzA.1
    have hza2 : comp G u a₂ z = false := hzA.2.1
    have hzrA : inComps G u restA z = false := hzA.2.2
    have hzb1_c : comp G v b₁ z = false := hzB.1
    have hzrB : inComps G v restB z = false := hzB.2
    have hna1 : z ≠ a₁ := fun h => by rw [h, comp_self ha1_info.1] at hza1; exact Bool.noConfusion hza1
    have hna2 : z ≠ a₂ := fun h => by rw [h, comp_self ha2_info.1] at hza2; exact Bool.noConfusion hza2
    have hnp1 : z ≠ p₁.c' := fun h => by rw [h, p₁.mem_c'] at hza1; exact Bool.noConfusion hza1
    have hnp2 : z ≠ p₂.c' := fun h => by rw [h, p₂.mem_c'] at hza2; exact Bool.noConfusion hza2
    have hnb1 : z ≠ b₁ := fun h => by rw [h, comp_self hb1_info.1] at hzb1_c; exact Bool.noConfusion hzb1_c
    rw [(hOutB z hzrB).1, (hOutB z hzrB).2, (hOutA z hzrA).1, (hOutA z hzrA).2]
    refine ⟨?_, ?_⟩
    · dsimp [SA₁]; rw [clearHoles_not_mem _ (by simp [hzv, hnb1, hna1, hnp2])]
    · dsimp [SB₁]; rw [clearHoles_not_mem _ (by simp [hzv, hnb1, hna2, hnp1])]
  · intro z; change (cA1.1.emb.inSet z || (cA2.1.emb.inSet z || inAnyComp restAA z)) = _
    rw [cA1.2.1, cA2.2.1, hInAA, inComps_cons, inComps_cons]
  · intro z; change (cB1.1.emb.inSet z || (cB2.1.emb.inSet z || inAnyComp restAB z)) = _
    rw [cB1.2.1, cB2.2.1, hInAB, inComps_cons, inComps_cons]
  · intro z; change (cB_p3.1.emb.inSet z || inAnyComp restBA z) = _
    rw [cB_p3.2.1, hInBA, inComps_cons]
  · intro z; change (cB_p3.1.emb.inSet z || inAnyComp restBB z) = _
    rw [cB_p3.2.1, hInBB, inComps_cons]
  · refine CompListValid_cons_comp hT ha1_info.1 cA1.2.1 ?_ ?_ hndA1 (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | hr; exact ha2_info.1; exact (hcs_restA a hr).1)
    · exact CompListValid_cons_comp hT ha2_info.1 cA2.2.1 hValAA hInAA hndA2 (fun a ha => (hcs_restA a ha).1)
    · intro z; change (cA2.1.emb.inSet z || inAnyComp restAA z) = _; rw [cA2.2.1, hInAA, inComps_cons]
  · refine CompListValid_cons_comp hT ha1_info.1 cB1.2.1 ?_ ?_ hndA1 (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | hr; exact ha2_info.1; exact (hcs_restA a hr).1)
    · exact CompListValid_cons_comp hT ha2_info.1 cB2.2.1 hValAB hInAB hndA2 (fun a ha => (hcs_restA a ha).1)
    · intro z; change (cB2.1.emb.inSet z || inAnyComp restAB z) = _; rw [cB2.2.1, hInAB, inComps_cons]
  · exact CompListValid_cons_comp hT hb1_info.1 cB_p3.2.1 hValBA hInBA hndB1 (fun b hb => (hcs_restB b hb).1)
  · exact CompListValid_cons_comp hT hb1_info.1 cB_p3.2.1 hValBB hInBB hndB1 (fun b hb => (hcs_restB b hb).1)
  · intro d hd a
    rcases List.mem_cons.mp hd with rfl | hd
    · apply cA1.2.2.1 S_A; intro z hz
      have ⟨hRA, hRB, hzv, hzb1, hza2, hzp2⟩ := hdisj_a1 z hz
      rw [(hOutB z hRB).1, (hOutA z hRA).1, p₁.ac_eq]; dsimp [SA₁]
      by_cases hza1 : z = a₁
      · subst hza1; simp [clearHoles_mem]
      · rw [clearHoles_not_mem _ (by simp [hzv, hzb1, hza1, hzp2]), hSfullA a₁ List.mem_cons_self z hz]; simp [hza1]
    · rcases List.mem_cons.mp hd with rfl | hd
      · apply cA2.2.2.1 S_A; intro z hz
        have ⟨hRA, hRB, hzv, hzb1, hza1, _⟩ := hdisj_a2 z hz
        rw [(hOutB z hRB).1, (hOutA z hRA).1, p₂.ac'_eq]; dsimp [SA₁]
        by_cases hzp2 : z = p₂.c'
        · subst hzp2; simp [clearHoles_mem]
        · rw [clearHoles_not_mem _ (by simp [hzv, hzb1, hza1, hzp2]), hSfullA a₂ (List.mem_cons_of_mem _ List.mem_cons_self) z hz]
          simp [hzp2]
      · have hmem : inComps G u restA (d.emb.toFun a) = true := by
          rw [← hInAA]; simp only [inAnyComp, List.any_eq_true]; exact ⟨d, hd, d.emb.inSet_toFun a⟩
        obtain ⟨a', ha', hza'⟩ := (inComps_iff G u restA _).mp hmem
        rw [(hOutB _ (hTu_out_restB _ (ha_Tu a' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha')) _ hza'))).1]
        exact hMAA d hd a
  · intro d hd a
    rcases List.mem_cons.mp hd with rfl | hd
    · apply cB1.2.2.1 S_B; intro z hz
      have ⟨hRA, hRB, hzv, hzb1, hza2, _⟩ := hdisj_a1 z hz
      rw [(hOutB z hRB).2, (hOutA z hRA).2, p₁.ac'_eq]; dsimp [SB₁]
      by_cases hzp1 : z = p₁.c'
      · subst hzp1; simp [clearHoles_mem]
      · rw [clearHoles_not_mem _ (by simp [hzv, hzb1, hza2, hzp1]), hSfullA a₁ List.mem_cons_self z hz]
        simp [hzp1]
    · rcases List.mem_cons.mp hd with rfl | hd
      · apply cB2.2.2.1 S_B; intro z hz
        have ⟨hRA, hRB, hzv, hzb1, hza1, hzp1⟩ := hdisj_a2 z hz
        rw [(hOutB z hRB).2, (hOutA z hRA).2, p₂.ac_eq]; dsimp [SB₁]
        by_cases hza2 : z = a₂
        · subst hza2; simp [clearHoles_mem]
        · rw [clearHoles_not_mem _ (by simp [hzv, hzb1, hza2, hzp1]), hSfullA a₂ (List.mem_cons_of_mem _ List.mem_cons_self) z hz]
          simp [hza2]
      · have hmem : inComps G u restA (d.emb.toFun a) = true := by
          rw [← hInAB]; simp only [inAnyComp, List.any_eq_true]; exact ⟨d, hd, d.emb.inSet_toFun a⟩
        obtain ⟨a', ha', hza'⟩ := (inComps_iff G u restA _).mp hmem
        rw [(hOutB _ (hTu_out_restB _ (ha_Tu a' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha')) _ hza'))).2]
        exact hMAB d hd a
  · intro d hd a
    rcases List.mem_cons.mp hd with rfl | hd
    · apply cB_p3.2.2.1 S_A; intro z hz
      have ⟨hRA, hRB, hzv, hza1, _, _, hzp2⟩ := hdisj_b1 z hz
      rw [(hOutB z hRB).1, (hOutA z hRA).1]; dsimp [SA₁]
      by_cases hzb1 : z = b₁
      · subst hzb1; simp [clearHoles_mem]
      · rw [clearHoles_not_mem _ (by simp [hzv, hzb1, hza1, hzp2]), hSfullB b₁ List.mem_cons_self z hz]; simp [hzb1]
    · exact hMBA d hd a
  · intro d hd a
    rcases List.mem_cons.mp hd with rfl | hd
    · apply cB_p3.2.2.1 S_B; intro z hz
      have ⟨hRA, hRB, hzv, _, hza2, hzp1, _⟩ := hdisj_b1 z hz
      rw [(hOutB z hRB).2, (hOutA z hRA).2]; dsimp [SB₁]
      by_cases hzb1 : z = b₁
      · subst hzb1; simp [clearHoles_mem]
      · rw [clearHoles_not_mem _ (by simp [hzv, hzb1, hza2, hzp1]), hSfullB b₁ List.mem_cons_self z hz]; simp [hzb1]
    · exact hMBB d hd a
  · have hP2_1 := p₁.sum_ge
    have hP2_2 := p₂.sum_ge
    have hc1_0 := le_Fs1_of_reach_indep p₁.reach0 p₁.indep0
    have hc1_1 := le_Fs1_of_reach_indep p₁.reach1 p₁.indep1
    have hc2_0 := le_Fs1_of_reach_indep p₂.reach0 p₂.indep0
    have hc2_1 := le_Fs1_of_reach_indep p₂.reach1 p₂.indep1
    rw [← cA1.2.2.2] at hc1_0; rw [← cB1.2.2.2] at hc1_1
    rw [← cB2.2.2.2] at hc2_0; rw [← cA2.2.2.2] at hc2_1
    have hP3_b1 : 2 * card cB_p3.1.target ≥ alpha (induceGraph G (comp G v b₁)) - 1 := by
      rw [cB_p3.2.2.2]; exact (ihClaimsComp hT ih hb1_info.1 hb1_info.2).P3 _
    simp only [List.map_cons, sumNat_cons] at hSumA hSumB ⊢
    omega

/-- Helper for Part 3 `(D3)` Case 1b: `t_v` odd and `G.deg u = 1` (`u` is a leaf at `v`). -/
private theorem prove_D3_case1b {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    {u v : Fin n} (huv : G.adj u v) (hu_deg1 : G.deg u = 1)
    (htv_odd : (nontrivNeighborsEdge G v u).length % 2 = 1)
    (hP3 : 2 * Fs1 G v ≥ alpha G - 1)
    (hiffL : ∀ l, l ∈ leafNeighbors G v ↔ l ∈ u :: leafNeighborsEdge G v u)
    (hiffB : ∀ b, b ∈ nontrivNeighbors G v ↔ b ∈ nontrivNeighborsEdge G v u)
    (hlenL : (leafNeighbors G v).length = 1 + (leafNeighborsEdge G v u).length)
    (hsumB : sumNat ((nontrivNeighbors G v).map (fun b => alpha (induceGraph G (comp G v b)))) =
      sumNat ((nontrivNeighborsEdge G v u).map (fun b => alpha (induceGraph G (comp G v b))))) :
    Fs1 G v + Fs2 G u v ≥ alpha G := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  let lu := leafNeighborsEdge G u v
  let lv := leafNeighborsEdge G v u
  let Au := nontrivNeighborsEdge G u v
  let Bv := nontrivNeighborsEdge G v u
  have hBv_cs : ∀ b ∈ Bv, G.adj v b ∧ 2 ≤ G.deg b := fun b hb =>
    ⟨(mem_nontrivNeighborsEdge.mp hb).1, (mem_nontrivNeighborsEdge.mp hb).2.1⟩
  have hu_not_lv : u ∉ lv := fun h => (mem_leafNeighborsEdge.mp h).2.2 rfl
  let Sv₀ := initCfg (singleton v)
  have hSv0_v : Sv₀ v = false := initCfg_eq_false (by simp [singleton])
  have hSv0_u : Sv₀ u = true := initCfg_eq_true (singleton_ne huv_ne)
  have hSv0_Bv : ∀ b ∈ Bv, ∀ x, comp G v b x = true → Sv₀ x = true := fun b hb x hx =>
    initCfg_eq_true (singleton_ne (comp_ne_r hx))
  have hSv0_lv : ∀ l ∈ lv, Sv₀ l = true := fun l hl =>
    initCfg_eq_true (singleton_ne (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm)
  let Sp₀ := initCfg (pair u v)
  have hSp0_u : Sp₀ u = false := initCfg_eq_false (pair_left u v)
  have hSp0_v : Sp₀ v = false := initCfg_eq_false (pair_right u v)
  have hSp0_Bv : ∀ b ∈ Bv, ∀ x, comp G v b x = true → Sp₀ x = true := fun b hb x hx => by
    have hb_info := mem_nontrivNeighborsEdge.mp hb
    exact initCfg_eq_true (pair_ne (fun h => hb_info.2.2 (comp_unique hT hb_info.1 (G.symm huv) hx (by rw [h]; exact comp_self (G.symm huv)))) (comp_ne_r hx))
  have hSp0_lv : ∀ l ∈ lv, Sp₀ l = true := fun l hl =>
    initCfg_eq_true (pair_ne (mem_leafNeighborsEdge.mp hl).2.2 (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm)
  have hu_outB : inComps G v Bv u = false := by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨b, hb, hub⟩ := (inComps_iff G v Bv u).mp hin
    exact (mem_nontrivNeighborsEdge.mp hb).2.2 (comp_unique hT (hBv_cs b hb).1 (G.symm huv) hub (comp_self (G.symm huv)))
  have hlv_outB : ∀ l ∈ lv, inComps G v Bv l = false := by
    intro l hl; rw [Bool.eq_false_iff]; intro hin
    obtain ⟨b, hb, hlb⟩ := (inComps_iff G v Bv l).mp hin
    have hl_info := mem_leafNeighborsEdge.mp hl
    have hle := comp_unique_neighbor hT (hBv_cs b hb).1 hlb hl_info.1
    subst hle; have := (hBv_cs l hb).2; have := hl_info.2.1; omega
  have halpha_v := alpha_eq_at_vertex_of_leaves hT v (by omega)
  have hAu_nil : Au = [] := by
    cases h : Au with
    | nil => rfl
    | cons a _ =>
      exfalso; obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff u).mp hu_deg1
      have ha := mem_nontrivNeighborsEdge.mp (h ▸ List.mem_cons_self)
      exact ha.2.2 ((huniq a ha.1).trans (huniq v huv).symm)
  have hlu_nil : lu = [] := by
    cases h : lu with
    | nil => rfl
    | cons l _ =>
      exfalso; obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff u).mp hu_deg1
      have hl := mem_leafNeighborsEdge.mp (h ▸ List.mem_cons_self)
      exact hl.2.2 ((huniq l hl.1).trans (huniq v huv).symm)
  have hIA_nil : ∀ x, inAnyComp ([] : List (CompData G)) x = inComps G u Au x := fun x => by
    rw [hAu_nil]; rfl
  by_cases htv_3 : 3 ≤ Bv.length
  · -- `t_v ≥ 3` odd: apply G7 on `Bv` from `Sp₀`
    obtain ⟨b₁, b₂, b₃, restB, hBv_eq⟩ := exists_three_of_len_ge_three htv_3
    have hndBv : (b₁ :: b₂ :: b₃ :: restB).Nodup := by rw [← hBv_eq]; exact nodup_nontrivNeighborsEdge G v u
    have hrestB_even : restB.length % 2 = 0 := by
      have : Bv.length = restB.length + 3 := by rw [hBv_eq]; simp
      dsimp only [Bv] at htv_odd this; omega
    have hBv_cs' : ∀ b ∈ b₁ :: b₂ :: b₃ :: restB, G.adj v b ∧ 2 ≤ G.deg b :=
      fun b hb => hBv_cs b (hBv_eq ▸ hb)
    obtain ⟨SA, SB, cvA, cvB, hrA, hrB, hOut, hInA, hInB,
      hValA, hValB, hMA, hMB, hSum⟩ :=
      apply_G7_even_tail hT ih v hndBv hrestB_even hBv_cs' Sp₀ hSp0_v
        (fun b hb x hx => hSp0_Bv b (hBv_eq ▸ hb) x hx)
    have hInA' : ∀ x, inAnyComp cvA x = inComps G v Bv x := fun x => by rw [hInA x, hBv_eq]
    have hInB' : ∀ x, inAnyComp cvB x = inComps G v Bv x := fun x => by rw [hInB x, hBv_eq]
    have hA := edge_combine_bound hT huv hrA [] cvA CompListValid.nil hValA hIA_nil hInA'
      (fun _ h => by simp at h) hMA
      (by rw [(hOut u (hBv_eq ▸ hu_outB)).1, hSp0_u])
      (by rw [(hOut v (inComps_r_false G v _)).1, hSp0_v])
      (fun l hl => by dsimp only [lu] at hlu_nil; rw [hlu_nil] at hl; simp at hl)
      (fun l hl => by rw [(hOut l (hBv_eq ▸ hlv_outB l hl)).1, hSp0_lv l hl])
    have hB := edge_combine_bound hT huv hrB [] cvB CompListValid.nil hValB hIA_nil hInB'
      (fun _ h => by simp at h) hMB
      (by rw [(hOut u (hBv_eq ▸ hu_outB)).2, hSp0_u])
      (by rw [(hOut v (inComps_r_false G v _)).2, hSp0_v])
      (fun l hl => by dsimp only [lu] at hlu_nil; rw [hlu_nil] at hl; simp at hl)
      (fun l hl => by rw [(hOut l (hBv_eq ▸ hlv_outB l hl)).2, hSp0_lv l hl])
    rw [sumNat_map_add_one] at hSum
    have hBv_sum : sumNat (Bv.map (fun b => alpha (induceGraph G (comp G v b)))) =
        alpha (induceGraph G (comp G v b₁)) + alpha (induceGraph G (comp G v b₂)) +
        alpha (induceGraph G (comp G v b₃)) +
        sumNat (restB.map (fun b => alpha (induceGraph G (comp G v b)))) := by
      rw [hBv_eq]; simp only [List.map_cons, sumNat_cons]; omega
    simp only [List.map_nil, sumNat_nil, Nat.add_zero] at hA hB
    change _ ≤ Fs2 G u v at hA hB
    dsimp only [lv, Bv] at hA hB hSum hBv_sum hlenL hsumB halpha_v hP3 ⊢
    omega
  · -- `t_v = 1` (`Bv = [b₁]`)
    have htv_1 : Bv.length = 1 := by dsimp only [Bv] at htv_odd htv_3 ⊢; omega
    obtain ⟨b₁, hBv_sing⟩ := exists_eq_singleton_of_len_one htv_1
    have hb1_mem : b₁ ∈ Bv := hBv_sing ▸ List.mem_cons_self
    have hb1_info := hBv_cs b₁ hb1_mem
    have hb1_ne_u : b₁ ≠ u := (mem_nontrivNeighborsEdge.mp hb1_mem).2.2
    have hBv_sum : sumNat (Bv.map (fun b => alpha (induceGraph G (comp G v b)))) =
        alpha (induceGraph G (comp G v b₁)) := by
      rw [hBv_sing]; simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero]
    by_cases hlv_zero : lv.length = 0
    · have hlv_nil : lv = [] := List.eq_nil_of_length_eq_zero hlv_zero
      have hCr_v : nontrivNeighbors G v = [b₁] := by
        cases h : nontrivNeighbors G v with
        | nil => have := (hiffB b₁).mpr hb1_mem; rw [h] at this; simp at this
        | cons c cs =>
          have hc := (hiffB c).mp (h ▸ List.mem_cons_self)
          change c ∈ Bv at hc; rw [hBv_sing] at hc
          have hc_eq := List.mem_singleton.mp hc; subst hc_eq
          cases cs with
          | nil => rfl
          | cons c₂ _ =>
            have hc2 := (hiffB c₂).mp (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            change c₂ ∈ Bv at hc2; rw [hBv_sing] at hc2
            have hc2_eq := List.mem_singleton.mp hc2; subst hc2_eq
            exfalso; have hnd := nodup_nontrivNeighbors G v; rw [h] at hnd
            exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
      let lx := leafNeighborsEdge G b₁ v
      let Dk := nontrivNeighborsEdge G b₁ v
      have hDk_cs : ∀ d ∈ Dk, G.adj b₁ d ∧ 2 ≤ G.deg d := fun d hd =>
        ⟨(mem_nontrivNeighborsEdge.mp hd).1, (mem_nontrivNeighborsEdge.mp hd).2.1⟩
      have hb1_pos := leafNeighborsEdge_add_nontriv_pos (G.symm hb1_info.1) hb1_info.2
      have halpha_B1 := alpha_Tu_le hT (G.symm hb1_info.1)
      have hSp0_b1 : Sp₀ b₁ = true := hSp0_Bv b₁ hb1_mem b₁ (comp_self hb1_info.1)
      have hSp0_lx : ∀ x ∈ lx, Sp₀ x = true := fun x hx =>
        hSp0_Bv b₁ hb1_mem x (comp_walkOn_mem (comp_self hb1_info.1) (.cons (by simp [(G.ne_of_adj hb1_info.1).symm])
          (mem_leafNeighborsEdge.mp hx).1 (.nil (by simp [(mem_leafNeighborsEdge.mp hx).2.2]))))
      have hSp0_Dk : ∀ d ∈ Dk, ∀ x, comp G b₁ d x = true → Sp₀ x = true := fun d hd x hx =>
        hSp0_Bv b₁ hb1_mem x (comp_sub_edge hT (G.symm hb1_info.1) (hDk_cs d hd).1 (mem_nontrivNeighborsEdge.mp hd).2.2 hx)
      have hu_outDk : inComps G b₁ Dk u = false := by
        rw [Bool.eq_false_iff]; intro hin
        obtain ⟨d, hd, hud⟩ := (inComps_iff G b₁ Dk u).mp hin
        have hu_b1 : comp G v b₁ u = true :=
          comp_sub_edge hT (G.symm hb1_info.1) (hDk_cs d hd).1 (mem_nontrivNeighborsEdge.mp hd).2.2 hud
        exact comp_edge_disjoint hT huv u ⟨comp_self (G.symm huv), comp_sub_edge hT (G.symm huv) hb1_info.1 hb1_ne_u hu_b1⟩
      have hv_outDk : inComps G b₁ Dk v = false := by
        rw [Bool.eq_false_iff]; intro hin
        obtain ⟨d, hd, hvd⟩ := (inComps_iff G b₁ Dk v).mp hin
        exact (mem_nontrivNeighborsEdge.mp hd).2.2 (comp_unique hT (hDk_cs d hd).1 (G.symm hb1_info.1) hvd (comp_self (G.symm hb1_info.1)))
      have hlx_outDk : ∀ x ∈ lx, inComps G b₁ Dk x = false := by
        intro x hx; rw [Bool.eq_false_iff]; intro hin
        obtain ⟨d, hd, hxd⟩ := (inComps_iff G b₁ Dk x).mp hin
        have hx_deg1 := (mem_leafNeighborsEdge.mp hx).2.1
        have heq := comp_unique_neighbor hT (hDk_cs d hd).1 hxd (mem_leafNeighborsEdge.mp hx).1
        subst heq; have := (hDk_cs x hd).2; omega
      have hv_not_lx : v ∉ lx := fun h => (mem_leafNeighborsEdge.mp h).2.2 rfl
      by_cases ht1_zero : Dk.length = 0
      · have hDk_nil : Dk = [] := List.eq_nil_of_length_eq_zero ht1_zero
        have hs1_pos : 1 ≤ lx.length := by dsimp only [lx, Dk] at ht1_zero hb1_pos ⊢; omega
        have hlx_ne : lx ≠ [] := by intro h; rw [h] at hs1_pos; simp at hs1_pos
        obtain ⟨x₁, lx', hlx_eq⟩ := List.exists_cons_of_ne_nil hlx_ne
        have hx1_mem : x₁ ∈ lx := hlx_eq ▸ List.mem_cons_self
        have hx1_info := mem_leafNeighborsEdge.mp hx1_mem
        let Sp₁ := moveCfg Sp₀ x₁ b₁ v
        have hr1 : Reach G Sp₀ Sp₁ :=
          (Reach.refl Sp₀).move x₁ b₁ v (G.symm hx1_info.1) (G.symm hb1_info.1)
            (hSp0_lx x₁ hx1_mem) hSp0_b1 hSp0_v
        have hSp1_u : Sp₁ u = false := by
          have hx1_ne_u : x₁ ≠ u := fun h => by
            have h1 : comp G v b₁ x₁ = true := comp_walkOn_mem (comp_self hb1_info.1)
              (.cons (by simp [(G.ne_of_adj hb1_info.1).symm]) hx1_info.1 (.nil (by simp [hx1_info.2.2])))
            rw [h] at h1; exact comp_edge_disjoint hT huv u ⟨comp_self (G.symm huv), comp_sub_edge hT (G.symm huv) hb1_info.1 hb1_ne_u h1⟩
          dsimp [Sp₁]; rw [moveCfg_other Sp₀ hx1_ne_u.symm hb1_ne_u.symm huv_ne, hSp0_u]
        have hSp1_b1 : Sp₁ b₁ = false := moveCfg_y Sp₀ (G.ne_of_adj hx1_info.1).symm
        have hnd_lx' : lx'.Nodup := (List.nodup_cons.mp (by rw [← hlx_eq]; exact nodup_leafNeighborsEdge G b₁ v)).2
        have hx1_not_lx' : x₁ ∉ lx' := (List.nodup_cons.mp (by rw [← hlx_eq]; exact nodup_leafNeighborsEdge G b₁ v)).1
        have hv_not_lx' : v ∉ lx' := fun h => hv_not_lx (hlx_eq ▸ List.mem_cons_of_mem _ h)
        have hpegs : ∀ p ∈ v :: lx', inAnyComp (([] : List (CompData G)) ++ []) p = false ∧ Sp₁ p = true := by
          intro p hp; refine ⟨by simp [inAnyComp], ?_⟩
          rcases List.mem_cons.mp hp with rfl | hpx
          · exact moveCfg_z Sp₀ hx1_info.2.2 (G.ne_of_adj hb1_info.1).symm
          · have hp_lx : p ∈ lx := hlx_eq ▸ List.mem_cons_of_mem _ hpx
            have hpx1 : p ≠ x₁ := fun h => hx1_not_lx' (h ▸ hpx)
            have hpb1 : p ≠ b₁ := (G.ne_of_adj (mem_leafNeighborsEdge.mp hp_lx).1).symm
            have hpv : p ≠ v := (mem_leafNeighborsEdge.mp hp_lx).2.2
            dsimp [Sp₁]; rw [moveCfg_other Sp₀ hpx1 hpb1 hpv, hSp0_lx p hp_lx]
        have hle := deg2_combine_bound hT huv hb1_info.1 hlv_nil hBv_sing hr1 [] []
          CompListValid.nil CompListValid.nil hIA_nil (fun _ => by dsimp only [Dk] at hDk_nil; rw [hDk_nil]; rfl)
          (fun _ h => by simp at h) (fun _ h => by simp at h) hSp1_u hSp1_b1
          (v :: lx') (List.nodup_cons.mpr ⟨hv_not_lx', hnd_lx'⟩) hpegs
        simp only [List.length_cons, List.map_nil, sumNat_nil, Nat.add_zero] at hle
        have hlx_len : lx.length = lx'.length + 1 := by rw [hlx_eq]; simp
        dsimp only [Dk] at hDk_nil; rw [hDk_nil] at halpha_B1
        simp only [List.map_nil, sumNat_nil, Nat.add_zero] at halpha_B1
        change _ ≤ Fs2 G u v at hle
        dsimp only [lx, lv, Bv] at halpha_B1 hle hlx_len hlv_zero hlenL hsumB hBv_sum halpha_v hP3 ⊢
        by_cases h0 : (leafNeighborsEdge G b₁ v).length = 0 <;>
          simp only [h0, ↓reduceIte] at halpha_B1 <;> omega
      · by_cases ht1_even : Dk.length % 2 = 0
        · have ht1_2 : 2 ≤ Dk.length := by dsimp only [Dk] at ht1_zero ht1_even ⊢; omega
          obtain ⟨d₁, d₂, restD, hDk_eq⟩ := exists_two_of_len_ge_two ht1_2
          have hndDk : (d₁ :: d₂ :: restD).Nodup := by rw [← hDk_eq]; exact nodup_nontrivNeighborsEdge G b₁ v
          have hrestD_even : restD.length % 2 = 0 := by
            have : Dk.length = restD.length + 2 := by rw [hDk_eq]; simp
            dsimp only [Dk] at ht1_even this; omega
          have hDk_cs' : ∀ d ∈ d₁ :: d₂ :: restD, G.adj b₁ d ∧ 2 ≤ G.deg d :=
            fun d hd => hDk_cs d (hDk_eq ▸ hd)
          obtain ⟨SA, SB, cDA, cDB, hrA, hrB, hSAb1, hSBb1, hOut, hInA, hInB,
            hValA, hValB, hMA, hMB, hSum⟩ :=
            apply_G2_even_tail hT ih hb1_info.1 hndDk hrestD_even hDk_cs'
              Sp₀ hSp0_v hSp0_b1 (fun d hd x hx => hSp0_Dk d (hDk_eq ▸ hd) x hx)
          have hInA' : ∀ x, inAnyComp cDA x = inComps G b₁ Dk x := fun x => by rw [hInA x, hDk_eq]
          have hInB' : ∀ x, inAnyComp cDB x = inComps G b₁ Dk x := fun x => by rw [hInB x, hDk_eq]
          have hRun : ∀ (S : Fin n → Bool) (cD : List (CompData G)),
              Reach G Sp₀ S →
              (∀ x, x ≠ b₁ → inComps G b₁ Dk x = false → S x = Sp₀ x) →
              (∀ x, inAnyComp cD x = inComps G b₁ Dk x) →
              CompListValid cD →
              (∀ d ∈ cD, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) →
              S b₁ = false →
              lx.length + sumNat (cD.map (fun d => card d.target)) ≤ Fs2 G u v := by
            intro S cD hrR hOR hIR hValR hMR hSb1
            have hle := deg2_combine_bound hT huv hb1_info.1 hlv_nil hBv_sing hrR [] cD
              CompListValid.nil hValR hIA_nil hIR (fun _ h => by simp at h) hMR
              (by rw [hOR u hb1_ne_u.symm hu_outDk, hSp0_u]) hSb1 lx (nodup_leafNeighborsEdge G b₁ v)
              (fun p hp => by
                have hp_ne : p ≠ b₁ := (G.ne_of_adj (mem_leafNeighborsEdge.mp hp).1).symm
                refine ⟨by rw [inAnyComp_append, hIA_nil, hIR, hAu_nil, inComps_nil, Bool.false_or]; exact hlx_outDk p hp, ?_⟩
                rw [hOR p hp_ne (hlx_outDk p hp), hSp0_lx p hp])
            simp only [List.map_nil, sumNat_nil, Nat.add_zero] at hle; exact hle
          have hA := hRun SA cDA hrA (fun x hx1 hx2 => (hOut x hx1 (hDk_eq ▸ hx2)).1) hInA' hValA hMA hSAb1
          have hB := hRun SB cDB hrB (fun x hx1 hx2 => (hOut x hx1 (hDk_eq ▸ hx2)).2) hInB' hValB hMB hSBb1
          rw [← hDk_eq, sumNat_map_add_one] at hSum
          change _ ≤ Fs2 G u v at hA hB
          dsimp only [lx, Dk, lv, Bv] at ht1_2 hA hB hSum halpha_B1 hlv_zero hlenL hsumB hBv_sum halpha_v hP3 ⊢
          by_cases h0 : (leafNeighborsEdge G b₁ v).length = 0 <;>
            simp only [h0, ↓reduceIte] at halpha_B1 <;> omega
        · have ht1_odd : Dk.length % 2 = 1 := by omega
          have hDk_ne : Dk ≠ [] := by intro h; rw [h] at ht1_zero; exact ht1_zero rfl
          obtain ⟨d₁, restD, hDk_eq⟩ := List.exists_cons_of_ne_nil hDk_ne
          have hd1_not_rest : d₁ ∉ restD := (List.nodup_cons.mp (by rw [← hDk_eq]; exact nodup_nontrivNeighborsEdge G b₁ v)).1
          have hndDk' : (d₁ :: restD).Nodup := by rw [← hDk_eq]; exact nodup_nontrivNeighborsEdge G b₁ v
          have hrestD_even : restD.length % 2 = 0 := by
            have : Dk.length = restD.length + 1 := by rw [hDk_eq]; simp
            dsimp only [Dk] at ht1_odd this; omega
          have hDk_cs' : ∀ d ∈ d₁ :: restD, G.adj b₁ d ∧ 2 ≤ G.deg d :=
            fun d hd => hDk_cs d (hDk_eq ▸ hd)
          by_cases h_big : 3 ≤ Dk.length ∨ 1 ≤ lx.length
          · obtain ⟨SA, SB, compsA, compsB, hrA, hrB, hSAv, hSBv, hSAb1, hSBb1, hOut, hInA, hInB,
              hValA, hValB, hMA, hMB, hSum⟩ :=
              apply_jump_even_tail hT ih hb1_info.1 hndDk' hrestD_even hDk_cs'
                Sp₀ hSp0_v hSp0_b1 (fun d hd x hx => hSp0_Dk d (hDk_eq ▸ hd) x hx)
            have hInA' : ∀ x, inAnyComp compsA x = inComps G b₁ Dk x := fun x => by rw [hInA x, hDk_eq]
            have hInB' : ∀ x, inAnyComp compsB x = inComps G b₁ Dk x := fun x => by rw [hInB x, hDk_eq]
            have hnd_pegs : (v :: lx).Nodup := List.nodup_cons.mpr ⟨hv_not_lx, nodup_leafNeighborsEdge G b₁ v⟩
            have hRun : ∀ (S : Fin n → Bool) (cD : List (CompData G)),
                Reach G Sp₀ S →
                (∀ x, x ≠ v → x ≠ b₁ → inComps G b₁ Dk x = false → S x = Sp₀ x) →
                (∀ x, inAnyComp cD x = inComps G b₁ Dk x) →
                CompListValid cD →
                (∀ d ∈ cD, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) →
                S v = true → S b₁ = false →
                (v :: lx).length + sumNat (cD.map (fun d => card d.target)) ≤ Fs2 G u v := by
              intro S cD hrR hOR hIR hValR hMR hSv hSb1
              have hle := deg2_combine_bound hT huv hb1_info.1 hlv_nil hBv_sing hrR [] cD
                CompListValid.nil hValR hIA_nil hIR (fun _ h => by simp at h) hMR
                (by rw [hOR u huv_ne hb1_ne_u.symm hu_outDk, hSp0_u]) hSb1 (v :: lx) hnd_pegs
                (fun p hp => by
                  rcases List.mem_cons.mp hp with rfl | hpx
                  · exact ⟨by rw [inAnyComp_append, hIA_nil, hIR, hAu_nil, inComps_nil, Bool.false_or]; exact hv_outDk, hSv⟩
                  · have hp_info := mem_leafNeighborsEdge.mp hpx
                    refine ⟨by rw [inAnyComp_append, hIA_nil, hIR, hAu_nil, inComps_nil, Bool.false_or]; exact hlx_outDk p hpx, ?_⟩
                    rw [hOR p hp_info.2.2 (G.ne_of_adj hp_info.1).symm (hlx_outDk p hpx), hSp0_lx p hpx])
              simp only [List.map_nil, sumNat_nil, Nat.add_zero] at hle; exact hle
            have hA := hRun SA compsA hrA (fun x hx1 hx2 hx3 => (hOut x hx1 hx2 (hDk_eq ▸ hx3)).1) hInA' hValA hMA hSAv hSAb1
            have hB := hRun SB compsB hrB (fun x hx1 hx2 hx3 => (hOut x hx1 hx2 (hDk_eq ▸ hx3)).2) hInB' hValB hMB hSBv hSBb1
            rw [sumNat_map_add_one] at hSum
            have hDk_len : Dk.length = restD.length + 1 := by rw [hDk_eq]; simp
            have hDk_sum : sumNat (Dk.map (fun d => alpha (induceGraph G (comp G b₁ d)))) =
                alpha (induceGraph G (comp G b₁ d₁)) + sumNat (restD.map (fun d => alpha (induceGraph G (comp G b₁ d)))) := by
              rw [hDk_eq, List.map_cons, sumNat_cons]
            simp only [List.length_cons] at hA hB
            change _ ≤ Fs2 G u v at hA hB
            dsimp only [lx, Dk, lv, Bv] at h_big hDk_len hA hB hSum hDk_sum halpha_B1 hlv_zero hlenL hsumB hBv_sum halpha_v hP3 ⊢
            by_cases h0 : (leafNeighborsEdge G b₁ v).length = 0 <;>
              simp only [h0, ↓reduceIte] at halpha_B1 <;> omega
          ·
              have ht1_1 : Dk.length = 1 := by dsimp only [Dk] at ht1_odd h_big ⊢; omega
              have hs1_zero : lx.length = 0 := by omega
              have hrestD_nil : restD = [] := by
                have : Dk.length = restD.length + 1 := by rw [hDk_eq]; simp
                dsimp only [Dk] at ht1_1 this; exact List.eq_nil_of_length_eq_zero (by omega)
              have hDk_sing : Dk = [d₁] := by rw [hDk_eq, hrestD_nil]
              have hlx_nil : lx = [] := List.eq_nil_of_length_eq_zero hs1_zero
              have hd1_info := hDk_cs' d₁ List.mem_cons_self
              have hd1_ne_v : d₁ ≠ v := (mem_nontrivNeighborsEdge.mp (hDk_sing ▸ List.mem_cons_self)).2.2
              have hd1_ne_u : d₁ ≠ u := fun h => by
                have := hu_outDk; rw [hDk_sing, inComps_cons, ← h, comp_self hd1_info.1] at this; simp at this
              have hDk_sum : sumNat (Dk.map (fun d => alpha (induceGraph G (comp G b₁ d)))) =
                  alpha (induceGraph G (comp G b₁ d₁)) := by
                rw [hDk_sing]; simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero]
              rw [hs1_zero] at halpha_B1; simp only [↓reduceIte, Nat.zero_add] at halpha_B1
              dsimp only [lv] at hlv_zero
              let Sp₁ := moveCfg Sp₀ d₁ b₁ v
              have hr_sp1 : Reach G Sp₀ Sp₁ :=
                (Reach.refl Sp₀).move d₁ b₁ v (G.symm hd1_info.1) (G.symm hb1_info.1)
                  (hSp0_Dk d₁ (hDk_sing ▸ List.mem_cons_self) d₁ (comp_self hd1_info.1)) hSp0_b1 hSp0_v
              have hSp1_u : Sp₁ u = false := by
                dsimp [Sp₁]; rw [moveCfg_other Sp₀ hd1_ne_u.symm hb1_ne_u.symm huv_ne, hSp0_u]
              have hSp1_v : Sp₁ v = true := moveCfg_z Sp₀ hd1_ne_v (G.ne_of_adj hb1_info.1).symm
              have hSp1_b1 : Sp₁ b₁ = false := moveCfg_y Sp₀ (G.ne_of_adj hd1_info.1).symm
              have hSp1_d1 : Sp₁ d₁ = false := moveCfg_x Sp₀ _ _ _
              let LD := leafNeighborsEdge G d₁ b₁
              let ED := nontrivNeighborsEdge G d₁ b₁
              have hED_cs : ∀ e ∈ ED, G.adj d₁ e ∧ 2 ≤ G.deg e := fun e he =>
                ⟨(mem_nontrivNeighborsEdge.mp he).1, (mem_nontrivNeighborsEdge.mp he).2.1⟩
              have hd1_pos := leafNeighborsEdge_add_nontriv_pos (G.symm hd1_info.1) hd1_info.2
              have halpha_D1 := alpha_Tu_le hT (G.symm hd1_info.1)
              have hSp1_LD : ∀ x ∈ LD, Sp₁ x = true := fun x hx => by
                have hx_info := mem_leafNeighborsEdge.mp hx
                have hmem_D1 : comp G b₁ d₁ x = true := comp_walkOn_mem (comp_self hd1_info.1)
                  (.cons (by simp [(G.ne_of_adj hd1_info.1).symm]) hx_info.1 (.nil (by simp [hx_info.2.2])))
                have hxb1 : x ≠ b₁ := hx_info.2.2
                have hxd1 : x ≠ d₁ := (G.ne_of_adj hx_info.1).symm
                have hxv : x ≠ v := fun h => hd1_ne_v (comp_unique hT hd1_info.1 (G.symm hb1_info.1) hmem_D1 (by rw [h]; exact comp_self (G.symm hb1_info.1)))
                dsimp [Sp₁]; rw [moveCfg_other Sp₀ hxd1 hxb1 hxv]
                exact hSp0_Dk d₁ (hDk_sing ▸ List.mem_cons_self) x hmem_D1
              have hSp1_ED : ∀ e ∈ ED, ∀ x, comp G d₁ e x = true → Sp₁ x = true := fun e he x hx => by
                have he_info := mem_nontrivNeighborsEdge.mp he
                have hmem_D1 : comp G b₁ d₁ x = true := comp_sub_edge hT (G.symm hd1_info.1) he_info.1 he_info.2.2 hx
                have hxb1 : x ≠ b₁ := fun h => comp_ne_r hmem_D1 h
                have hxd1 : x ≠ d₁ := comp_ne_r hx
                have hxv : x ≠ v := fun h => hd1_ne_v (comp_unique hT hd1_info.1 (G.symm hb1_info.1) hmem_D1 (by rw [h]; exact comp_self (G.symm hb1_info.1)))
                dsimp [Sp₁]; rw [moveCfg_other Sp₀ hxd1 hxb1 hxv]
                exact hSp0_Dk d₁ (hDk_sing ▸ List.mem_cons_self) x hmem_D1
              have hv_out_ED : inComps G d₁ ED v = false := by
                rw [Bool.eq_false_iff]; intro hin
                obtain ⟨e, he, hve⟩ := (inComps_iff G d₁ ED v).mp hin
                have he_info := mem_nontrivNeighborsEdge.mp he
                have hv_D1 : comp G b₁ d₁ v = true := comp_sub_edge hT (G.symm hd1_info.1) he_info.1 he_info.2.2 hve
                exact hd1_ne_v (comp_unique hT hd1_info.1 (G.symm hb1_info.1) hv_D1 (comp_self (G.symm hb1_info.1)))
              have hLD_out_ED : ∀ x ∈ LD, inComps G d₁ ED x = false := by
                intro x hx; rw [Bool.eq_false_iff]; intro hin
                obtain ⟨e, he, hxe⟩ := (inComps_iff G d₁ ED x).mp hin
                have hx_deg1 := (mem_leafNeighborsEdge.mp hx).2.1
                have heq := comp_unique_neighbor hT (hED_cs e he).1 hxe (mem_leafNeighborsEdge.mp hx).1
                subst heq; have := (hED_cs x he).2; omega
              have hv_not_LD : v ∉ LD := fun h => by
                have h1 : comp G b₁ d₁ v = true := comp_walkOn_mem (comp_self hd1_info.1)
                  (.cons (by simp [(G.ne_of_adj hd1_info.1).symm]) (mem_leafNeighborsEdge.mp h).1 (.nil (by simp [(mem_leafNeighborsEdge.mp h).2.2])))
                exact hd1_ne_v (comp_unique hT hd1_info.1 (G.symm hb1_info.1) h1 (comp_self (G.symm hb1_info.1)))
              have hSr_ok_false : ∀ (S : Fin n → Bool), S u = false → ∀ l ∈ leafNeighbors G v, ¬(S v = true ∧ S l = true) := by
                intro S hSu l hl ⟨_, hSl⟩
                rcases List.mem_cons.mp ((hiffL l).mp hl) with rfl | hlv'
                · rw [hSu] at hSl; exact Bool.noConfusion hSl
                · dsimp only [lv] at hlv_nil; rw [hlv_nil] at hlv'; simp at hlv'
              have hnd_vLD : (v :: LD).Nodup := List.nodup_cons.mpr ⟨hv_not_LD, nodup_leafNeighborsEdge G d₁ b₁⟩
              by_cases hED_zero : ED.length = 0
              · have hED_nil : ED = [] := List.eq_nil_of_length_eq_zero hED_zero
                have hLD_pos : 1 ≤ LD.length := by dsimp only [LD, ED] at hED_zero hd1_pos ⊢; omega
                have hle := vertex_d1_combine_bound hT hb1_info.1 hd1_info.1 hCr_v hlx_nil hDk_sing
                  hr_sp1 [] CompListValid.nil (fun _ => by dsimp only [ED] at hED_nil; rw [hED_nil]; rfl)
                  (fun _ h => by simp at h) (Or.inl hSp1_b1) hSp1_d1 (hSr_ok_false Sp₁ hSp1_u)
                  (v :: LD) hnd_vLD (fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hpx
                    · exact ⟨by simp [inAnyComp], hSp1_v⟩
                    · exact ⟨by simp [inAnyComp], hSp1_LD p hpx⟩)
                simp only [List.length_cons, List.map_nil, sumNat_nil, Nat.add_zero] at hle
                dsimp only [ED] at hED_nil; rw [hED_nil] at halpha_D1
                simp only [List.map_nil, sumNat_nil, Nat.add_zero] at halpha_D1
                change _ ≤ Fs2 G u v at hle
                dsimp only [LD, Dk, lv, Bv] at hLD_pos hle halpha_D1 hlenL hsumB hBv_sum hDk_sum halpha_v halpha_B1 hlv_zero hP3 ⊢
                by_cases h0 : (leafNeighborsEdge G d₁ b₁).length = 0 <;>
                  simp only [h0, ↓reduceIte] at halpha_D1 <;> omega
              · by_cases hED_even : ED.length % 2 = 0
                · have hED2 : 2 ≤ ED.length := by dsimp only [ED] at hED_zero hED_even ⊢; omega
                  obtain ⟨SA, SB, cEA, cEB, hrA, hrB, hOut, hInA, hInB,
                    hValA, hValB, hMA, hMB, hSum⟩ :=
                    pairEven_sum_bound hT d₁ ED (nodup_nontrivNeighborsEdge G d₁ b₁) hED_even
                      (fun e he => (hED_cs e he).1) (ihPairedList hT ih hED_cs) Sp₁ hSp1_d1 hSp1_ED
                  have hRun : ∀ (S : Fin n → Bool) (cE : List (CompData G)),
                      Reach G Sp₁ S →
                      (∀ x, inComps G d₁ ED x = false → S x = Sp₁ x) →
                      (∀ x, inAnyComp cE x = inComps G d₁ ED x) →
                      CompListValid cE →
                      (∀ d ∈ cE, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) →
                      (1 + LD.length) + sumNat (cE.map (fun d => card d.target)) ≤ Fs2 G u v := by
                    intro S cE hrR hOR hIR hValR hMR
                    have hu_out_ED : inComps G d₁ ED u = false := by
                      rw [Bool.eq_false_iff]; intro hin
                      obtain ⟨e, he, hue⟩ := (inComps_iff G d₁ ED u).mp hin
                      have hu_D1 : comp G b₁ d₁ u = true := comp_sub_edge hT (G.symm hd1_info.1) (hED_cs e he).1 (mem_nontrivNeighborsEdge.mp he).2.2 hue
                      exact comp_edge_disjoint hT huv u ⟨comp_self (G.symm huv), comp_sub_edge hT (G.symm huv) hb1_info.1 hb1_ne_u (comp_sub_edge hT (G.symm hb1_info.1) hd1_info.1 hd1_ne_v hu_D1)⟩
                    have hb1_out_ED : inComps G d₁ ED b₁ = false := by
                      rw [Bool.eq_false_iff]; intro hin
                      obtain ⟨e, he, hb1e⟩ := (inComps_iff G d₁ ED b₁).mp hin
                      exact (mem_nontrivNeighborsEdge.mp he).2.2 (comp_unique hT (hED_cs e he).1 (G.symm hd1_info.1) hb1e (comp_self (G.symm hd1_info.1)))
                    have hle := vertex_d1_combine_bound hT hb1_info.1 hd1_info.1 hCr_v hlx_nil hDk_sing
                      (hr_sp1.trans hrR) cE hValR hIR hMR
                      (Or.inl (by rw [hOR b₁ hb1_out_ED, hSp1_b1]))
                      (by rw [hOR d₁ (inComps_r_false G d₁ ED), hSp1_d1])
                      (hSr_ok_false S (by rw [hOR u hu_out_ED, hSp1_u]))
                      (v :: LD) hnd_vLD
                      (fun p hp => by
                        rcases List.mem_cons.mp hp with hpv | hpx
                        · rw [hpv]; exact ⟨by rw [hIR, hv_out_ED], by rw [hOR v hv_out_ED, hSp1_v]⟩
                        · exact ⟨by rw [hIR, hLD_out_ED p hpx], by rw [hOR p (hLD_out_ED p hpx), hSp1_LD p hpx]⟩)
                    simp only [List.length_cons] at hle
                    change _ ≤ Fs2 G u v at hle
                    omega
                  have hA := hRun SA cEA hrA (fun x hx => (hOut x hx).1) hInA hValA hMA
                  have hB := hRun SB cEB hrB (fun x hx => (hOut x hx).2) hInB hValB hMB
                  rw [sumNat_map_add_one] at hSum
                  change _ ≤ Fs2 G u v at hA hB
                  dsimp only [LD, ED, Dk, lv, Bv] at hED2 hA hB hSum halpha_D1 hlenL hsumB hBv_sum hDk_sum halpha_v halpha_B1 hlv_zero hP3 ⊢
                  by_cases h0 : (leafNeighborsEdge G d₁ b₁).length = 0 <;>
                    simp only [h0, ↓reduceIte] at halpha_D1 <;> omega
                · by_cases hED_3 : 3 ≤ ED.length
                  · obtain ⟨e₁, e₂, e₃, restE, hED_eq⟩ := exists_three_of_len_ge_three hED_3
                    have hndED : (e₁ :: e₂ :: e₃ :: restE).Nodup := by rw [← hED_eq]; exact nodup_nontrivNeighborsEdge G d₁ b₁
                    have hrestE_even : restE.length % 2 = 0 := by
                      have : ED.length = restE.length + 3 := by rw [hED_eq]; simp
                      dsimp only [ED] at hED_even this; omega
                    have hED_cs' : ∀ e ∈ e₁ :: e₂ :: e₃ :: restE, G.adj d₁ e ∧ 2 ≤ G.deg e :=
                      fun e he => hED_cs e (hED_eq ▸ he)
                    obtain ⟨SA, SB, cEA, cEB, hrA, hrB, hOut, hInA, hInB,
                      hValA, hValB, hMA, hMB, hSum⟩ :=
                      apply_G7_even_tail hT ih d₁ hndED hrestE_even hED_cs' Sp₁ hSp1_d1
                        (fun e he x hx => hSp1_ED e (hED_eq ▸ he) x hx)
                    have hRun : ∀ (S : Fin n → Bool) (cE : List (CompData G)),
                        Reach G Sp₁ S →
                        (∀ x, inComps G d₁ ED x = false → S x = Sp₁ x) →
                        (∀ x, inAnyComp cE x = inComps G d₁ ED x) →
                        CompListValid cE →
                        (∀ d ∈ cE, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) →
                        (1 + LD.length) + sumNat (cE.map (fun d => card d.target)) ≤ Fs2 G u v := by
                      intro S cE hrR hOR hIR hValR hMR
                      have hu_out_ED : inComps G d₁ ED u = false := by
                        rw [Bool.eq_false_iff]; intro hin
                        obtain ⟨e, he, hue⟩ := (inComps_iff G d₁ ED u).mp hin
                        have hu_D1 : comp G b₁ d₁ u = true := comp_sub_edge hT (G.symm hd1_info.1) (hED_cs e he).1 (mem_nontrivNeighborsEdge.mp he).2.2 hue
                        exact comp_edge_disjoint hT huv u ⟨comp_self (G.symm huv), comp_sub_edge hT (G.symm huv) hb1_info.1 hb1_ne_u (comp_sub_edge hT (G.symm hb1_info.1) hd1_info.1 hd1_ne_v hu_D1)⟩
                      have hb1_out_ED : inComps G d₁ ED b₁ = false := by
                        rw [Bool.eq_false_iff]; intro hin
                        obtain ⟨e, he, hb1e⟩ := (inComps_iff G d₁ ED b₁).mp hin
                        exact (mem_nontrivNeighborsEdge.mp he).2.2 (comp_unique hT (hED_cs e he).1 (G.symm hd1_info.1) hb1e (comp_self (G.symm hd1_info.1)))
                      have hle := vertex_d1_combine_bound hT hb1_info.1 hd1_info.1 hCr_v hlx_nil hDk_sing
                        (hr_sp1.trans hrR) cE hValR hIR hMR
                        (Or.inl (by rw [hOR b₁ hb1_out_ED, hSp1_b1]))
                        (by rw [hOR d₁ (inComps_r_false G d₁ ED), hSp1_d1])
                        (hSr_ok_false S (by rw [hOR u hu_out_ED, hSp1_u]))
                        (v :: LD) hnd_vLD
                        (fun p hp => by
                          rcases List.mem_cons.mp hp with hpv | hpx
                          · rw [hpv]; exact ⟨by rw [hIR, hv_out_ED], by rw [hOR v hv_out_ED, hSp1_v]⟩
                          · exact ⟨by rw [hIR, hLD_out_ED p hpx], by rw [hOR p (hLD_out_ED p hpx), hSp1_LD p hpx]⟩)
                      simp only [List.length_cons] at hle
                      change _ ≤ Fs2 G u v at hle
                      omega
                    have hA := hRun SA cEA hrA (fun x hx => (hOut x (hED_eq ▸ hx)).1) (fun x => by rw [hInA x, hED_eq]) hValA hMA
                    have hB := hRun SB cEB hrB (fun x hx => (hOut x (hED_eq ▸ hx)).2) (fun x => by rw [hInB x, hED_eq]) hValB hMB
                    rw [sumNat_map_add_one] at hSum
                    have hED_sum : sumNat (ED.map (fun e => alpha (induceGraph G (comp G d₁ e)))) =
                        alpha (induceGraph G (comp G d₁ e₁)) + alpha (induceGraph G (comp G d₁ e₂)) +
                        alpha (induceGraph G (comp G d₁ e₃)) +
                        sumNat (restE.map (fun e => alpha (induceGraph G (comp G d₁ e)))) := by
                      rw [hED_eq]; simp only [List.map_cons, sumNat_cons]; omega
                    change _ ≤ Fs2 G u v at hA hB
                    dsimp only [LD, ED, Dk, lv, Bv] at hA hB hSum hED_sum halpha_D1 hlenL hsumB hBv_sum hDk_sum halpha_v halpha_B1 hlv_zero hP3 ⊢
                    by_cases h0 : (leafNeighborsEdge G d₁ b₁).length = 0 <;>
                      simp only [h0, ↓reduceIte] at halpha_D1 <;> omega
                  · have hED_1 : ED.length = 1 := by dsimp only [ED] at hED_zero hED_even hED_3 ⊢; omega
                    obtain ⟨e₁, hED_sing⟩ := exists_eq_singleton_of_len_one hED_1
                    have he1_mem : e₁ ∈ ED := hED_sing ▸ List.mem_cons_self
                    have he1_info := hED_cs e₁ he1_mem
                    have he1_ne_b1 : e₁ ≠ b₁ := (mem_nontrivNeighborsEdge.mp he1_mem).2.2
                    have hED_sum : sumNat (ED.map (fun e => alpha (induceGraph G (comp G d₁ e)))) =
                        alpha (induceGraph G (comp G d₁ e₁)) := by
                      rw [hED_sing]; simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero]
                    by_cases hLD_zero : LD.length = 0
                    · have hLD_nil : LD = [] := List.eq_nil_of_length_eq_zero hLD_zero
                      let m₁ := (vertsOf (comp G b₁ d₁)).length
                      let D₁ : SimpleGraph m₁ := induceGraph G (comp G b₁ d₁)
                      have hD1_T : IsTree D₁ := comp_isTree hT hd1_info.1
                      have hD1_lt : m₁ < n := by
                        have hb1_not : comp G b₁ d₁ b₁ = false := comp_r_false G b₁ d₁
                        have hb1_mem' : b₁ ∈ (List.finRange n).filter (fun x => !comp G b₁ d₁ x && true) := by
                          simp [List.mem_filter, List.mem_finRange, hb1_not]
                        have hs := countP_split (fun x => comp G b₁ d₁ x) (fun _ => true) (List.finRange n)
                        have hpos : 0 < (List.finRange n).countP (fun x => !comp G b₁ d₁ x && true) := by
                          rw [List.countP_eq_length_filter]; exact List.length_pos_of_mem hb1_mem'
                        have hm1_eq : m₁ = (List.finRange n).countP (fun x => comp G b₁ d₁ x) := by
                          simp [m₁, vertsOf, List.countP_eq_length_filter]
                        have hlen_n : n = (List.finRange n).length := (List.length_finRange).symm
                        have hall : (List.finRange n).countP (fun _ => true) = (List.finRange n).length := by simp
                        have hm2 : (List.finRange n).countP (fun x => comp G b₁ d₁ x && true) =
                            (List.finRange n).countP (fun x => comp G b₁ d₁ x) := countP_congr (fun _ _ => by simp)
                        omega
                      let eD := induceEmb G (comp G b₁ d₁)
                      let ad₁ : Fin m₁ := Classical.choose (exists_induceEmb_toFun G (comp_self hd1_info.1))
                      have had1_eq : eD.toFun ad₁ = d₁ := Classical.choose_spec (exists_induceEmb_toFun G (comp_self hd1_info.1))
                      have hLD1_zero : (leafNeighbors D₁ ad₁).length = 0 := by
                        cases hl : leafNeighbors D₁ ad₁ with
                        | nil => rfl
                        | cons l₀ _ =>
                          exfalso
                          have hl0_info := mem_leafNeighbors.mp (hl ▸ List.mem_cons_self)
                          have hgl_adj : G.adj d₁ (eD.toFun l₀) := by
                            have h1 : G.adj (eD.toFun ad₁) (eD.toFun l₀) := eD.map_adj.mp hl0_info.1
                            rw [had1_eq] at h1; exact h1
                          have hgl_ne_b1 : eD.toFun l₀ ≠ b₁ := fun h => by
                            have hm := induceEmb_toFun_mem G (comp G b₁ d₁) l₀
                            rw [h] at hm; exact absurd hm (by simp [comp_r_false G b₁ d₁])
                          have hgl_deg1 : G.deg (eD.toFun l₀) = 1 := by
                            by_cases hd2 : 2 ≤ G.deg (eD.toFun l₀)
                            · obtain ⟨w, hlw, hwd1⟩ := G.exists_adj_ne_of_two_le_deg (r := d₁) hd2
                              have hwb1 : w ≠ b₁ := fun h => by
                                have h1 : comp G b₁ d₁ (eD.toFun l₀) = true := induceEmb_toFun_mem G (comp G b₁ d₁) l₀
                                have h2 : G.adj b₁ (eD.toFun l₀) := by rw [h] at hlw; exact G.symm hlw
                                have heq := comp_unique_neighbor hT hd1_info.1 h1 h2
                                exact (D₁.ne_of_adj hl0_info.1).symm (eD.inj (by rw [had1_eq, heq]))
                              have hw_mem : comp G b₁ d₁ w = true := by
                                have h1 : comp G b₁ d₁ (eD.toFun l₀) = true := induceEmb_toFun_mem G (comp G b₁ d₁) l₀
                                exact comp_walkOn_mem h1 (.cons (decide_eq_true hgl_ne_b1) hlw (.nil (decide_eq_true hwb1)))
                              obtain ⟨aw, haw⟩ := exists_induceEmb_toFun G hw_mem
                              let aw' : Fin m₁ := aw
                              have haw_adj : D₁.adj l₀ aw' := eD.map_adj.mpr (by rw [haw]; exact hlw)
                              have haw_ne : aw' ≠ ad₁ := fun h => by
                                have h' : aw = ad₁ := h
                                exact hwd1 (by rw [← haw, h']; exact had1_eq)
                              obtain ⟨w', _, huniq⟩ := (D₁.deg_eq_one_iff l₀).mp hl0_info.2
                              exact False.elim (haw_ne ((huniq aw' haw_adj).trans (huniq ad₁ (D₁.symm hl0_info.1)).symm))
                            · have := deg_pos_of_adj (G.symm hgl_adj); omega
                          have hm : eD.toFun l₀ ∈ LD := mem_leafNeighborsEdge.mpr ⟨hgl_adj, hgl_deg1, hgl_ne_b1⟩
                          dsimp only [LD] at hLD_nil hm; rw [hLD_nil] at hm; simp at hm
                      have h2Fs1_D1 : 2 * Fs1 D₁ ad₁ ≥ alpha D₁ := by
                        by_cases hm4 : 4 ≤ m₁
                        · exact prove_P3_no_leaf hm4 hD1_T (fun k hk1 hk2 => ih k hk1 (by omega)) hLD1_zero
                        · have hm3 : 3 ≤ m₁ := by
                            obtain ⟨w, he1w, hwd1⟩ := G.exists_adj_ne_of_two_le_deg (r := d₁) he1_info.2
                            have hwe1 : w ≠ e₁ := (G.ne_of_adj he1w).symm
                            have hm_e1 : comp G b₁ d₁ e₁ = true := comp_sub_edge hT (G.symm hd1_info.1) he1_info.1 he1_ne_b1 (comp_self he1_info.1)
                            have hwb1 : w ≠ b₁ := fun h => by
                              have hbe1 : G.adj b₁ e₁ := G.symm (h ▸ he1w)
                              exact (G.ne_of_adj he1_info.1).symm (comp_unique_neighbor hT hd1_info.1 hm_e1 hbe1)
                            have hm_w : comp G b₁ d₁ w = true := comp_sub_edge hT (G.symm hd1_info.1) he1_info.1 he1_ne_b1
                              (comp_walkOn_mem (comp_self he1_info.1) (.cons (decide_eq_true (G.ne_of_adj he1_info.1).symm) he1w (.nil (decide_eq_true hwd1))))
                            obtain ⟨ae1, hae1⟩ := exists_induceEmb_toFun G hm_e1
                            obtain ⟨aw, haw⟩ := exists_induceEmb_toFun G hm_w
                            have hne_d1e1 : ad₁ ≠ ae1 := fun h => (G.ne_of_adj he1_info.1) (by rw [← had1_eq, ← hae1, h])
                            have hne_d1w : ad₁ ≠ aw := fun h => hwd1 (by rw [← had1_eq, ← haw, h])
                            have hne_e1w : ae1 ≠ aw := fun h => hwe1 (by rw [← hae1, ← haw, h])
                            have hnd3 : [ad₁, ae1, aw].Nodup := by simp [hne_d1e1, hne_d1w, hne_e1w]
                            have hcnt := countP_ge_length_of_subset (fun _ => true) [ad₁, ae1, aw] hnd3 (fun _ _ => rfl)
                            have hle := countP_le_length (fun (_ : Fin m₁) => true) (List.finRange m₁)
                            rw [List.length_finRange] at hle; simp only [List.length_cons, List.length_nil] at hcnt; omega
                          have hD1_eq3 : m₁ = 3 := by omega
                          have hP3_D1 := (ihClaimsComp hT ih hd1_info.1 hd1_info.2).P3 ad₁
                          have halpha_eq2 : alpha D₁ = 2 := by
                            dsimp only [LD] at hLD_zero
                            rw [hLD_zero] at halpha_D1; simp only [↓reduceIte, Nat.zero_add] at halpha_D1
                            let e_lt := (vertsOf (comp G d₁ e₁)).length
                            have he1_lt : e_lt < m₁ := by
                              have hsub : ∀ x, comp G d₁ e₁ x = true → comp G b₁ d₁ x = true := fun x hx =>
                                comp_sub_edge hT (G.symm hd1_info.1) he1_info.1 he1_ne_b1 hx
                              have hd1_not : comp G d₁ e₁ d₁ = false := comp_r_false G d₁ e₁
                              have hd1_mem : d₁ ∈ (List.finRange n).filter (fun x => !comp G d₁ e₁ x && comp G b₁ d₁ x) := by
                                simp [List.mem_filter, List.mem_finRange, hd1_not, comp_self hd1_info.1]
                              have hs := countP_split (fun x => comp G d₁ e₁ x) (comp G b₁ d₁) (List.finRange n)
                              have hpos : 0 < (List.finRange n).countP (fun x => !comp G d₁ e₁ x && comp G b₁ d₁ x) := by
                                rw [List.countP_eq_length_filter]; exact List.length_pos_of_mem hd1_mem
                              have hm2 : (List.finRange n).countP (fun x => comp G d₁ e₁ x && comp G b₁ d₁ x) =
                                  (List.finRange n).countP (comp G d₁ e₁) := countP_congr (fun x _ => by
                                cases h : comp G d₁ e₁ x <;> simp [h, hsub x])
                              change (vertsOf (comp G d₁ e₁)).length < (vertsOf (comp G b₁ d₁)).length
                              simpa [vertsOf, List.countP_eq_length_filter] using (by omega : (List.finRange n).countP (comp G d₁ e₁) < (List.finRange n).countP (comp G b₁ d₁))
                            have h2_le : 2 ≤ alpha D₁ := by
                              obtain ⟨w, he1w, hwd1⟩ := G.exists_adj_ne_of_two_le_deg (r := d₁) he1_info.2
                              have hwe1 : w ≠ e₁ := (G.ne_of_adj he1w).symm
                              have hm_w : comp G b₁ d₁ w = true := comp_sub_edge hT (G.symm hd1_info.1) he1_info.1 he1_ne_b1
                                (comp_walkOn_mem (comp_self he1_info.1) (.cons (decide_eq_true (G.ne_of_adj he1_info.1).symm) he1w (.nil (decide_eq_true hwd1))))
                              obtain ⟨aw, haw⟩ := exists_induceEmb_toFun G hm_w
                              have hne_dw : ad₁ ≠ aw := fun h => hwd1 (by rw [← had1_eq, ← haw, h])
                              have hno : ¬ D₁.adj ad₁ aw := fun hadj => by
                                have hgad : G.adj d₁ w := by
                                  have h1 := eD.map_adj.mp hadj
                                  rw [had1_eq, haw] at h1; exact h1
                                have hm_w_E1 : comp G d₁ e₁ w = true :=
                                  comp_walkOn_mem (comp_self he1_info.1) (.cons (decide_eq_true (G.ne_of_adj he1_info.1).symm) he1w (.nil (decide_eq_true hwd1)))
                                exact hwe1 (comp_unique_neighbor hT he1_info.1 hm_w_E1 hgad)
                              let I2 : Fin m₁ → Bool := pair ad₁ aw
                              have hI2 : IsIndep D₁ I2 := fun x y hxy ⟨hx, hy⟩ => by
                                simp only [I2, pair, decide_eq_true_eq] at hx hy
                                rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                                · exact D₁.loopless _ hxy
                                · exact hno hxy
                                · exact hno (D₁.symm hxy)
                                · exact D₁.loopless _ hxy
                              have hc2 : card I2 = 2 := by
                                have hsp := card_split (fun x => decide (x = ad₁)) I2
                                have h1 : (List.finRange m₁).countP (fun x => decide (x = ad₁) && I2 x) = 1 := by
                                  rw [← countP_singleton_eq_one ad₁]; exact countP_congr (fun x _ => by by_cases h : x = ad₁ <;> simp [I2, pair, h])
                                have h2 : (List.finRange m₁).countP (fun x => !decide (x = ad₁) && I2 x) = 1 := by
                                  rw [← countP_singleton_eq_one aw]; exact countP_congr (fun x _ => by by_cases h : x = aw <;> simp [I2, pair, h, hne_dw.symm])
                                omega
                              rw [← hc2]; exact le_alpha_of_indep hI2
                            have halpha_E1_le1 : alpha (induceGraph G (comp G d₁ e₁)) ≤ 1 := by
                              have hm_lt3 : e_lt ≤ 2 := by omega
                              have h_le2 : alpha (induceGraph G (comp G d₁ e₁)) ≤ e_lt :=
                                alpha_le_of_forall (fun I _ => by
                                  simpa [card, List.length_finRange] using countP_le_length I (List.finRange _))
                              by_cases hm2 : e_lt = 2
                              · have hE1_T := comp_isTree hT he1_info.1
                                obtain ⟨ae1, _⟩ := exists_induceEmb_toFun G (comp_self he1_info.1)
                                have hdeg := deg_pos_of_connected hE1_T.connected (by omega) ae1
                                obtain ⟨ay, hay⟩ := (induceGraph G (comp G d₁ e₁)).exists_adj_of_deg_pos hdeg
                                have hne_xy := (induceGraph G (comp G d₁ e₁)).ne_of_adj hay
                                refine alpha_le_of_forall ?_
                                intro I hI
                                have hno : ¬ (I ae1 = true ∧ I ay = true) := fun hp => hI ae1 ay hay hp
                                by_cases ha : I ae1 = true
                                · have hyf : I ay = false := by cases h : I ay; rfl; exact absurd ⟨ha, h⟩ hno
                                  calc card I = (List.finRange _).countP I := rfl
                                    _ ≤ (List.finRange _).countP (fun z => decide (z = ae1)) := countP_mono (fun z _ hz => by
                                      by_cases hzx : z = ae1
                                      · simp [hzx]
                                      · exfalso
                                        have hzy : z = ay := Fin.ext (by
                                          have h1 : z.val < 2 := by omega
                                          have h2 : ae1.val < 2 := by omega
                                          have h3 : ay.val < 2 := by omega
                                          have h4 : z.val ≠ ae1.val := fun hh => hzx (Fin.ext hh)
                                          have h5 : ae1.val ≠ ay.val := fun hh => hne_xy (Fin.ext hh)
                                          omega)
                                        rw [hzy, hyf] at hz; exact Bool.noConfusion hz)
                                    _ = 1 := countP_singleton_eq_one ae1
                                · have hxf : I ae1 = false := Bool.eq_false_iff.mpr ha
                                  calc card I = (List.finRange _).countP I := rfl
                                    _ ≤ (List.finRange _).countP (fun z => decide (z = ay)) := countP_mono (fun z _ hz => by
                                      by_cases hzy : z = ay
                                      · simp [hzy]
                                      · exfalso
                                        have hzx : z = ae1 := Fin.ext (by
                                          have h1 : z.val < 2 := by omega
                                          have h2 : ae1.val < 2 := by omega
                                          have h3 : ay.val < 2 := by omega
                                          have h4 : z.val ≠ ay.val := fun hh => hzy (Fin.ext hh)
                                          have h5 : ae1.val ≠ ay.val := fun hh => hne_xy (Fin.ext hh)
                                          omega)
                                        rw [hzx, hxf] at hz; exact Bool.noConfusion hz)
                                    _ = 1 := countP_singleton_eq_one ay
                              · exact Nat.le_trans h_le2 (by dsimp only [e_lt] at hm_lt3 hm2; omega)
                            dsimp only [ED] at hED_sum
                            rw [hED_sum] at halpha_D1
                            change alpha D₁ ≤ 1 + alpha (induceGraph G (comp G d₁ e₁)) at halpha_D1
                            omega
                          dsimp only [D₁, m₁] at hP3_D1 halpha_eq2 ⊢; omega
                      let cD1 := mkCompAt hT hd1_info.1 ad₁
                      have hcD1_in : ∀ x, inAnyComp [cD1.1] x = inComps G b₁ Dk x := fun x => by
                        change (cD1.1.emb.inSet x || false) = _; rw [Bool.or_false, cD1.2.1, hDk_sing, inComps_cons, inComps_nil, Bool.or_false]
                      have hVD1 : CompListValid [cD1.1] :=
                        CompListValid_cons_comp hT hd1_info.1 cD1.2.1 CompListValid.nil (cs := []) (fun _ => rfl) (by simp) (fun _ h => by simp at h)
                      have hMD1 : ∀ d ∈ [cD1.1], ∀ a : Fin d.m, Sp₁ (d.emb.toFun a) = !(d.hole a) := by
                        intro d hd a; rcases List.mem_singleton.mp hd with rfl
                        apply cD1.2.2.1 Sp₁; intro x hx
                        rw [had1_eq]
                        by_cases hxd1 : x = d₁
                        · subst hxd1; simp [hSp1_d1]
                        · have hxb1 : x ≠ b₁ := comp_ne_r hx
                          have hxv : x ≠ v := fun h => hd1_ne_v (comp_unique hT hd1_info.1 (G.symm hb1_info.1) hx (by rw [h]; exact comp_self (G.symm hb1_info.1)))
                          dsimp [Sp₁]; rw [moveCfg_other Sp₀ hxd1 hxb1 hxv, hSp0_Dk d₁ (hDk_sing ▸ List.mem_cons_self) x hx]; simp [hxd1]
                      have hle := deg2_combine_bound hT huv hb1_info.1 hlv_nil hBv_sing hr_sp1 [] [cD1.1]
                        CompListValid.nil hVD1 hIA_nil hcD1_in (fun _ h => by simp at h) hMD1 hSp1_u hSp1_b1
                        [v] (by simp) (fun p hp => by
                          rw [List.mem_singleton.mp hp]
                          refine ⟨?_, hSp1_v⟩
                          rw [inAnyComp_append, hIA_nil, hcD1_in, hAu_nil, inComps_nil, Bool.false_or]; exact hv_outDk)
                      simp only [List.length_singleton, List.map_nil, sumNat_nil, Nat.add_zero, List.map_cons, sumNat_cons] at hle
                      rw [cD1.2.2.2] at hle
                      change _ ≤ Fs2 G u v at hle
                      dsimp only [D₁, m₁, Dk, lv, Bv] at hle h2Fs1_D1 halpha_v halpha_B1 hsumB hlenL hBv_sum hDk_sum hlv_zero hP3 ⊢
                      omega
                    · have hLD_pos : 1 ≤ LD.length := by omega
                      have hLD_ne : LD ≠ [] := by intro h; rw [h] at hLD_pos; simp at hLD_pos
                      obtain ⟨x₁, LD', hLD_eq⟩ := List.exists_cons_of_ne_nil hLD_ne
                      have hx1_mem : x₁ ∈ LD := hLD_eq ▸ List.mem_cons_self
                      have hx1_info := mem_leafNeighborsEdge.mp hx1_mem
                      have hx1_not_LD' : x₁ ∉ LD' := (List.nodup_cons.mp (by rw [← hLD_eq]; exact nodup_leafNeighborsEdge G d₁ b₁)).1
                      have hnd_LD' : LD'.Nodup := (List.nodup_cons.mp (by rw [← hLD_eq]; exact nodup_leafNeighborsEdge G d₁ b₁)).2
                      let pE := ihPairedComp hT ih he1_info.1 he1_info.2
                      have hLD_B1 : ∀ x ∈ LD, comp G v b₁ x = true := fun x hx =>
                        comp_sub_edge hT (G.symm hb1_info.1) hd1_info.1 hd1_ne_v
                          (comp_walkOn_mem (comp_self hd1_info.1) (.cons (by simp [(G.ne_of_adj hd1_info.1).symm])
                            (mem_leafNeighborsEdge.mp hx).1 (.nil (by simp [(mem_leafNeighborsEdge.mp hx).2.2]))))
                      have hE1_B1 : ∀ x, comp G d₁ e₁ x = true → comp G v b₁ x = true := fun x hx =>
                        comp_sub_edge hT (G.symm hb1_info.1) hd1_info.1 hd1_ne_v
                          (comp_sub_edge hT (G.symm hd1_info.1) he1_info.1 he1_ne_b1 hx)
                      have hSv0_b1 : Sv₀ b₁ = true := hSv0_Bv b₁ hb1_mem b₁ (comp_self hb1_info.1)
                      have hSv0_d1 : Sv₀ d₁ = true := hSv0_Bv b₁ hb1_mem d₁
                        (comp_sub_edge hT (G.symm hb1_info.1) hd1_info.1 hd1_ne_v (comp_self hd1_info.1))
                      have hSv0_e1 : Sv₀ e₁ = true := hSv0_Bv b₁ hb1_mem e₁ (hE1_B1 e₁ (comp_self he1_info.1))
                      have hSv0_pE' : Sv₀ pE.c' = true := hSv0_Bv b₁ hb1_mem pE.c' (hE1_B1 pE.c' pE.mem_c')
                      have he1_ne_v : e₁ ≠ v := fun h => hd1_ne_v (comp_unique hT hd1_info.1 (G.symm hb1_info.1)
                        (comp_sub_edge hT (G.symm hd1_info.1) he1_info.1 he1_ne_b1 (comp_self he1_info.1)) (by rw [h]; exact comp_self (G.symm hb1_info.1)))
                      have he1_ne_u : e₁ ≠ u := fun h => by
                        have h1 := hE1_B1 e₁ (comp_self he1_info.1); rw [h] at h1
                        exact comp_edge_disjoint hT huv u ⟨comp_self (G.symm huv), comp_sub_edge hT (G.symm huv) hb1_info.1 hb1_ne_u h1⟩
                      have hpE'_ne_v : pE.c' ≠ v := fun h => hd1_ne_v (comp_unique hT hd1_info.1 (G.symm hb1_info.1)
                        (comp_sub_edge hT (G.symm hd1_info.1) he1_info.1 he1_ne_b1 pE.mem_c') (by rw [h]; exact comp_self (G.symm hb1_info.1)))
                      have hpE'_ne_u : pE.c' ≠ u := fun h => by
                        have h1 := hE1_B1 pE.c' pE.mem_c'; rw [h] at h1
                        exact comp_edge_disjoint hT huv u ⟨comp_self (G.symm huv), comp_sub_edge hT (G.symm huv) hb1_info.1 hb1_ne_u h1⟩
                      have hpE'_ne_b1 : pE.c' ≠ b₁ := comp_ne_r (comp_sub_edge hT (G.symm hd1_info.1) he1_info.1 he1_ne_b1 pE.mem_c')
                      have hpE'_ne_d1 : pE.c' ≠ d₁ := comp_ne_r pE.mem_c'
                      let Sv₁ := clearHoles Sv₀ [u, e₁, pE.c']
                      have hr_v1_pref : Reach G Sv₀ Sv₁ :=
                        gadget_G9_prefix (G.symm huv) hb1_info.1 hd1_info.1 he1_info.1 pE.adj_cc'
                          hSv0_v hSv0_u hSv0_b1 hSv0_d1 hSv0_e1 hSv0_pE'
                          hb1_ne_u.symm hd1_ne_u.symm he1_ne_u.symm hpE'_ne_u.symm he1_ne_b1.symm hpE'_ne_b1.symm hpE'_ne_d1.symm
                      have hSv1_d1 : Sv₁ d₁ = true := by
                        dsimp [Sv₁]; rw [clearHoles_not_mem _ (by simp [hd1_ne_u, G.ne_of_adj he1_info.1, hpE'_ne_d1.symm]), hSv0_d1]
                      have hSv1_b1 : Sv₁ b₁ = true := by
                        dsimp [Sv₁]; rw [clearHoles_not_mem _ (by simp [hb1_ne_u, he1_ne_b1.symm, hpE'_ne_b1.symm]), hSv0_b1]
                      have hSv1_v : Sv₁ v = false := by
                        dsimp [Sv₁]; rw [clearHoles_not_mem _ (by simp [huv_ne.symm, he1_ne_v.symm, hpE'_ne_v.symm]), hSv0_v]
                      let Sv₂ := setTrue (clearHoles Sv₁ [b₁, d₁]) v
                      have hr_v2 : Reach G Sv₀ Sv₂ := hr_v1_pref.trans (gadget_G9_optA hb1_info.1 hd1_info.1 hSv1_d1 hSv1_b1 hSv1_v)
                      have hSv2_u : Sv₂ u = false := by
                        dsimp [Sv₂, Sv₁]; rw [setTrue_ne _ huv_ne, clearHoles_not_mem _ (by simp [hb1_ne_u.symm, hd1_ne_u.symm]), clearHoles_mem _ (by simp)]
                      have hSv2_v : Sv₂ v = true := setTrue_self _ v
                      have hSv2_b1 : Sv₂ b₁ = false := by
                        dsimp [Sv₂]; rw [setTrue_ne _ (G.ne_of_adj hb1_info.1).symm, clearHoles_mem _ (by simp)]
                      have hSv2_d1 : Sv₂ d₁ = false := by
                        dsimp [Sv₂]; rw [setTrue_ne _ hd1_ne_v, clearHoles_mem _ (by simp)]
                      let cE_p := mkCompPair hT he1_info.1 pE.ac pE.ac'
                      have hcEp_in : ∀ x, inAnyComp [cE_p.1] x = inComps G d₁ ED x := fun x => by
                        change (cE_p.1.emb.inSet x || false) = _; rw [Bool.or_false, cE_p.2.1, hED_sing, inComps_cons, inComps_nil, Bool.or_false]
                      have hVEp : CompListValid [cE_p.1] :=
                        CompListValid_cons_comp hT he1_info.1 cE_p.2.1 CompListValid.nil (cs := []) (fun _ => rfl) (by simp) (fun _ h => by simp at h)
                      have hMEp : ∀ d ∈ [cE_p.1], ∀ a : Fin d.m, Sv₂ (d.emb.toFun a) = !(d.hole a) := by
                        intro d hd a; rcases List.mem_singleton.mp hd with rfl
                        apply cE_p.2.2.1 Sv₂; intro x hx
                        rw [pE.ac_eq, pE.ac'_eq]
                        have hxd1 : x ≠ d₁ := comp_ne_r hx
                        have hxb1 : x ≠ b₁ := comp_ne_r (comp_sub_edge hT (G.symm hd1_info.1) he1_info.1 he1_ne_b1 hx)
                        have hxv : x ≠ v := fun h => hd1_ne_v (comp_unique hT hd1_info.1 (G.symm hb1_info.1) (comp_sub_edge hT (G.symm hd1_info.1) he1_info.1 he1_ne_b1 hx) (by rw [h]; exact comp_self (G.symm hb1_info.1)))
                        have hxu : x ≠ u := fun h => by
                          have h1 := hE1_B1 x hx; rw [h] at h1
                          exact comp_edge_disjoint hT huv u ⟨comp_self (G.symm huv), comp_sub_edge hT (G.symm huv) hb1_info.1 hb1_ne_u h1⟩
                        by_cases hxe : x = e₁
                        · subst hxe; simp only [true_or, ↓reduceIte]; dsimp [Sv₂, Sv₁]
                          rw [setTrue_ne _ he1_ne_v, clearHoles_not_mem _ (by simp [he1_ne_b1, (G.ne_of_adj he1_info.1).symm]), clearHoles_mem _ (by simp)]
                        · by_cases hxp : x = pE.c'
                          · subst hxp; simp only [or_true, ↓reduceIte]; dsimp [Sv₂, Sv₁]
                            rw [setTrue_ne _ hpE'_ne_v, clearHoles_not_mem _ (by simp [hpE'_ne_b1, hpE'_ne_d1]), clearHoles_mem _ (by simp)]
                          · simp only [hxe, hxp, or_self, ↓reduceIte]
                            dsimp [Sv₂, Sv₁]; rw [setTrue_ne _ hxv, clearHoles_not_mem _ (by simp [hxb1, hxd1]), clearHoles_not_mem _ (by simp [hxu, hxe, hxp])]
                            exact hSv0_Bv b₁ hb1_mem x (hE1_B1 x hx)
                      have hRun_v := vertex_d1_combine_bound hT hb1_info.1 hd1_info.1 hCr_v hlx_nil hDk_sing
                        hr_v2 [cE_p.1] hVEp hcEp_in hMEp (Or.inl hSv2_b1) hSv2_d1 (hSr_ok_false Sv₂ hSv2_u)
                        (v :: LD) hnd_vLD
                        (fun p hp => by
                          rcases List.mem_cons.mp hp with hpv | hpx
                          · rw [hpv]; exact ⟨by rw [hcEp_in, hv_out_ED], hSv2_v⟩
                          · have hp_info := mem_leafNeighborsEdge.mp hpx
                            have hpe1 : p ≠ e₁ := fun h => by
                              have := hLD_out_ED p hpx; rw [h, hED_sing, inComps_cons, comp_self he1_info.1] at this; simp at this
                            have hppE' : p ≠ pE.c' := fun h => by
                              have := hLD_out_ED p hpx; rw [h, hED_sing, inComps_cons, pE.mem_c'] at this; simp at this
                            have hpv : p ≠ v := fun h => hv_not_LD (h ▸ hpx)
                            have hpu : p ≠ u := fun h => by
                              have h1 := hLD_B1 p hpx; rw [h] at h1
                              exact comp_edge_disjoint hT huv u ⟨comp_self (G.symm huv), comp_sub_edge hT (G.symm huv) hb1_info.1 hb1_ne_u h1⟩
                            refine ⟨by rw [hcEp_in, hLD_out_ED p hpx], ?_⟩
                            dsimp [Sv₂, Sv₁]; rw [setTrue_ne _ hpv, clearHoles_not_mem _ (by simp [hp_info.2.2, (G.ne_of_adj hp_info.1).symm]),
                              clearHoles_not_mem _ (by simp [hpu, hpe1, hppE']), hSv0_Bv b₁ hb1_mem p (hLD_B1 p hpx)])
                      simp only [List.length_cons, List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at hRun_v
                      rw [cE_p.2.2.2] at hRun_v
                      have hx1_ne_e1 : x₁ ≠ e₁ := fun h => by
                        have := hLD_out_ED x₁ hx1_mem; rw [h, hED_sing, inComps_cons, comp_self he1_info.1] at this; simp at this
                      have hx1_ne_pE' : x₁ ≠ pE.c' := fun h => by
                        have := hLD_out_ED x₁ hx1_mem; rw [h, hED_sing, inComps_cons, pE.mem_c'] at this; simp at this
                      have hx1_ne_u : u ≠ x₁ := fun h => by
                        have h1 := hLD_B1 x₁ hx1_mem; rw [← h] at h1
                        exact comp_edge_disjoint hT huv u ⟨comp_self (G.symm huv), comp_sub_edge hT (G.symm huv) hb1_info.1 hb1_ne_u h1⟩
                      have hx1_ne_v : v ≠ x₁ := fun h => hv_not_LD (h ▸ hx1_mem)
                      let Sp₂ := clearHoles Sp₁ [pE.c', x₁]
                      have hr_p2 : Reach G Sp₀ Sp₂ :=
                        hr_sp1.trans (gadget_G1 he1_info.1 pE.adj_cc' hx1_info.1 hSp1_d1
                          (hSp1_ED e₁ he1_mem e₁ (comp_self he1_info.1))
                          (hSp1_ED e₁ he1_mem pE.c' pE.mem_c')
                          (hSp1_LD x₁ hx1_mem) hx1_ne_e1 hx1_ne_pE')
                      have hSp2_u : Sp₂ u = false := by
                        dsimp [Sp₂]; rw [clearHoles_not_mem _ (by simp [hpE'_ne_u.symm, hx1_ne_u]), hSp1_u]
                      have hSp2_v : Sp₂ v = true := by
                        dsimp [Sp₂]; rw [clearHoles_not_mem _ (by simp [hpE'_ne_v.symm, hx1_ne_v]), hSp1_v]
                      have hSp2_b1 : Sp₂ b₁ = false := by
                        dsimp [Sp₂]; rw [clearHoles_not_mem _ (by simp [hpE'_ne_b1.symm, hx1_info.2.2.symm]), hSp1_b1]
                      have hSp2_d1 : Sp₂ d₁ = false := by
                        dsimp [Sp₂]; rw [clearHoles_not_mem _ (by simp [hpE'_ne_d1.symm, G.ne_of_adj hx1_info.1]), hSp1_d1]
                      let cE1 := mkCompAt hT he1_info.1 pE.ac'
                      have hcE1_in : ∀ x, inAnyComp [cE1.1] x = inComps G d₁ ED x := fun x => by
                        change (cE1.1.emb.inSet x || false) = _; rw [Bool.or_false, cE1.2.1, hED_sing, inComps_cons, inComps_nil, Bool.or_false]
                      have hVE1 : CompListValid [cE1.1] :=
                        CompListValid_cons_comp hT he1_info.1 cE1.2.1 CompListValid.nil (cs := []) (fun _ => rfl) (by simp) (fun _ h => by simp at h)
                      have hME1 : ∀ d ∈ [cE1.1], ∀ a : Fin d.m, Sp₂ (d.emb.toFun a) = !(d.hole a) := by
                        intro d hd a; rcases List.mem_singleton.mp hd with rfl
                        apply cE1.2.2.1 Sp₂; intro x hx
                        have hxx1 : x ≠ x₁ := fun h => by
                          have := hLD_out_ED x₁ hx1_mem; rw [hED_sing, inComps_cons, ← h, hx] at this; simp at this
                        rw [pE.ac'_eq]; by_cases hxp : x = pE.c'
                        · subst hxp; simp [clearHoles_mem, Sp₂]
                        · dsimp [Sp₂]; rw [clearHoles_not_mem _ (by simp [hxp, hxx1]), hSp1_ED e₁ he1_mem x hx]; simp [hxp]
                      have hv_not_LD' : v ∉ LD' := fun h => hv_not_LD (hLD_eq ▸ List.mem_cons_of_mem _ h)
                      have hRun_p := vertex_d1_combine_bound hT hb1_info.1 hd1_info.1 hCr_v hlx_nil hDk_sing
                        hr_p2 [cE1.1] hVE1 hcE1_in hME1 (Or.inl hSp2_b1) hSp2_d1 (hSr_ok_false Sp₂ hSp2_u)
                        (v :: LD') (List.nodup_cons.mpr ⟨hv_not_LD', hnd_LD'⟩)
                        (fun p hp => by
                          rcases List.mem_cons.mp hp with hpv | hpx
                          · rw [hpv]; exact ⟨by rw [hcE1_in, hv_out_ED], hSp2_v⟩
                          · have hp_LD : p ∈ LD := hLD_eq ▸ List.mem_cons_of_mem _ hpx
                            have hpx1 : p ≠ x₁ := fun h => hx1_not_LD' (h ▸ hpx)
                            have hppE' : p ≠ pE.c' := fun h => by
                              have := hLD_out_ED p hp_LD; rw [h, hED_sing, inComps_cons, pE.mem_c'] at this; simp at this
                            refine ⟨by rw [hcE1_in, hLD_out_ED p hp_LD], ?_⟩
                            dsimp [Sp₂]; rw [clearHoles_not_mem _ (by simp [hppE', hpx1]), hSp1_LD p hp_LD])
                      simp only [List.length_cons, List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at hRun_p
                      rw [cE1.2.2.2] at hRun_p
                      have hLD_len : LD.length = 1 + LD'.length := by rw [hLD_eq]; simp; omega
                      have hD3_E1 : Fs1 (induceGraph G (comp G d₁ e₁)) pE.ac' +
                          Fs2 (induceGraph G (comp G d₁ e₁)) pE.ac pE.ac' ≥ alpha (induceGraph G (comp G d₁ e₁)) := by
                        have hadj : (induceGraph G (comp G d₁ e₁)).adj pE.ac pE.ac' :=
                          (induceEmb G (comp G d₁ e₁)).map_adj.mpr (by rw [pE.ac_eq, pE.ac'_eq]; exact pE.adj_cc')
                        exact (ihClaimsComp hT ih he1_info.1 he1_info.2).D3 pE.ac pE.ac' hadj
                      change _ ≤ Fs1 G v at hRun_v
                      change _ ≤ Fs2 G u v at hRun_p
                      dsimp only [LD, ED, Dk, lv, Bv] at hRun_v hRun_p hLD_len hLD_zero halpha_D1 hD3_E1 hlenL hsumB hBv_sum hDk_sum hED_sum halpha_v halpha_B1 hlv_zero ⊢
                      simp only [hLD_zero, ↓reduceIte] at halpha_D1
                      omega
    · have hlv_pos : 1 ≤ lv.length := by omega
      have hlv_ne : lv ≠ [] := by intro h; rw [h] at hlv_pos; simp at hlv_pos
      obtain ⟨y₁, lv', hlv⟩ := List.exists_cons_of_ne_nil hlv_ne
      have hlv_len : lv.length = 1 + lv'.length := by rw [hlv]; simp; omega
      have hy1_mem : y₁ ∈ lv := hlv ▸ List.mem_cons_self
      have hy1_info := mem_leafNeighborsEdge.mp hy1_mem
      have hy1_not_lv' : y₁ ∉ lv' := (List.nodup_cons.mp (by rw [← hlv]; exact nodup_leafNeighborsEdge G v u)).1
      have hnd_lv' : lv'.Nodup := (List.nodup_cons.mp (by rw [← hlv]; exact nodup_leafNeighborsEdge G v u)).2
      let pB := ihPairedComp hT ih hb1_info.1 hb1_info.2
      have hpB'_ne_u : pB.c' ≠ u := fun h => hb1_ne_u
        (comp_unique hT hb1_info.1 (G.symm huv) pB.mem_c' (by rw [h]; exact comp_self (G.symm huv)))
      have hpB'_ne_v : pB.c' ≠ v := comp_ne_r pB.mem_c'
      have hy1_ne_b1 : y₁ ≠ b₁ := fun h => by
        have := hlv_outB y₁ hy1_mem; rw [h, hBv_sing, inComps_cons, comp_self hb1_info.1] at this; simp at this
      have hy1_ne_pB' : y₁ ≠ pB.c' := fun h => by
        have := hlv_outB y₁ hy1_mem; rw [h, hBv_sing, inComps_cons, pB.mem_c'] at this; simp at this
      let Sv₁ := clearHoles Sv₀ [pB.c', u]
      have hr_v1 : Reach G Sv₀ Sv₁ :=
        gadget_G1 hb1_info.1 pB.adj_cc' (G.symm huv) hSv0_v
          (hSv0_Bv b₁ hb1_mem b₁ (comp_self hb1_info.1))
          (hSv0_Bv b₁ hb1_mem pB.c' pB.mem_c')
          hSv0_u hb1_ne_u.symm hpB'_ne_u.symm
      let cB1' := mkCompAt hT hb1_info.1 pB.ac'
      have hcB1'_in : ∀ x, inAnyComp [cB1'.1] x = inComps G v Bv x := fun x => by
        change (cB1'.1.emb.inSet x || false) = _; rw [Bool.or_false, cB1'.2.1, hBv_sing, inComps_cons, inComps_nil, Bool.or_false]
      have hVB1' : CompListValid [cB1'.1] :=
        CompListValid_cons_comp hT hb1_info.1 cB1'.2.1 CompListValid.nil (cs := []) (fun _ => rfl) (by simp) (fun _ h => by simp at h)
      have hSv1_u : Sv₁ u = false := by dsimp [Sv₁]; exact clearHoles_mem _ (by simp)
      have hSv1_v : Sv₁ v = false := by
        dsimp [Sv₁]; rw [clearHoles_not_mem _ (by simp [hpB'_ne_v.symm, huv_ne.symm]), hSv0_v]
      have hMB1' : ∀ d ∈ [cB1'.1], ∀ a : Fin d.m, Sv₁ (d.emb.toFun a) = !(d.hole a) := by
        intro d hd a; rcases List.mem_singleton.mp hd with rfl
        apply cB1'.2.2.1 Sv₁; intro x hx
        have hxu : x ≠ u := fun h => hb1_ne_u (comp_unique hT hb1_info.1 (G.symm huv) hx (by rw [h]; exact comp_self (G.symm huv)))
        rw [pB.ac'_eq]; by_cases hxp : x = pB.c'
        · subst hxp; simp [clearHoles_mem, Sv₁]
        · dsimp [Sv₁]; rw [clearHoles_not_mem _ (by simp [hxp, hxu]), hSv0_Bv b₁ hb1_mem x hx]; simp [hxp]
      have hpegs_v1 : ∀ l ∈ lv, inAnyComp ([] ++ [cB1'.1]) l = false ∧ Sv₁ l = true := by
        intro l hl
        have hl_info := mem_leafNeighborsEdge.mp hl
        have hlp : l ≠ pB.c' := fun h => by
          have := hlv_outB l hl; rw [h, hBv_sing, inComps_cons, pB.mem_c'] at this; simp at this
        refine ⟨by rw [inAnyComp_append, hIA_nil, hcB1'_in, hAu_nil, inComps_nil, Bool.false_or]; exact hlv_outB l hl, ?_⟩
        dsimp [Sv₁]; rw [clearHoles_not_mem _ (by simp [hlp, hl_info.2.2]), hSv0_lv l hl]
      have hRun_v1 := edge_pegs_combine_bound hT huv hr_v1 [] [cB1'.1] CompListValid.nil hVB1'
        hIA_nil hcB1'_in (fun _ h => by simp at h) hMB1'
        (fun _ h => Bool.noConfusion (hSv1_u.symm.trans h))
        (fun _ h => Bool.noConfusion (hSv1_v.symm.trans h))
        lv (nodup_leafNeighborsEdge G v u) hpegs_v1
      simp only [List.map_nil, sumNat_nil, Nat.add_zero, List.map_cons, sumNat_cons] at hRun_v1
      rw [cB1'.2.2.2] at hRun_v1
      let Sp₁ := moveCfg Sp₀ pB.c' b₁ v
      have hr_p1 : Reach G Sp₀ Sp₁ :=
        (Reach.refl Sp₀).move pB.c' b₁ v (G.symm pB.adj_cc') (G.symm hb1_info.1)
          (hSp0_Bv b₁ hb1_mem pB.c' pB.mem_c') (hSp0_Bv b₁ hb1_mem b₁ (comp_self hb1_info.1)) hSp0_v
      have hSp1_y1 : Sp₁ y₁ = true := by
        dsimp [Sp₁]; rw [moveCfg_other Sp₀ hy1_ne_pB' hy1_ne_b1 (G.ne_of_adj hy1_info.1).symm, hSp0_lv y₁ hy1_mem]
      have hSp1_v : Sp₁ v = true := moveCfg_z Sp₀ hpB'_ne_v (G.ne_of_adj hb1_info.1).symm
      have hSp1_u : Sp₁ u = false := by
        dsimp [Sp₁]; rw [moveCfg_other Sp₀ hpB'_ne_u.symm hb1_ne_u.symm huv_ne, hSp0_u]
      let Sp₂ := moveCfg Sp₁ y₁ v u
      have hr_p2 : Reach G Sp₀ Sp₂ := hr_p1.move y₁ v u (G.symm hy1_info.1) (G.symm huv) hSp1_y1 hSp1_v hSp1_u
      have hSp2_u : Sp₂ u = true := moveCfg_z Sp₁ hy1_info.2.2 huv_ne.symm
      have hSp2_v : Sp₂ v = false := moveCfg_y Sp₁ (G.ne_of_adj hy1_info.1).symm
      have hSp2_b1 : Sp₂ b₁ = false := by
        dsimp [Sp₂]; rw [moveCfg_other Sp₁ hy1_ne_b1.symm (G.ne_of_adj hb1_info.1).symm hb1_ne_u]
        exact moveCfg_y Sp₀ (G.ne_of_adj pB.adj_cc').symm
      have hSp2_pB' : Sp₂ pB.c' = false := by
        dsimp [Sp₂]; rw [moveCfg_other Sp₁ hy1_ne_pB'.symm hpB'_ne_v hpB'_ne_u]
        exact moveCfg_x Sp₀ _ _ _
      let cB2 := mkCompPair hT hb1_info.1 pB.ac pB.ac'
      have hcB2_in : ∀ x, inAnyComp [cB2.1] x = inComps G v Bv x := fun x => by
        change (cB2.1.emb.inSet x || false) = _; rw [Bool.or_false, cB2.2.1, hBv_sing, inComps_cons, inComps_nil, Bool.or_false]
      have hVB2 : CompListValid [cB2.1] :=
        CompListValid_cons_comp hT hb1_info.1 cB2.2.1 CompListValid.nil (cs := []) (fun _ => rfl) (by simp) (fun _ h => by simp at h)
      have hMB2 : ∀ d ∈ [cB2.1], ∀ a : Fin d.m, Sp₂ (d.emb.toFun a) = !(d.hole a) := by
        intro d hd a; rcases List.mem_singleton.mp hd with rfl
        apply cB2.2.2.1 Sp₂; intro x hx
        rw [pB.ac_eq, pB.ac'_eq]
        by_cases h1 : x = b₁ ∨ x = pB.c'
        · simp only [h1, ↓reduceIte]; rcases h1 with rfl | rfl <;> assumption
        · have h1' : x ≠ b₁ ∧ x ≠ pB.c' := ⟨fun h => h1 (Or.inl h), fun h => h1 (Or.inr h)⟩
          simp only [h1, ↓reduceIte]
          have hxy1 : x ≠ y₁ := fun h => by
            have := hlv_outB y₁ hy1_mem; rw [hBv_sing, inComps_cons, ← h, hx] at this; simp at this
          have hxu : x ≠ u := fun h => hb1_ne_u (comp_unique hT hb1_info.1 (G.symm huv) hx (by rw [h]; exact comp_self (G.symm huv)))
          dsimp [Sp₂]; rw [moveCfg_other Sp₁ hxy1 (comp_ne_r hx) hxu]
          dsimp [Sp₁]; rw [moveCfg_other Sp₀ h1'.2 h1'.1 (comp_ne_r hx)]
          exact hSp0_Bv b₁ hb1_mem x hx
      have hSp2_u_iso : ∀ y, Sp₂ u = true → G.adj u y → Sp₂ y = false ∧ inAnyComp ([] ++ [cB2.1]) y = false := by
        intro y _ huy
        obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff u).mp hu_deg1
        have hyv : y = v := huniq y huy |>.trans (huniq v huv).symm
        subst hyv
        refine ⟨hSp2_v, ?_⟩
        rw [inAnyComp_append, hIA_nil, hcB2_in, hAu_nil, inComps_nil, Bool.false_or, inComps_r_false]
      have hu_not_lv' : u ∉ lv' := fun h => hu_not_lv (hlv ▸ List.mem_cons_of_mem _ h)
      have hpegs_p2 : ∀ p ∈ u :: lv', inAnyComp ([] ++ [cB2.1]) p = false ∧ Sp₂ p = true := by
        intro p hp; rcases List.mem_cons.mp hp with rfl | hpl
        · refine ⟨?_, hSp2_u⟩
          rw [inAnyComp_append, hIA_nil, hcB2_in, hAu_nil, inComps_nil, Bool.false_or]; exact hu_outB
        · have hp_lv : p ∈ lv := hlv ▸ List.mem_cons_of_mem _ hpl
          have hp_info := mem_leafNeighborsEdge.mp hp_lv
          have hpy1 : p ≠ y₁ := fun h => hy1_not_lv' (h ▸ hpl)
          have hpb1 : p ≠ b₁ := fun h => by
            have := hlv_outB p hp_lv; rw [h, hBv_sing, inComps_cons, comp_self hb1_info.1] at this; simp at this
          have hppB' : p ≠ pB.c' := fun h => by
            have := hlv_outB p hp_lv; rw [h, hBv_sing, inComps_cons, pB.mem_c'] at this; simp at this
          refine ⟨by rw [inAnyComp_append, hIA_nil, hcB2_in, hAu_nil, inComps_nil, Bool.false_or]; exact hlv_outB p hp_lv, ?_⟩
          dsimp [Sp₂]; rw [moveCfg_other Sp₁ hpy1 (G.ne_of_adj hp_info.1).symm hp_info.2.2]
          dsimp [Sp₁]; rw [moveCfg_other Sp₀ hppB' hpb1 (G.ne_of_adj hp_info.1).symm, hSp0_lv p hp_lv]
      have hRun_p2 := edge_pegs_combine_bound hT huv hr_p2 [] [cB2.1] CompListValid.nil hVB2
        hIA_nil hcB2_in (fun _ h => by simp at h) hMB2 hSp2_u_iso
        (fun _ h => Bool.noConfusion (hSp2_v.symm.trans h))
        (u :: lv') (List.nodup_cons.mpr ⟨hu_not_lv', hnd_lv'⟩) hpegs_p2
      simp only [List.length_cons, List.map_nil, sumNat_nil, Nat.add_zero, List.map_cons, sumNat_cons] at hRun_p2
      rw [cB2.2.2.2] at hRun_p2
      have hD3_B1 : Fs1 (induceGraph G (comp G v b₁)) pB.ac' +
          Fs2 (induceGraph G (comp G v b₁)) pB.ac pB.ac' ≥ alpha (induceGraph G (comp G v b₁)) := by
        have hadj : (induceGraph G (comp G v b₁)).adj pB.ac pB.ac' :=
          (induceEmb G (comp G v b₁)).map_adj.mpr (by rw [pB.ac_eq, pB.ac'_eq]; exact pB.adj_cc')
        exact (ihClaimsComp hT ih hb1_info.1 hb1_info.2).D3 pB.ac pB.ac' hadj
      change _ ≤ Fs1 G v at hRun_v1
      change _ ≤ Fs2 G u v at hRun_p2
      dsimp only [lv, Bv] at hRun_v1 hRun_p2 hlv_len hlenL hsumB hBv_sum halpha_v ⊢
      omega

/-- Shared edge-neighborhood and initial-configuration facts used by `(D3)` subcases. -/
private structure D3Ctx {n : Nat} (G : SimpleGraph n) (u v : Fin n) : Prop where
  huv_ne : u ≠ v
  hAu_cs : ∀ a ∈ nontrivNeighborsEdge G u v, G.adj u a ∧ 2 ≤ G.deg a
  hBv_cs : ∀ b ∈ nontrivNeighborsEdge G v u, G.adj v b ∧ 2 ≤ G.deg b
  hu_not_Bv : u ∉ nontrivNeighborsEdge G v u
  hu_not_lv : u ∉ leafNeighborsEdge G v u
  hSv0_v : initCfg (singleton v) v = false
  hSv0_u : initCfg (singleton v) u = true
  hSv0_Au : ∀ a ∈ nontrivNeighborsEdge G u v, ∀ x, comp G u a x = true → initCfg (singleton v) x = true
  hSv0_Bv : ∀ b ∈ nontrivNeighborsEdge G v u, ∀ x, comp G v b x = true → initCfg (singleton v) x = true
  hSv0_lu : ∀ l ∈ leafNeighborsEdge G u v, initCfg (singleton v) l = true
  hSv0_lv : ∀ l ∈ leafNeighborsEdge G v u, initCfg (singleton v) l = true
  hSp0_u : initCfg (pair u v) u = false
  hSp0_v : initCfg (pair u v) v = false
  hSp0_Au : ∀ a ∈ nontrivNeighborsEdge G u v, ∀ x, comp G u a x = true → initCfg (pair u v) x = true
  hSp0_Bv : ∀ b ∈ nontrivNeighborsEdge G v u, ∀ x, comp G v b x = true → initCfg (pair u v) x = true
  hSp0_lu : ∀ l ∈ leafNeighborsEdge G u v, initCfg (pair u v) l = true
  hSp0_lv : ∀ l ∈ leafNeighborsEdge G v u, initCfg (pair u v) l = true
  hu_outB : inComps G v (nontrivNeighborsEdge G v u) u = false
  hv_outA : inComps G u (nontrivNeighborsEdge G u v) v = false
  hAu_disj_Bv : ∀ x, inComps G u (nontrivNeighborsEdge G u v) x = true → inComps G v (nontrivNeighborsEdge G v u) x = false
  hBv_disj_Au : ∀ x, inComps G v (nontrivNeighborsEdge G v u) x = true → inComps G u (nontrivNeighborsEdge G u v) x = false
  hlu_outA : ∀ l ∈ leafNeighborsEdge G u v, inComps G u (nontrivNeighborsEdge G u v) l = false
  hlv_outB : ∀ l ∈ leafNeighborsEdge G v u, inComps G v (nontrivNeighborsEdge G v u) l = false
  hlu_outB : ∀ l ∈ leafNeighborsEdge G u v, inComps G v (nontrivNeighborsEdge G v u) l = false
  hlv_outA : ∀ l ∈ leafNeighborsEdge G v u, inComps G u (nontrivNeighborsEdge G u v) l = false
  h_u_leaf : G.deg u = 1 →
      (∀ l, l ∈ leafNeighbors G v ↔ l ∈ u :: leafNeighborsEdge G v u) ∧
      (∀ b, b ∈ nontrivNeighbors G v ↔ b ∈ nontrivNeighborsEdge G v u) ∧
      (leafNeighbors G v).length = 1 + (leafNeighborsEdge G v u).length ∧
      sumNat ((nontrivNeighbors G v).map (fun b => alpha (induceGraph G (comp G v b)))) =
        sumNat ((nontrivNeighborsEdge G v u).map (fun b => alpha (induceGraph G (comp G v b))))
  h_u_nontriv : 2 ≤ G.deg u →
      (∀ l, l ∈ leafNeighbors G v ↔ l ∈ leafNeighborsEdge G v u) ∧
      (∀ c, c ∈ nontrivNeighbors G v ↔ c ∈ u :: nontrivNeighborsEdge G v u) ∧
      (leafNeighbors G v).length = (leafNeighborsEdge G v u).length ∧
      sumNat ((nontrivNeighbors G v).map (fun c => alpha (induceGraph G (comp G v c)))) =
        alpha (induceGraph G (comp G v u)) + sumNat ((nontrivNeighborsEdge G v u).map (fun b => alpha (induceGraph G (comp G v b))))
  h_v_leaf : G.deg v = 1 →
      (∀ l, l ∈ leafNeighbors G u ↔ l ∈ v :: leafNeighborsEdge G u v) ∧
      (∀ a, a ∈ nontrivNeighbors G u ↔ a ∈ nontrivNeighborsEdge G u v) ∧
      (leafNeighbors G u).length = 1 + (leafNeighborsEdge G u v).length ∧
      sumNat ((nontrivNeighbors G u).map (fun a => alpha (induceGraph G (comp G u a)))) =
        sumNat ((nontrivNeighborsEdge G u v).map (fun a => alpha (induceGraph G (comp G u a))))

private theorem mkD3Ctx {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v) : D3Ctx G u v := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  let lu := leafNeighborsEdge G u v
  let lv := leafNeighborsEdge G v u
  let Au := nontrivNeighborsEdge G u v
  let Bv := nontrivNeighborsEdge G v u
  have hAu_cs : ∀ a ∈ Au, G.adj u a ∧ 2 ≤ G.deg a := fun a ha =>
    ⟨(mem_nontrivNeighborsEdge.mp ha).1, (mem_nontrivNeighborsEdge.mp ha).2.1⟩
  have hBv_cs : ∀ b ∈ Bv, G.adj v b ∧ 2 ≤ G.deg b := fun b hb =>
    ⟨(mem_nontrivNeighborsEdge.mp hb).1, (mem_nontrivNeighborsEdge.mp hb).2.1⟩
  have hu_not_Bv : u ∉ Bv := fun h => (mem_nontrivNeighborsEdge.mp h).2.2 rfl
  have hu_not_lv : u ∉ lv := fun h => (mem_leafNeighborsEdge.mp h).2.2 rfl
  let Sv₀ := initCfg (singleton v)
  have hSv0_v : Sv₀ v = false := initCfg_eq_false (by simp [singleton])
  have hSv0_u : Sv₀ u = true := initCfg_eq_true (singleton_ne huv_ne)
  have hSv0_Au : ∀ a ∈ Au, ∀ x, comp G u a x = true → Sv₀ x = true := fun a ha x hx =>
    initCfg_eq_true (singleton_ne (fun h => by
      have ha_info := mem_nontrivNeighborsEdge.mp ha
      exact ha_info.2.2 (comp_unique hT ha_info.1 huv hx (by rw [h]; exact comp_self huv))))
  have hSv0_Bv : ∀ b ∈ Bv, ∀ x, comp G v b x = true → Sv₀ x = true := fun b hb x hx =>
    initCfg_eq_true (singleton_ne (comp_ne_r hx))
  have hSv0_lu : ∀ l ∈ lu, Sv₀ l = true := fun l hl =>
    initCfg_eq_true (singleton_ne (mem_leafNeighborsEdge.mp hl).2.2)
  have hSv0_lv : ∀ l ∈ lv, Sv₀ l = true := fun l hl =>
    initCfg_eq_true (singleton_ne (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm)
  let Sp₀ := initCfg (pair u v)
  have hSp0_u : Sp₀ u = false := initCfg_eq_false (pair_left u v)
  have hSp0_v : Sp₀ v = false := initCfg_eq_false (pair_right u v)
  have hSp0_Au : ∀ a ∈ Au, ∀ x, comp G u a x = true → Sp₀ x = true := fun a ha x hx => by
    have ha_info := mem_nontrivNeighborsEdge.mp ha
    exact initCfg_eq_true (pair_ne (comp_ne_r hx) (fun h => ha_info.2.2 (comp_unique hT ha_info.1 huv hx (by rw [h]; exact comp_self huv))))
  have hSp0_Bv : ∀ b ∈ Bv, ∀ x, comp G v b x = true → Sp₀ x = true := fun b hb x hx => by
    have hb_info := mem_nontrivNeighborsEdge.mp hb
    exact initCfg_eq_true (pair_ne (fun h => hb_info.2.2 (comp_unique hT hb_info.1 (G.symm huv) hx (by rw [h]; exact comp_self (G.symm huv)))) (comp_ne_r hx))
  have hSp0_lu : ∀ l ∈ lu, Sp₀ l = true := fun l hl =>
    initCfg_eq_true (pair_ne (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm (mem_leafNeighborsEdge.mp hl).2.2)
  have hSp0_lv : ∀ l ∈ lv, Sp₀ l = true := fun l hl =>
    initCfg_eq_true (pair_ne (mem_leafNeighborsEdge.mp hl).2.2 (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm)
  have hu_outB : inComps G v Bv u = false := by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨b, hb, hub⟩ := (inComps_iff G v Bv u).mp hin
    exact (mem_nontrivNeighborsEdge.mp hb).2.2 (comp_unique hT (hBv_cs b hb).1 (G.symm huv) hub (comp_self (G.symm huv)))
  have hv_outA : inComps G u Au v = false := by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨a, ha, hva⟩ := (inComps_iff G u Au v).mp hin
    exact (mem_nontrivNeighborsEdge.mp ha).2.2 (comp_unique hT (hAu_cs a ha).1 huv hva (comp_self huv))
  have hAu_disj_Bv : ∀ x, inComps G u Au x = true → inComps G v Bv x = false := by
    intro x hx; rw [Bool.eq_false_iff]; intro hy
    obtain ⟨a, ha, hxa⟩ := (inComps_iff G u Au x).mp hx
    obtain ⟨b, hb, hxb⟩ := (inComps_iff G v Bv x).mp hy
    have ha_info := mem_nontrivNeighborsEdge.mp ha
    have hb_info := mem_nontrivNeighborsEdge.mp hb
    exact comp_edge_disjoint hT huv x ⟨comp_sub_edge hT huv ha_info.1 ha_info.2.2 hxa,
      comp_sub_edge hT (G.symm huv) hb_info.1 hb_info.2.2 hxb⟩
  have hBv_disj_Au : ∀ x, inComps G v Bv x = true → inComps G u Au x = false := by
    intro x hx; rw [Bool.eq_false_iff]; intro hy; exact Bool.noConfusion ((hAu_disj_Bv x hy).symm.trans hx)
  have hlu_outA : ∀ l ∈ lu, inComps G u Au l = false := by
    intro l hl; rw [Bool.eq_false_iff]; intro hin
    obtain ⟨a, ha, hla⟩ := (inComps_iff G u Au l).mp hin
    have hl_info := mem_leafNeighborsEdge.mp hl
    have hle := comp_unique_neighbor hT (hAu_cs a ha).1 hla hl_info.1
    subst hle; have := (hAu_cs l ha).2; have := hl_info.2.1; omega
  have hlv_outB : ∀ l ∈ lv, inComps G v Bv l = false := by
    intro l hl; rw [Bool.eq_false_iff]; intro hin
    obtain ⟨b, hb, hlb⟩ := (inComps_iff G v Bv l).mp hin
    have hl_info := mem_leafNeighborsEdge.mp hl
    have hle := comp_unique_neighbor hT (hBv_cs b hb).1 hlb hl_info.1
    subst hle; have := (hBv_cs l hb).2; have := hl_info.2.1; omega
  have hlu_outB : ∀ l ∈ lu, inComps G v Bv l = false := by
    intro l hl; rw [Bool.eq_false_iff]; intro hin
    obtain ⟨b, hb, hlb⟩ := (inComps_iff G v Bv l).mp hin
    have hl_info := mem_leafNeighborsEdge.mp hl
    exact comp_edge_disjoint hT huv l
      ⟨comp_walkOn_mem (comp_self (G.symm huv)) (.cons (by simp [huv_ne]) hl_info.1 (.nil (by simp [hl_info.2.2]))),
       comp_sub_edge hT (G.symm huv) (hBv_cs b hb).1 (mem_nontrivNeighborsEdge.mp hb).2.2 hlb⟩
  have hlv_outA : ∀ l ∈ lv, inComps G u Au l = false := by
    intro l hl; rw [Bool.eq_false_iff]; intro hin
    obtain ⟨a, ha, hla⟩ := (inComps_iff G u Au l).mp hin
    have hl_info := mem_leafNeighborsEdge.mp hl
    exact comp_edge_disjoint hT huv l
      ⟨comp_sub_edge hT huv (hAu_cs a ha).1 (mem_nontrivNeighborsEdge.mp ha).2.2 hla,
       comp_walkOn_mem (comp_self huv) (.cons (by simp [huv_ne.symm]) hl_info.1 (.nil (by simp [hl_info.2.2])))⟩
  have h_u_leaf : G.deg u = 1 →
      (∀ l, l ∈ leafNeighbors G v ↔ l ∈ u :: lv) ∧
      (∀ b, b ∈ nontrivNeighbors G v ↔ b ∈ Bv) ∧
      (leafNeighbors G v).length = 1 + lv.length ∧
      sumNat ((nontrivNeighbors G v).map (fun b => alpha (induceGraph G (comp G v b)))) =
        sumNat (Bv.map (fun b => alpha (induceGraph G (comp G v b)))) := by
    intro hdeg1
    have hiffL : ∀ l, l ∈ leafNeighbors G v ↔ l ∈ u :: lv := fun l => by
      dsimp only [lv]
      simp only [mem_leafNeighbors, List.mem_cons, mem_leafNeighborsEdge]
      constructor
      · intro ⟨hvl, hdl⟩
        by_cases hlu' : l = u
        · exact Or.inl hlu'
        · exact Or.inr ⟨hvl, hdl, hlu'⟩
      · rintro (rfl | ⟨hvl, hdl, _⟩)
        · exact ⟨G.symm huv, hdeg1⟩
        · exact ⟨hvl, hdl⟩
    have hiffB : ∀ b, b ∈ nontrivNeighbors G v ↔ b ∈ Bv := fun b => by
      dsimp only [Bv]
      simp only [mem_nontrivNeighbors, mem_nontrivNeighborsEdge]
      constructor
      · intro ⟨hvb, hdb⟩
        have hbu : b ≠ u := fun h => by subst h; omega
        exact ⟨hvb, hdb, hbu⟩
      · intro ⟨hvb, hdb, _⟩; exact ⟨hvb, hdb⟩
    have hndL : (u :: lv).Nodup := List.nodup_cons.mpr ⟨hu_not_lv, nodup_leafNeighborsEdge G v u⟩
    have hlen := nodup_length_eq_of_iff (nodup_leafNeighbors G v) hndL hiffL
    have hsum := nodup_sumNat_eq_of_iff (fun b => alpha (induceGraph G (comp G v b)))
      (nodup_nontrivNeighbors G v) (nodup_nontrivNeighborsEdge G v u) hiffB
    simp only [List.length_cons] at hlen
    exact ⟨hiffL, hiffB, by omega, hsum⟩
  have h_u_nontriv : 2 ≤ G.deg u →
      (∀ l, l ∈ leafNeighbors G v ↔ l ∈ lv) ∧
      (∀ c, c ∈ nontrivNeighbors G v ↔ c ∈ u :: Bv) ∧
      (leafNeighbors G v).length = lv.length ∧
      sumNat ((nontrivNeighbors G v).map (fun c => alpha (induceGraph G (comp G v c)))) =
        alpha (induceGraph G (comp G v u)) + sumNat (Bv.map (fun b => alpha (induceGraph G (comp G v b)))) := by
    intro hdeg2
    have hiffL : ∀ l, l ∈ leafNeighbors G v ↔ l ∈ lv := fun l => by
      dsimp only [lv]
      simp only [mem_leafNeighbors, mem_leafNeighborsEdge]
      constructor
      · intro ⟨hvl, hdl⟩; exact ⟨hvl, hdl, fun h => by subst h; omega⟩
      · intro ⟨hvl, hdl, _⟩; exact ⟨hvl, hdl⟩
    have hiffB : ∀ c, c ∈ nontrivNeighbors G v ↔ c ∈ u :: Bv := fun c => by
      dsimp only [Bv]
      simp only [mem_nontrivNeighbors, List.mem_cons, mem_nontrivNeighborsEdge]
      constructor
      · intro ⟨hvc, hdc⟩
        by_cases hcu : c = u
        · exact Or.inl hcu
        · exact Or.inr ⟨hvc, hdc, hcu⟩
      · rintro (rfl | ⟨hvc, hdc, _⟩)
        · exact ⟨G.symm huv, hdeg2⟩
        · exact ⟨hvc, hdc⟩
    have hndB : (u :: Bv).Nodup := List.nodup_cons.mpr ⟨hu_not_Bv, nodup_nontrivNeighborsEdge G v u⟩
    have hlen := nodup_length_eq_of_iff (nodup_leafNeighbors G v) (nodup_leafNeighborsEdge G v u) hiffL
    have hsum := nodup_sumNat_eq_of_iff (fun c => alpha (induceGraph G (comp G v c)))
      (nodup_nontrivNeighbors G v) hndB hiffB
    simp only [List.map_cons, sumNat_cons] at hsum
    exact ⟨hiffL, hiffB, hlen, hsum⟩
  have h_v_leaf : G.deg v = 1 →
      (∀ l, l ∈ leafNeighbors G u ↔ l ∈ v :: lu) ∧
      (∀ a, a ∈ nontrivNeighbors G u ↔ a ∈ Au) ∧
      (leafNeighbors G u).length = 1 + lu.length ∧
      sumNat ((nontrivNeighbors G u).map (fun a => alpha (induceGraph G (comp G u a)))) =
        sumNat (Au.map (fun a => alpha (induceGraph G (comp G u a)))) := by
    intro hdeg1
    have hiffL : ∀ l, l ∈ leafNeighbors G u ↔ l ∈ v :: lu := fun l => by
      dsimp only [lu]
      simp only [mem_leafNeighbors, List.mem_cons, mem_leafNeighborsEdge]
      constructor
      · intro ⟨hul, hdl⟩
        by_cases hlv' : l = v
        · exact Or.inl hlv'
        · exact Or.inr ⟨hul, hdl, hlv'⟩
      · rintro (rfl | ⟨hul, hdl, _⟩)
        · exact ⟨huv, hdeg1⟩
        · exact ⟨hul, hdl⟩
    have hiffA : ∀ a, a ∈ nontrivNeighbors G u ↔ a ∈ Au := fun a => by
      dsimp only [Au]
      simp only [mem_nontrivNeighbors, mem_nontrivNeighborsEdge]
      constructor
      · intro ⟨hua, hda⟩
        have hav : a ≠ v := fun h => by subst h; omega
        exact ⟨hua, hda, hav⟩
      · intro ⟨hua, hda, _⟩; exact ⟨hua, hda⟩
    have hv_not_lu : v ∉ lu := fun h => (mem_leafNeighborsEdge.mp h).2.2 rfl
    have hndL : (v :: lu).Nodup := List.nodup_cons.mpr ⟨hv_not_lu, nodup_leafNeighborsEdge G u v⟩
    have hlen := nodup_length_eq_of_iff (nodup_leafNeighbors G u) hndL hiffL
    have hsum := nodup_sumNat_eq_of_iff (fun a => alpha (induceGraph G (comp G u a)))
      (nodup_nontrivNeighbors G u) (nodup_nontrivNeighborsEdge G u v) hiffA
    simp only [List.length_cons] at hlen
    exact ⟨hiffL, hiffA, by omega, hsum⟩
  exact
    { huv_ne, hAu_cs, hBv_cs, hu_not_Bv, hu_not_lv,
      hSv0_v, hSv0_u, hSv0_Au, hSv0_Bv, hSv0_lu, hSv0_lv,
      hSp0_u, hSp0_v, hSp0_Au, hSp0_Bv, hSp0_lu, hSp0_lv,
      hu_outB, hv_outA, hAu_disj_Bv, hBv_disj_Au,
      hlu_outA, hlv_outB, hlu_outB, hlv_outA,
      h_u_leaf, h_u_nontriv, h_v_leaf }

/-- `(D3)` Case 2b/2c/2d: `t_v` even, `t_u` even, and `2 ≤ t_u ∨ 2 ≤ t_v`. -/
private theorem prove_D3_case2bc {n : Nat} (_hn : 4 ≤ n) {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    {u v : Fin n} (huv : G.adj u v) (ctx : D3Ctx G u v)
    (htv_even : (nontrivNeighborsEdge G v u).length % 2 = 0)
    (htu_even : (nontrivNeighborsEdge G u v).length % 2 = 0)
    (h2_or : 2 ≤ (nontrivNeighborsEdge G u v).length ∨ 2 ≤ (nontrivNeighborsEdge G v u).length) :
    Fs1 G v + Fs2 G u v ≥ alpha G := by
      let lu := leafNeighborsEdge G u v
      let lv := leafNeighborsEdge G v u
      let Au := nontrivNeighborsEdge G u v
      let Bv := nontrivNeighborsEdge G v u
      let Sv₀ := initCfg (singleton v)
      have huv_ne := ctx.huv_ne
      have hAu_cs : ∀ a ∈ Au, G.adj u a ∧ 2 ≤ G.deg a := ctx.hAu_cs
      have hBv_cs : ∀ b ∈ Bv, G.adj v b ∧ 2 ≤ G.deg b := ctx.hBv_cs
      have hSv0_v : Sv₀ v = false := ctx.hSv0_v
      have hSv0_u : Sv₀ u = true := ctx.hSv0_u
      have hSv0_Au : ∀ a ∈ Au, ∀ x, comp G u a x = true → Sv₀ x = true := ctx.hSv0_Au
      have hSv0_Bv : ∀ b ∈ Bv, ∀ x, comp G v b x = true → Sv₀ x = true := ctx.hSv0_Bv
      have hSv0_lu : ∀ l ∈ lu, Sv₀ l = true := ctx.hSv0_lu
      have hSv0_lv : ∀ l ∈ lv, Sv₀ l = true := ctx.hSv0_lv
      have hu_outB : inComps G v Bv u = false := ctx.hu_outB
      have hv_outA : inComps G u Au v = false := ctx.hv_outA
      have hAu_disj_Bv : ∀ x, inComps G u Au x = true → inComps G v Bv x = false := ctx.hAu_disj_Bv
      have hBv_disj_Au : ∀ x, inComps G v Bv x = true → inComps G u Au x = false := ctx.hBv_disj_Au
      have hlu_outA : ∀ l ∈ lu, inComps G u Au l = false := ctx.hlu_outA
      have hlv_outB : ∀ l ∈ lv, inComps G v Bv l = false := ctx.hlv_outB
      have hlu_outB : ∀ l ∈ lu, inComps G v Bv l = false := ctx.hlu_outB
      have hlv_outA : ∀ l ∈ lv, inComps G u Au l = false := ctx.hlv_outA
      have h_u_leaf := ctx.h_u_leaf
      have hD2 := prove_D2 _hn hT ih u v huv
      have halpha_edge := alpha_le_at_edge hT huv
      by_cases htu_2 : 2 ≤ Au.length
      · -- Subcase 2b/2d (`t_u ≥ 2` even, `t_v` even): `apply_G2_even_tail` on `Au` + `pairEven_two_runs` on `Bv`
        obtain ⟨a₁, a₂, restA, hAu_eq⟩ := exists_two_of_len_ge_two htu_2
        have hndAu : (a₁ :: a₂ :: restA).Nodup := by rw [← hAu_eq]; exact nodup_nontrivNeighborsEdge G u v
        have hrestA_even : restA.length % 2 = 0 := by
          have : Au.length = restA.length + 2 := by rw [hAu_eq]; simp
          dsimp only [Au] at htu_even this; omega
        have hAu_cs' : ∀ a ∈ a₁ :: a₂ :: restA, G.adj u a ∧ 2 ≤ G.deg a :=
          fun a ha => hAu_cs a (hAu_eq ▸ ha)
        obtain ⟨S1A, S1B, cuA, cuB, hr1A, hr1B, hSA1_u, hSB1_u, hOut1, hIn1A, hIn1B,
          hVal1A, hVal1B, hMatch1A, hMatch1B, hSum1⟩ :=
          apply_G2_even_tail hT ih (G.symm huv) hndAu hrestA_even hAu_cs'
            Sv₀ hSv0_v hSv0_u (fun a ha x hx => hSv0_Au a (hAu_eq ▸ ha) x hx)
        have hIn1A' : ∀ x, inAnyComp cuA x = inComps G u Au x := fun x => by rw [hIn1A x, hAu_eq]
        have hIn1B' : ∀ x, inAnyComp cuB x = inComps G u Au x := fun x => by rw [hIn1B x, hAu_eq]
        have hOut1A' : ∀ x, inComps G u Au x = false → x ≠ u → S1A x = Sv₀ x := fun x hx hxu =>
          (hOut1 x hxu (hAu_eq ▸ hx)).1
        have hOut1B' : ∀ x, inComps G u Au x = false → x ≠ u → S1B x = Sv₀ x := fun x hx hxu =>
          (hOut1 x hxu (hAu_eq ▸ hx)).2
        have hv_ne_u : v ≠ u := huv_ne.symm
        have hSA1_v : S1A v = false := (hOut1A' v hv_outA hv_ne_u).trans hSv0_v
        have hSB1_v : S1B v = false := (hOut1B' v hv_outA hv_ne_u).trans hSv0_v
        have hBv_fullA : ∀ b ∈ Bv, ∀ x, comp G v b x = true → S1A x = true := fun b hb x hx => by
          have hinB : inComps G v Bv x = true := (inComps_iff G v Bv x).mpr ⟨b, hb, hx⟩
          have hxu : x ≠ u := fun h => by rw [h, hu_outB] at hinB; exact Bool.noConfusion hinB
          exact (hOut1A' x (hBv_disj_Au x hinB) hxu).trans (hSv0_Bv b hb x hx)
        have hBv_fullB : ∀ b ∈ Bv, ∀ x, comp G v b x = true → S1B x = true := fun b hb x hx => by
          have hinB : inComps G v Bv x = true := (inComps_iff G v Bv x).mpr ⟨b, hb, hx⟩
          have hxu : x ≠ u := fun h => by rw [h, hu_outB] at hinB; exact Bool.noConfusion hinB
          exact (hOut1B' x (hBv_disj_Au x hinB) hxu).trans (hSv0_Bv b hb x hx)
        obtain ⟨S2A, S2B, cvA, cvB, hr2A, hr2B, hOut2, hIn2A, hIn2B,
          hVal2A, hVal2B, hMatch2A, hMatch2B, hSum2⟩ :=
          pairEven_two_runs hT v Bv (nodup_nontrivNeighborsEdge G v u) htv_even
            (fun b hb => (hBv_cs b hb).1) (ihPairedList hT ih hBv_cs)
            S1A S1B hSA1_v hSB1_v hBv_fullA hBv_fullB
        have hA := edge_combine_bound hT huv (hr1A.trans hr2A) cuA cvA hVal1A hVal2A hIn1A' hIn2A
          (fun d hd a => by
            have hmem : inComps G u Au (d.emb.toFun a) = true := by
              rw [← hIn1A']; simp only [inAnyComp, List.any_eq_true]; exact ⟨d, hd, d.emb.inSet_toFun a⟩
            rw [(hOut2 _ (hAu_disj_Bv _ hmem)).1]; exact hMatch1A d hd a)
          hMatch2A
          (by rw [(hOut2 u hu_outB).1, hSA1_u]) (by rw [(hOut2 v (inComps_r_false G v Bv)).1, hSA1_v])
          (fun l hl => by
            have hne : l ≠ u := (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm
            rw [(hOut2 l (hlu_outB l hl)).1, hOut1A' l (hlu_outA l hl) hne, hSv0_lu l hl])
          (fun l hl => by
            have hne : l ≠ u := (mem_leafNeighborsEdge.mp hl).2.2
            rw [(hOut2 l (hlv_outB l hl)).1, hOut1A' l (hlv_outA l hl) hne, hSv0_lv l hl])
        have hB := edge_combine_bound hT huv (hr1B.trans hr2B) cuB cvB hVal1B hVal2B hIn1B' hIn2B
          (fun d hd a => by
            have hmem : inComps G u Au (d.emb.toFun a) = true := by
              rw [← hIn1B']; simp only [inAnyComp, List.any_eq_true]; exact ⟨d, hd, d.emb.inSet_toFun a⟩
            rw [(hOut2 _ (hAu_disj_Bv _ hmem)).2]; exact hMatch1B d hd a)
          hMatch2B
          (by rw [(hOut2 u hu_outB).2, hSB1_u]) (by rw [(hOut2 v (inComps_r_false G v Bv)).2, hSB1_v])
          (fun l hl => by
            have hne : l ≠ u := (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm
            rw [(hOut2 l (hlu_outB l hl)).2, hOut1B' l (hlu_outA l hl) hne, hSv0_lu l hl])
          (fun l hl => by
            have hne : l ≠ u := (mem_leafNeighborsEdge.mp hl).2.2
            rw [(hOut2 l (hlv_outB l hl)).2, hOut1B' l (hlv_outA l hl) hne, hSv0_lv l hl])
        rw [← hAu_eq, sumNat_map_add_one] at hSum1
        rw [sumNat_map_add_one] at hSum2
        dsimp only [lu, lv, Au, Bv, Fs1, Fs2] at *
        by_cases h0 : (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0 <;>
          simp only [h0, ↓reduceIte] at halpha_edge <;> omega
      · -- `t_u = 0` (`Au = []`)
        have htu_zero : Au.length = 0 := by dsimp only [Au] at htu_even htu_2 ⊢; omega
        have hAu_nil : Au = [] := List.eq_nil_of_length_eq_zero htu_zero
        have htv_2 : 2 ≤ Bv.length := by dsimp only [Au, Bv] at h2_or htu_2 ⊢; omega
        revert htv_2; exact fun htv_2 => by
          obtain ⟨b₁, b₂, restB, hBv_eq⟩ := exists_two_of_len_ge_two htv_2
          have hndBv : (b₁ :: b₂ :: restB).Nodup := by rw [← hBv_eq]; exact nodup_nontrivNeighborsEdge G v u
          have hrestB_even : restB.length % 2 = 0 := by
            have : Bv.length = restB.length + 2 := by rw [hBv_eq]; simp
            dsimp only [Bv] at htv_even this; omega
          have hBv_cs' : ∀ b ∈ b₁ :: b₂ :: restB, G.adj v b ∧ 2 ≤ G.deg b :=
            fun b hb => hBv_cs b (hBv_eq ▸ hb)
          by_cases hlu_zero : lu.length = 0
          · -- `u` is a leaf at `v` (`G.deg u = 1`) -> G1 pair `Bv` at vertex `v`
            have hu_deg1 : G.deg u = 1 := by
              by_cases hd2 : 2 ≤ G.deg u
              · exfalso; have hp := leafNeighborsEdge_add_nontriv_pos huv hd2
                dsimp only [lu, Au] at hlu_zero htu_zero; omega
              · have := deg_pos_of_adj huv; omega
            obtain ⟨hiffL, hiffB, hlenL, hsumB⟩ := h_u_leaf hu_deg1
            have halpha_v := alpha_eq_at_vertex_of_leaves hT v (by omega)
            obtain ⟨SA, SB, compsA, compsB, hrA, hrB, hOut, hInA, hInB,
              hValA, hValB, hMA, hMB, hSum⟩ :=
              pairEven_sum_bound hT v Bv (nodup_nontrivNeighborsEdge G v u) htv_even
                (fun b hb => (hBv_cs b hb).1) (ihPairedList hT ih hBv_cs) Sv₀ hSv0_v hSv0_Bv
            have hInA' : ∀ x, inAnyComp compsA x = inComps G v (nontrivNeighbors G v) x := fun x => by
              rw [hInA x]; refine Bool.eq_iff_iff.mpr ?_; simp only [inComps_iff]; constructor
              · rintro ⟨b, hb, hxb⟩; exact ⟨b, (hiffB b).mpr hb, hxb⟩
              · rintro ⟨b, hb, hxb⟩; exact ⟨b, (hiffB b).mp hb, hxb⟩
            have hInB' : ∀ x, inAnyComp compsB x = inComps G v (nontrivNeighbors G v) x := fun x => by
              rw [hInB x]; refine Bool.eq_iff_iff.mpr ?_; simp only [inComps_iff]; constructor
              · rintro ⟨b, hb, hxb⟩; exact ⟨b, (hiffB b).mpr hb, hxb⟩
              · rintro ⟨b, hb, hxb⟩; exact ⟨b, (hiffB b).mp hb, hxb⟩
            have hLA : ∀ l ∈ leafNeighbors G v, SA l = true := fun l hl => by
              rcases List.mem_cons.mp ((hiffL l).mp hl) with rfl | hlv'
              · rw [(hOut l hu_outB).1]; exact hSv0_u
              · rw [(hOut l (hlv_outB l hlv')).1]; exact hSv0_lv l hlv'
            have hLB : ∀ l ∈ leafNeighbors G v, SB l = true := fun l hl => by
              rcases List.mem_cons.mp ((hiffL l).mp hl) with rfl | hlv'
              · rw [(hOut l hu_outB).2]; exact hSv0_u
              · rw [(hOut l (hlv_outB l hlv')).2]; exact hSv0_lv l hlv'
            have hA := vertex_combine_bound hT hrA compsA hValA hInA' hMA
              (by rw [(hOut v (inComps_r_false G v Bv)).1, hSv0_v]) hLA
            have hB := vertex_combine_bound hT hrB compsB hValB hInB' hMB
              (by rw [(hOut v (inComps_r_false G v Bv)).2, hSv0_v]) hLB
            rw [sumNat_map_add_one] at hSum
            dsimp only [lv, Bv, Fs1, Fs2] at *
            omega
          · -- `s_u ≥ 1`, `t_v ≥ 2` even -> `apply_G3_even_tail`!
            have hlu_ne : lu ≠ [] := by intro h; rw [h] at hlu_zero; exact hlu_zero rfl
            obtain ⟨x₁, _, hlu_eq⟩ := List.exists_cons_of_ne_nil hlu_ne
            have hx1_info := mem_leafNeighborsEdge.mp (hlu_eq ▸ List.mem_cons_self)
            obtain ⟨SA, SB, cvA, cvB, hrA, hrB, hSAu, hSBu, hSAv, hSBv, hOut, hInA, hInB,
              hValA, hValB, hMA, hMB, hSum⟩ :=
              apply_G3_even_tail hT ih huv hx1_info.1 hx1_info.2.2 hndBv hrestB_even hBv_cs'
                (fun b hb => (mem_nontrivNeighborsEdge.mp (hBv_eq ▸ hb)).2.2)
                Sv₀ hSv0_v hSv0_u (hSv0_lu x₁ (hlu_eq ▸ List.mem_cons_self))
                (fun b hb z hz => hSv0_Bv b (hBv_eq ▸ hb) z hz)
            have hInA' : ∀ x, inAnyComp cvA x = inComps G v Bv x := fun x => by rw [hInA x, hBv_eq]
            have hInB' : ∀ x, inAnyComp cvB x = inComps G v Bv x := fun x => by rw [hInB x, hBv_eq]
            have hIA_nil : ∀ x, inAnyComp ([] : List (CompData G)) x = inComps G u Au x := fun x => by
              rw [hAu_nil]; rfl
            have hA := edge_combine_bound hT huv hrA [] cvA CompListValid.nil hValA hIA_nil hInA'
              (fun _ h => by simp at h) hMA hSAu hSAv
              (fun l hl => by
                have hne : l ≠ u := (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm
                have hne_v : l ≠ v := (mem_leafNeighborsEdge.mp hl).2.2
                rw [(hOut l hne hne_v (hBv_eq ▸ hlu_outB l hl)).1, hSv0_lu l hl])
              (fun l hl => by
                have hne : l ≠ u := (mem_leafNeighborsEdge.mp hl).2.2
                have hne_v : l ≠ v := (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm
                rw [(hOut l hne hne_v (hBv_eq ▸ hlv_outB l hl)).1, hSv0_lv l hl])
            have hB := edge_combine_bound hT huv hrB [] cvB CompListValid.nil hValB hIA_nil hInB'
              (fun _ h => by simp at h) hMB hSBu hSBv
              (fun l hl => by
                have hne : l ≠ u := (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm
                have hne_v : l ≠ v := (mem_leafNeighborsEdge.mp hl).2.2
                rw [(hOut l hne hne_v (hBv_eq ▸ hlu_outB l hl)).2, hSv0_lu l hl])
              (fun l hl => by
                have hne : l ≠ u := (mem_leafNeighborsEdge.mp hl).2.2
                have hne_v : l ≠ v := (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm
                rw [(hOut l hne hne_v (hBv_eq ▸ hlv_outB l hl)).2, hSv0_lv l hl])
            rw [sumNat_map_add_one] at hSum
            have hBv_sum : sumNat (Bv.map (fun b => alpha (induceGraph G (comp G v b)))) =
                alpha (induceGraph G (comp G v b₁)) + alpha (induceGraph G (comp G v b₂)) +
                sumNat (restB.map (fun b => alpha (induceGraph G (comp G v b)))) := by
              rw [hBv_eq]; simp only [List.map_cons, sumNat_cons]; omega
            simp only [List.map_nil, sumNat_nil, Nat.add_zero] at hA hB
            dsimp only [lu, lv, Au, Bv, Fs1, Fs2] at *
            rw [hAu_nil] at halpha_edge
            simp only [List.map_nil, sumNat_nil, Nat.add_zero] at halpha_edge
            by_cases h0 : (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0 <;>
              simp only [h0, ↓reduceIte] at halpha_edge <;> omega

/-- `(D3)` Subcase 2a: `t_u = 0` and `t_v = 0` (`4 ≤ n`). -/
private theorem prove_D3_case2a {n : Nat} (hn : 4 ≤ n) {G : SimpleGraph n} (hT : IsTree G)
    (_ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    {u v : Fin n} (huv : G.adj u v) (ctx : D3Ctx G u v)
    (htu_zero : (nontrivNeighborsEdge G u v).length = 0)
    (htv_zero : (nontrivNeighborsEdge G v u).length = 0) :
    Fs1 G v + Fs2 G u v ≥ alpha G := by
          let lu := leafNeighborsEdge G u v
          let lv := leafNeighborsEdge G v u
          let Au := nontrivNeighborsEdge G u v
          let Bv := nontrivNeighborsEdge G v u
          let Sv₀ := initCfg (singleton v)
          let Sp₀ := initCfg (pair u v)
          have huv_ne := ctx.huv_ne
          have hSv0_v : Sv₀ v = false := ctx.hSv0_v
          have hSv0_u : Sv₀ u = true := ctx.hSv0_u
          have hSv0_lu : ∀ l ∈ lu, Sv₀ l = true := ctx.hSv0_lu
          have hSv0_lv : ∀ l ∈ lv, Sv₀ l = true := ctx.hSv0_lv
          have hSp0_u : Sp₀ u = false := ctx.hSp0_u
          have hSp0_v : Sp₀ v = false := ctx.hSp0_v
          have hSp0_lu : ∀ l ∈ lu, Sp₀ l = true := ctx.hSp0_lu
          have hSp0_lv : ∀ l ∈ lv, Sp₀ l = true := ctx.hSp0_lv
          have h_u_leaf := ctx.h_u_leaf
          have halpha_edge := alpha_le_at_edge hT huv
          have hAu_nil : Au = [] := List.eq_nil_of_length_eq_zero htu_zero
          have hBv_nil : Bv = [] := List.eq_nil_of_length_eq_zero htv_zero
          by_cases hlu_zero : lu.length = 0
          · have hlu_nil : lu = [] := List.eq_nil_of_length_eq_zero hlu_zero
            have hu_deg1 : G.deg u = 1 := by
              by_cases hd2 : 2 ≤ G.deg u
              · exfalso; have hp := leafNeighborsEdge_add_nontriv_pos huv hd2
                dsimp only [lu, Au] at hlu_zero htu_zero; omega
              · have := deg_pos_of_adj huv; omega
            have hlv_pos : 1 ≤ lv.length := by
              by_cases hlz : lv.length = 0
              · exfalso
                have hall : ∀ x : Fin n, x = u ∨ x = v := by
                  intro x
                  rcases comp_edge_cover hT huv x with hxu | hxv
                  · by_cases hxu' : x = u
                    · exact Or.inl hxu'
                    · obtain ⟨a, hua, hxa⟩ := comp_cover hT hxu'
                      have hav : a ≠ v := fun h => comp_edge_disjoint hT huv x ⟨hxu, h ▸ hxa⟩
                      have hda := deg_pos_of_adj (G.symm hua)
                      by_cases hd1 : G.deg a = 1
                      · have hm : a ∈ lu := mem_leafNeighborsEdge.mpr ⟨hua, hd1, hav⟩
                        rw [hlu_nil] at hm; simp at hm
                      · have hm : a ∈ Au := mem_nontrivNeighborsEdge.mpr ⟨hua, by omega, hav⟩
                        rw [hAu_nil] at hm; simp at hm
                  · by_cases hxv' : x = v
                    · exact Or.inr hxv'
                    · obtain ⟨b, hvb, hxb⟩ := comp_cover hT hxv'
                      have hbu : b ≠ u := fun h => comp_edge_disjoint hT huv x ⟨h ▸ hxb, hxv⟩
                      have hdb := deg_pos_of_adj (G.symm hvb)
                      by_cases hd1 : G.deg b = 1
                      · have hm : b ∈ lv := mem_leafNeighborsEdge.mpr ⟨hvb, hd1, hbu⟩
                        rw [List.eq_nil_of_length_eq_zero hlz] at hm; simp at hm
                      · have hm : b ∈ Bv := mem_nontrivNeighborsEdge.mpr ⟨hvb, by omega, hbu⟩
                        rw [hBv_nil] at hm; simp at hm
                have hcnt : n ≤ 2 := by
                  have hsub : ∀ x ∈ List.finRange n, (decide (x = u) || decide (x = v)) = true := by
                    intro x _; rcases hall x with rfl | rfl <;> simp
                  have hlen : n = (List.finRange n).length := (List.length_finRange).symm
                  have hc : (List.finRange n).length = (List.finRange n).countP (fun x => decide (x = u) || decide (x = v)) := by
                    rw [List.countP_eq_length.mpr hsub]
                  have hc1 := countP_singleton_eq_one u
                  have hc2 := countP_singleton_eq_one v
                  have hm : (List.finRange n).countP (fun x => decide (x = u) || decide (x = v)) ≤
                      (List.finRange n).countP (fun x => decide (x = u)) +
                      (List.finRange n).countP (fun x => decide (x = v)) := by
                    clear hall hsub hlen hc hc1 hc2
                    induction List.finRange n with
                    | nil => simp
                    | cons z zs ih' =>
                      simp only [List.countP_cons]
                      by_cases hzu : z = u <;> by_cases hzv : z = v <;> simp_all <;> omega
                  omega
                omega
              · omega
            obtain ⟨hiffL, hiffB, hlenL, hsumB⟩ := h_u_leaf hu_deg1
            have halpha_v := alpha_eq_at_vertex_of_leaves hT v (by omega)
            have hBv_empty : nontrivNeighbors G v = [] := by
              cases h : nontrivNeighbors G v with
              | nil => rfl
              | cons b _ =>
                have := (hiffB b).mp (h ▸ List.mem_cons_self)
                dsimp only [Bv] at hBv_nil; rw [hBv_nil] at this; simp at this
            have hLA : ∀ l ∈ leafNeighbors G v, Sv₀ l = true := fun l hl => by
              rcases List.mem_cons.mp ((hiffL l).mp hl) with rfl | hlv'
              · exact hSv0_u
              · exact hSv0_lv l hlv'
            have hA := vertex_combine_bound hT (Reach.refl Sv₀) [] CompListValid.nil
              (fun x => by rw [hBv_empty]; rfl) (fun _ h => by simp at h) hSv0_v hLA
            rw [hBv_empty] at halpha_v
            simp only [List.map_nil, sumNat_nil, Nat.add_zero] at hA halpha_v
            dsimp only [Fs1] at hA ⊢
            omega
          · -- `1 ≤ lu.length`, `Au = [], Bv = []`
            have hlu_pos : 1 ≤ lu.length := by omega
            by_cases hlv_zero : lv.length = 0
            · -- Star centered at `u` (`v` leaf, `2 ≤ lu.length`)
              have hlv_nil : lv = [] := List.eq_nil_of_length_eq_zero hlv_zero
              have hlu_2 : 2 ≤ lu.length := by
                by_cases h2 : 2 ≤ lu.length
                · exact h2
                · exfalso
                  have hlu_eq1 : lu.length = 1 := by omega
                  obtain ⟨l₁, hlu_eq⟩ := exists_eq_singleton_of_len_one hlu_eq1
                  have hall : ∀ x : Fin n, x = u ∨ x = v ∨ x = l₁ := by
                    intro x
                    rcases comp_edge_cover hT huv x with hxu | hxv
                    · by_cases hxu' : x = u
                      · exact Or.inl hxu'
                      · obtain ⟨a, hua, hxa⟩ := comp_cover hT hxu'
                        have hav : a ≠ v := fun h => comp_edge_disjoint hT huv x ⟨hxu, h ▸ hxa⟩
                        have hda := deg_pos_of_adj (G.symm hua)
                        by_cases hd1 : G.deg a = 1
                        · have hm : a ∈ lu := mem_leafNeighborsEdge.mpr ⟨hua, hd1, hav⟩
                          rw [hlu_eq] at hm
                          have ha_eq := List.mem_singleton.mp hm
                          subst ha_eq
                          exact Or.inr (Or.inr (comp_eq_singleton_of_deg_one hua hd1 x hxa))
                        · have hm : a ∈ Au := mem_nontrivNeighborsEdge.mpr ⟨hua, by omega, hav⟩
                          rw [hAu_nil] at hm; simp at hm
                    · by_cases hxv' : x = v
                      · exact Or.inr (Or.inl hxv')
                      · obtain ⟨b, hvb, hxb⟩ := comp_cover hT hxv'
                        have hbu : b ≠ u := fun h => comp_edge_disjoint hT huv x ⟨h ▸ hxb, hxv⟩
                        have hdb := deg_pos_of_adj (G.symm hvb)
                        by_cases hd1 : G.deg b = 1
                        · have hm : b ∈ lv := mem_leafNeighborsEdge.mpr ⟨hvb, hd1, hbu⟩
                          rw [hlv_nil] at hm; simp at hm
                        · have hm : b ∈ Bv := mem_nontrivNeighborsEdge.mpr ⟨hvb, by omega, hbu⟩
                          rw [hBv_nil] at hm; simp at hm
                  have hcnt : n ≤ 3 := by
                    have hsub : ∀ x ∈ List.finRange n, (decide (x = u) || decide (x = v) || decide (x = l₁)) = true := by
                      intro x _; rcases hall x with rfl | rfl | rfl <;> simp
                    have hlen : n = (List.finRange n).length := (List.length_finRange).symm
                    have hc : (List.finRange n).length = (List.finRange n).countP (fun x => decide (x = u) || decide (x = v) || decide (x = l₁)) := by
                      rw [List.countP_eq_length.mpr hsub]
                    have hc1 := countP_singleton_eq_one u
                    have hc2 := countP_singleton_eq_one v
                    have hc3 := countP_singleton_eq_one l₁
                    have hm : (List.finRange n).countP (fun x => decide (x = u) || decide (x = v) || decide (x = l₁)) ≤
                        (List.finRange n).countP (fun x => decide (x = u)) +
                        (List.finRange n).countP (fun x => decide (x = v)) +
                        (List.finRange n).countP (fun x => decide (x = l₁)) := by
                      clear hall hsub hlen hc hc1 hc2 hc3
                      induction List.finRange n with
                      | nil => simp
                      | cons z zs ih' =>
                        simp only [List.countP_cons]
                        by_cases hzu : z = u <;> by_cases hzv : z = v <;> by_cases hzl : z = l₁ <;> simp_all <;> omega
                    omega
                  omega
              have hP := edge_combine_bound hT huv (Reach.refl Sp₀) [] [] CompListValid.nil CompListValid.nil
                (fun _ => by dsimp only [Au] at hAu_nil; rw [hAu_nil]; rfl)
                (fun _ => by dsimp only [Bv] at hBv_nil; rw [hBv_nil]; rfl)
                (fun _ h => by simp at h) (fun _ h => by simp at h)
                hSp0_u hSp0_v hSp0_lu hSp0_lv
              have hlu_ne : lu ≠ [] := by intro h; rw [h] at hlu_pos; simp at hlu_pos
              obtain ⟨l₁, lu', hlu_eq⟩ := List.exists_cons_of_ne_nil hlu_ne
              have hl1_mem : l₁ ∈ lu := hlu_eq ▸ List.mem_cons_self
              have hl1_info := mem_leafNeighborsEdge.mp hl1_mem
              let Sv₁ := moveCfg Sv₀ l₁ u v
              have hr1 : Reach G Sv₀ Sv₁ :=
                (Reach.refl Sv₀).move l₁ u v (G.symm hl1_info.1) huv (hSv0_lu l₁ hl1_mem) hSv0_u hSv0_v
              have hv_deg1 : G.deg v = 1 := by
                by_cases hd2 : 2 ≤ G.deg v
                · exfalso; have hp := leafNeighborsEdge_add_nontriv_pos (G.symm huv) hd2
                  dsimp only [lv, Bv] at hlv_zero htv_zero; omega
                · have := deg_pos_of_adj (G.symm huv); omega
              have hSv1_u : Sv₁ u = false := moveCfg_y Sv₀ (G.ne_of_adj hl1_info.1).symm
              have hSv1_v : Sv₁ v = true := moveCfg_z Sv₀ hl1_info.2.2 huv_ne
              have hnd_lu' : lu'.Nodup := (List.nodup_cons.mp (by rw [← hlu_eq]; exact nodup_leafNeighborsEdge G u v)).2
              have hl1_not_lu' : l₁ ∉ lu' := (List.nodup_cons.mp (by rw [← hlu_eq]; exact nodup_leafNeighborsEdge G u v)).1
              have hv_not_lu' : v ∉ lu' := fun h => (mem_leafNeighborsEdge.mp (hlu_eq ▸ List.mem_cons_of_mem _ h)).2.2 rfl
              have hV := edge_pegs_combine_bound hT huv hr1 [] [] CompListValid.nil CompListValid.nil
                (fun _ => by dsimp only [Au] at hAu_nil; rw [hAu_nil]; rfl)
                (fun _ => by dsimp only [Bv] at hBv_nil; rw [hBv_nil]; rfl)
                (fun _ h => by simp at h) (fun _ h => by simp at h)
                (fun _ h => Bool.noConfusion (hSv1_u.symm.trans h))
                (fun y _ hvy => by
                  obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff v).mp hv_deg1
                  have hyu : y = u := huniq y hvy |>.trans (huniq u (G.symm huv)).symm
                  subst hyu; exact ⟨hSv1_u, by simp [inAnyComp]⟩)
                (v :: lu') (List.nodup_cons.mpr ⟨hv_not_lu', hnd_lu'⟩)
                (fun p hp => by
                  refine ⟨by simp [inAnyComp], ?_⟩
                  rcases List.mem_cons.mp hp with rfl | hpl
                  · exact hSv1_v
                  · have hp_lu : p ∈ lu := hlu_eq ▸ List.mem_cons_of_mem _ hpl
                    have hpl1 : p ≠ l₁ := fun h => hl1_not_lu' (h ▸ hpl)
                    have hpu : p ≠ u := (G.ne_of_adj (mem_leafNeighborsEdge.mp hp_lu).1).symm
                    have hpv : p ≠ v := (mem_leafNeighborsEdge.mp hp_lu).2.2
                    dsimp [Sv₁]; rw [moveCfg_other Sv₀ hpl1 hpu hpv, hSv0_lu p hp_lu])
              simp only [List.length_cons, List.map_nil, sumNat_nil, Nat.add_zero] at hP hV
              have hlu_len : lu.length = lu'.length + 1 := by rw [hlu_eq]; simp
              dsimp only [Au, Bv] at hAu_nil hBv_nil
              rw [hAu_nil, hBv_nil] at halpha_edge
              simp only [List.map_nil, sumNat_nil, Nat.add_zero] at halpha_edge
              dsimp only [lu, lv, Fs1, Fs2] at *
              by_cases h0 : (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0 <;>
                simp only [h0, ↓reduceIte] at halpha_edge <;> omega
            · -- Double star (`1 ≤ lu.length`, `1 ≤ lv.length`)
              have hP := edge_combine_bound hT huv (Reach.refl Sp₀) [] [] CompListValid.nil CompListValid.nil
                (fun _ => by dsimp only [Au] at hAu_nil; rw [hAu_nil]; rfl)
                (fun _ => by dsimp only [Bv] at hBv_nil; rw [hBv_nil]; rfl)
                (fun _ h => by simp at h) (fun _ h => by simp at h)
                hSp0_u hSp0_v hSp0_lu hSp0_lv
              simp only [List.map_nil, sumNat_nil, Nat.add_zero] at hP
              dsimp only [Au, Bv] at hAu_nil hBv_nil
              rw [hAu_nil, hBv_nil] at halpha_edge
              simp only [List.map_nil, sumNat_nil, Nat.add_zero] at halpha_edge
              dsimp only [lu, lv, Fs2] at hP halpha_edge hlu_zero hlv_zero ⊢
              by_cases h0 : (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0 <;>
                simp only [h0, ↓reduceIte] at halpha_edge <;> omega

/-- `(D3)` Subcases 3a & 3b: `t_v` even, `t_u` odd, and `2 ≤ t_v ∨ s_v = 0`. -/
private theorem prove_D3_case3_ab {n : Nat} (hn : 4 ≤ n) {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    {u v : Fin n} (huv : G.adj u v) (ctx : D3Ctx G u v)
    (htv_even : (nontrivNeighborsEdge G v u).length % 2 = 0)
    (htu_odd : (nontrivNeighborsEdge G u v).length % 2 = 1)
    (h3ab_or : 2 ≤ (nontrivNeighborsEdge G v u).length ∨ (leafNeighborsEdge G v u).length = 0) :
    Fs1 G v + Fs2 G u v ≥ alpha G := by
      let lu := leafNeighborsEdge G u v
      let lv := leafNeighborsEdge G v u
      let Au := nontrivNeighborsEdge G u v
      let Bv := nontrivNeighborsEdge G v u
      let Sv₀ := initCfg (singleton v)
      have huv_ne := ctx.huv_ne
      have hAu_cs : ∀ a ∈ Au, G.adj u a ∧ 2 ≤ G.deg a := ctx.hAu_cs
      have hBv_cs : ∀ b ∈ Bv, G.adj v b ∧ 2 ≤ G.deg b := ctx.hBv_cs
      have hSv0_v : Sv₀ v = false := ctx.hSv0_v
      have hSv0_u : Sv₀ u = true := ctx.hSv0_u
      have hSv0_Au : ∀ a ∈ Au, ∀ x, comp G u a x = true → Sv₀ x = true := ctx.hSv0_Au
      have hSv0_Bv : ∀ b ∈ Bv, ∀ x, comp G v b x = true → Sv₀ x = true := ctx.hSv0_Bv
      have hSv0_lu : ∀ l ∈ lu, Sv₀ l = true := ctx.hSv0_lu
      have hSv0_lv : ∀ l ∈ lv, Sv₀ l = true := ctx.hSv0_lv
      have hv_outA : inComps G u Au v = false := ctx.hv_outA
      have hlu_outA : ∀ l ∈ lu, inComps G u Au l = false := ctx.hlu_outA
      have hlv_outB : ∀ l ∈ lv, inComps G v Bv l = false := ctx.hlv_outB
      have hlu_outB : ∀ l ∈ lu, inComps G v Bv l = false := ctx.hlu_outB
      have hlv_outA : ∀ l ∈ lv, inComps G u Au l = false := ctx.hlv_outA
      have h_v_leaf := ctx.h_v_leaf
      have hD2 := prove_D2 hn hT ih u v huv
      have hP3 := prove_P3 hn hT ih v
      have halpha_edge := alpha_le_at_edge hT huv
      have hAu_ne : Au ≠ [] := by intro h; dsimp only [Au] at h; rw [h] at htu_odd; simp at htu_odd
      obtain ⟨a₁, restA, hAu_eq⟩ := List.exists_cons_of_ne_nil hAu_ne
      have hndAu : (a₁ :: restA).Nodup := by rw [← hAu_eq]; exact nodup_nontrivNeighborsEdge G u v
      have hrestA_even : restA.length % 2 = 0 := by
        have : Au.length = restA.length + 1 := by rw [hAu_eq]; simp
        dsimp only [Au] at htu_odd this; omega
      have hAu_cs' : ∀ a ∈ a₁ :: restA, G.adj u a ∧ 2 ≤ G.deg a :=
        fun a ha => hAu_cs a (hAu_eq ▸ ha)
      have ha1_info := hAu_cs' a₁ List.mem_cons_self
      by_cases htv_2 : 2 ≤ Bv.length
      · -- Subcase 3a: `t_v ≥ 2` even, `t_u ≥ 1` odd -> `apply_G4_even_odd` (`v` even, `u` odd)
        obtain ⟨b₁, b₂, restB, hBv_eq⟩ := exists_two_of_len_ge_two htv_2
        have hndBv : (b₁ :: b₂ :: restB).Nodup := by rw [← hBv_eq]; exact nodup_nontrivNeighborsEdge G v u
        have hrestB_even : restB.length % 2 = 0 := by
          have : Bv.length = restB.length + 2 := by rw [hBv_eq]; simp
          dsimp only [Bv] at htv_even this; omega
        have hBv_cs' : ∀ b ∈ b₁ :: b₂ :: restB, G.adj v b ∧ 2 ≤ G.deg b :=
          fun b hb => hBv_cs b (hBv_eq ▸ hb)
        obtain ⟨SA, SB, cvA, cvB, cuA, cuB, hrA, hrB, hSAv, hSBv, hSAu, hSBu, hOut,
          hInVA, hInVB, hInUA, hInUB, hValVA, hValVB, hValUA, hValUB, hMVA, hMVB, hMUA, hMUB, hSum⟩ :=
          apply_G4_even_odd hT ih (G.symm huv) hndBv hndAu hrestB_even hrestA_even hBv_cs' hAu_cs'
            (fun b hb => (mem_nontrivNeighborsEdge.mp (hBv_eq ▸ hb)).2.2)
            (fun a ha => (mem_nontrivNeighborsEdge.mp (hAu_eq ▸ ha)).2.2)
            Sv₀ hSv0_v hSv0_u
            (fun b hb z hz => hSv0_Bv b (hBv_eq ▸ hb) z hz)
            (fun a ha z hz => hSv0_Au a (hAu_eq ▸ ha) z hz)
        have hInUA' : ∀ x, inAnyComp cuA x = inComps G u Au x := fun x => by rw [hInUA x, hAu_eq]
        have hInUB' : ∀ x, inAnyComp cuB x = inComps G u Au x := fun x => by rw [hInUB x, hAu_eq]
        have hInVA' : ∀ x, inAnyComp cvA x = inComps G v Bv x := fun x => by rw [hInVA x, hBv_eq]
        have hInVB' : ∀ x, inAnyComp cvB x = inComps G v Bv x := fun x => by rw [hInVB x, hBv_eq]
        have hA := edge_combine_bound hT huv hrA cuA cvA hValUA hValVA hInUA' hInVA' hMUA hMVA hSAu hSAv
          (fun l hl => by
            have hne : l ≠ u := (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm
            rw [(hOut l hne (hBv_eq ▸ hlu_outB l hl) (hAu_eq ▸ hlu_outA l hl)).1, hSv0_lu l hl])
          (fun l hl => by
            have hne : l ≠ u := (mem_leafNeighborsEdge.mp hl).2.2
            rw [(hOut l hne (hBv_eq ▸ hlv_outB l hl) (hAu_eq ▸ hlv_outA l hl)).1, hSv0_lv l hl])
        have hB := edge_combine_bound hT huv hrB cuB cvB hValUB hValVB hInUB' hInVB' hMUB hMVB hSBu hSBv
          (fun l hl => by
            have hne : l ≠ u := (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm
            rw [(hOut l hne (hBv_eq ▸ hlu_outB l hl) (hAu_eq ▸ hlu_outA l hl)).2, hSv0_lu l hl])
          (fun l hl => by
            have hne : l ≠ u := (mem_leafNeighborsEdge.mp hl).2.2
            rw [(hOut l hne (hBv_eq ▸ hlv_outB l hl) (hAu_eq ▸ hlv_outA l hl)).2, hSv0_lv l hl])
        rw [← hBv_eq, sumNat_map_add_one] at hSum
        rw [sumNat_map_add_one] at hSum
        have hAu_sum : sumNat (Au.map (fun a => alpha (induceGraph G (comp G u a)))) =
            alpha (induceGraph G (comp G u a₁)) + sumNat (restA.map (fun a => alpha (induceGraph G (comp G u a)))) := by
          rw [hAu_eq, List.map_cons, sumNat_cons]
        have h1_a1 : 1 ≤ alpha (induceGraph G (comp G u a₁)) := by
          obtain ⟨a, _⟩ := exists_induceEmb_toFun G (comp_self ha1_info.1)
          have hIa : IsIndep (induceGraph G (comp G u a₁)) (singleton a) := by
            intro x y hxy ⟨hx, hy⟩; simp only [singleton, decide_eq_true_eq] at hx hy; subst hx hy
            exact (induceGraph G _).loopless _ hxy
          have hc : card (singleton a) = 1 := countP_singleton_eq_one a
          rw [← hc]; exact le_alpha_of_indep hIa
        dsimp only [lu, lv, Au, Bv, Fs1, Fs2] at *
        by_cases h0 : (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0 <;>
          simp only [h0, ↓reduceIte] at halpha_edge <;> omega
      · -- `t_v = 0` (`Bv = []`)
        have htv_zero : Bv.length = 0 := by dsimp only [Bv] at htv_even htv_2 ⊢; omega
        have hBv_nil : Bv = [] := List.eq_nil_of_length_eq_zero htv_zero
        have hlv_zero : lv.length = 0 := by dsimp only [lv, Bv] at h3ab_or htv_2 ⊢; omega
        revert hlv_zero; exact fun hlv_zero => by
          have hlv_nil : lv = [] := List.eq_nil_of_length_eq_zero hlv_zero
          have hv_deg1 : G.deg v = 1 := by
            by_cases hd2 : 2 ≤ G.deg v
            · exfalso; have hp := leafNeighborsEdge_add_nontriv_pos (G.symm huv) hd2
              dsimp only [lv, Bv] at hlv_zero htv_zero; omega
            · have := deg_pos_of_adj (G.symm huv); omega
          by_cases hlu_zero : lu.length = 0
          · -- `s_u = 0`: `leafNeighbors G v = []`, use `prove_P3_no_leaf`
            have hL_v_nil : (leafNeighbors G v).length = 0 := by
              cases h : leafNeighbors G v with
              | nil => rfl
              | cons l _ =>
                exfalso
                have hl_mem : l ∈ leafNeighbors G v := h ▸ List.mem_cons_self
                have hl_info := mem_leafNeighbors.mp hl_mem
                by_cases hlu' : l = u
                · have hd_eq := hl_info.2; rw [hlu'] at hd_eq
                  have ha1_edge := mem_nontrivNeighborsEdge.mp (hAu_eq ▸ List.mem_cons_self)
                  have hu_deg2 : 2 ≤ G.deg u := by
                    by_cases h1 : G.deg u = 1
                    · exfalso; obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff u).mp h1
                      exact ha1_edge.2.2 ((huniq a₁ ha1_edge.1).trans (huniq v huv).symm)
                    · have := deg_pos_of_adj huv; omega
                  omega
                · have hm : l ∈ lv := mem_leafNeighborsEdge.mpr ⟨hl_info.1, hl_info.2, hlu'⟩
                  rw [hlv_nil] at hm; simp at hm
            have hP3_nl := prove_P3_no_leaf hn hT ih hL_v_nil
            omega
          · -- `s_u ≥ 1`, `t_v = 0, s_v = 0`: jump `a₁ → u → v` + G1-pair `restA` at `u`, combine via `vertex_combine_bound` at `u`!
            have hlu_pos : 1 ≤ lu.length := by omega
            obtain ⟨hiffL, hiffA, hlenL, hsumA⟩ := h_v_leaf hv_deg1
            have halpha_u := alpha_eq_at_vertex_of_leaves hT u (by omega)
            have ha1_not_rest : a₁ ∉ restA := (List.nodup_cons.mp hndAu).1
            have hnd_restA : restA.Nodup := (List.nodup_cons.mp hndAu).2
            have hcs_restA : ∀ a ∈ restA, G.adj u a ∧ 2 ≤ G.deg a :=
              fun a ha => hAu_cs' a (List.mem_cons_of_mem _ ha)
            let Sv₁ := moveCfg Sv₀ a₁ u v
            have hr1 : Reach G Sv₀ Sv₁ :=
              (Reach.refl Sv₀).move a₁ u v (G.symm ha1_info.1) huv
                (hSv0_Au a₁ (hAu_eq ▸ List.mem_cons_self) a₁ (comp_self ha1_info.1)) hSv0_u hSv0_v
            have hSv1_u : Sv₁ u = false := moveCfg_y Sv₀ (G.ne_of_adj ha1_info.1).symm
            have hSv1_v : Sv₁ v = true := moveCfg_z Sv₀ (mem_nontrivNeighborsEdge.mp (hAu_eq ▸ List.mem_cons_self)).2.2 huv_ne
            have hSv1_a1 : Sv₁ a₁ = false := moveCfg_x Sv₀ _ _ _
            have hSv1_rest : ∀ a ∈ restA, ∀ x, comp G u a x = true → Sv₁ x = true := fun a ha x hx => by
              have hxa1 : x ≠ a₁ := fun h => ha1_not_rest ((comp_unique hT (hcs_restA a ha).1 ha1_info.1 hx (by rw [h]; exact comp_self ha1_info.1)) ▸ ha)
              have hxu : x ≠ u := comp_ne_r hx
              have hxv : x ≠ v := fun h => (mem_nontrivNeighborsEdge.mp (hAu_eq ▸ List.mem_cons_of_mem _ ha)).2.2
                (comp_unique hT (hcs_restA a ha).1 huv hx (by rw [h]; exact comp_self huv))
              dsimp [Sv₁]; rw [moveCfg_other Sv₀ hxa1 hxu hxv]
              exact hSv0_Au a (hAu_eq ▸ List.mem_cons_of_mem _ ha) x hx
            obtain ⟨SA, SB, rest_A, rest_B, hrA, hrB, hOut, hInA, hInB,
              hValA, hValB, hMA, hMB, hSum⟩ :=
              pairEven_sum_bound hT u restA hnd_restA hrestA_even (fun a ha => (hcs_restA a ha).1)
                (ihPairedList hT ih hcs_restA) Sv₁ hSv1_u hSv1_rest
            let compA1 := mkCompP3 hT ha1_info.1
            have hP3_A1 : 2 * card compA1.1.target ≥ alpha (induceGraph G (comp G u a₁)) - 1 := by
              rw [compA1.2.2.2]; exact (ihClaimsComp hT ih ha1_info.1 ha1_info.2).P3 _
            have hdisj_a1 : ∀ x, comp G u a₁ x = true → inComps G u restA x = false := by
              intro x hx; rw [Bool.eq_false_iff]; intro hin
              obtain ⟨a, ha, hxa⟩ := (inComps_iff G u restA x).mp hin
              exact ha1_not_rest ((comp_unique hT ha1_info.1 (hcs_restA a ha).1 hx hxa) ▸ ha)
            have hv_out_rest : inComps G u restA v = false := by
              rw [hAu_eq, inComps_cons, Bool.or_eq_false_iff] at hv_outA; exact hv_outA.2
            have hRun : ∀ (S : Fin n → Bool) (restC : List (CompData G)),
                Reach G Sv₁ S →
                (∀ x, inComps G u restA x = false → S x = Sv₁ x) →
                (∀ x, inAnyComp restC x = inComps G u restA x) →
                CompListValid restC →
                (∀ d ∈ restC, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) →
                (leafNeighbors G u).length + (card compA1.1.target + sumNat (restC.map (fun d => card d.target))) ≤ Fs1 G v := by
              intro S restC hrR hOR hIR hValR hMR
              have hVA := CompListValid_cons_comp hT ha1_info.1 compA1.2.1 hValR hIR ha1_not_rest (fun a ha => (hcs_restA a ha).1)
              have hIA : ∀ x, inAnyComp (compA1.1 :: restC) x = inComps G u (nontrivNeighbors G u) x := fun x => by
                change (compA1.1.emb.inSet x || inAnyComp restC x) = _
                rw [compA1.2.1, hIR, ← inComps_cons]
                refine Bool.eq_iff_iff.mpr ?_; simp only [inComps_iff]; constructor
                · rintro ⟨a, ha, hxa⟩; exact ⟨a, (hiffA a).mpr (by dsimp only [Au] at hAu_eq; rw [hAu_eq]; exact ha), hxa⟩
                · rintro ⟨a, ha, hxa⟩; exact ⟨a, by dsimp only [Au] at hAu_eq; rw [← hAu_eq]; exact (hiffA a).mp ha, hxa⟩
              have hMA' : ∀ d ∈ compA1.1 :: restC, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a) := by
                intro d hd a; rcases List.mem_cons.mp hd with rfl | hdR
                · apply compA1.2.2.1 S; intro x hx
                  rw [hOR x (hdisj_a1 x hx)]
                  by_cases hxa1 : x = a₁
                  · subst hxa1; simp [hSv1_a1]
                  · have hxu : x ≠ u := comp_ne_r hx
                    have hxv : x ≠ v := fun h => (mem_nontrivNeighborsEdge.mp (hAu_eq ▸ List.mem_cons_self)).2.2
                      (comp_unique hT ha1_info.1 huv hx (by rw [h]; exact comp_self huv))
                    dsimp [Sv₁]; rw [moveCfg_other Sv₀ hxa1 hxu hxv, hSv0_Au a₁ (hAu_eq ▸ List.mem_cons_self) x hx]
                    simp [hxa1]
                · exact hMR d hdR a
              have hSu' : S u = false := by rw [hOR u (inComps_r_false G u restA), hSv1_u]
              have hLu' : ∀ l ∈ leafNeighbors G u, S l = true := fun l hl => by
                rcases List.mem_cons.mp ((hiffL l).mp hl) with rfl | hlu'
                · rw [hOR l hv_out_rest, hSv1_v]
                · have hl_outA := hlu_outA l hlu'
                  rw [hAu_eq, inComps_cons, Bool.or_eq_false_iff] at hl_outA
                  have hla1 : l ≠ a₁ := fun h => by
                    rw [h, comp_self ha1_info.1] at hl_outA; exact Bool.noConfusion hl_outA.1
                  have hl_info := mem_leafNeighborsEdge.mp hlu'
                  rw [hOR l hl_outA.2]; dsimp [Sv₁]; rw [moveCfg_other Sv₀ hla1 (G.ne_of_adj hl_info.1).symm hl_info.2.2, hSv0_lu l hlu']
              have hle := vertex_combine_bound hT (hr1.trans hrR) (compA1.1 :: restC) hVA hIA hMA' hSu' hLu'
              simp only [List.map_cons, sumNat_cons] at hle; exact hle
            have hA := hRun SA rest_A hrA (fun x hx => (hOut x hx).1) hInA hValA hMA
            have hB := hRun SB rest_B hrB (fun x hx => (hOut x hx).2) hInB hValB hMB
            rw [sumNat_map_add_one] at hSum
            have hAu_sum : sumNat (Au.map (fun a => alpha (induceGraph G (comp G u a)))) =
                alpha (induceGraph G (comp G u a₁)) + sumNat (restA.map (fun a => alpha (induceGraph G (comp G u a)))) := by
              rw [hAu_eq, List.map_cons, sumNat_cons]
            dsimp only [lu, Au, Fs1, Fs2] at *
            omega

/-- `(D3)` Subcases 3c-i & 3c-ii: `t_v = 0, s_v ≥ 1, t_u` odd, and `3 ≤ t_u ∨ s_u = 0`. -/
private theorem prove_D3_case3c_i_ii {n : Nat} (_hn : 4 ≤ n) {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    {u v : Fin n} (huv : G.adj u v) (ctx : D3Ctx G u v)
    (htv_zero : (nontrivNeighborsEdge G v u).length = 0)
    (htu_odd : (nontrivNeighborsEdge G u v).length % 2 = 1)
    (hlv_pos : 1 ≤ (leafNeighborsEdge G v u).length)
    (h_or : 3 ≤ (nontrivNeighborsEdge G u v).length ∨ (leafNeighborsEdge G u v).length = 0) :
    Fs1 G v + Fs2 G u v ≥ alpha G := by
          let lu := leafNeighborsEdge G u v
          let lv := leafNeighborsEdge G v u
          let Au := nontrivNeighborsEdge G u v
          let Bv := nontrivNeighborsEdge G v u
          let Sp₀ := initCfg (pair u v)
          have huv_ne := ctx.huv_ne
          have hAu_cs : ∀ a ∈ Au, G.adj u a ∧ 2 ≤ G.deg a := ctx.hAu_cs
          have hu_not_lv : u ∉ lv := ctx.hu_not_lv
          have hSp0_u : Sp₀ u = false := ctx.hSp0_u
          have hSp0_v : Sp₀ v = false := ctx.hSp0_v
          have hSp0_Au : ∀ a ∈ Au, ∀ x, comp G u a x = true → Sp₀ x = true := ctx.hSp0_Au
          have hSp0_lu : ∀ l ∈ lu, Sp₀ l = true := ctx.hSp0_lu
          have hSp0_lv : ∀ l ∈ lv, Sp₀ l = true := ctx.hSp0_lv
          have hv_outA : inComps G u Au v = false := ctx.hv_outA
          have hlu_outA : ∀ l ∈ lu, inComps G u Au l = false := ctx.hlu_outA
          have hlv_outA : ∀ l ∈ lv, inComps G u Au l = false := ctx.hlv_outA
          have hD2 := prove_D2 _hn hT ih u v huv
          have hP3 := prove_P3 _hn hT ih v
          have halpha_edge := alpha_le_at_edge hT huv
          have hBv_nil : Bv = [] := List.eq_nil_of_length_eq_zero htv_zero
          have hAu_ne : Au ≠ [] := by intro h; dsimp only [Au] at h htu_odd; rw [h] at htu_odd; simp at htu_odd
          obtain ⟨a₁, restA, hAu_eq⟩ := List.exists_cons_of_ne_nil hAu_ne
          have hAu_cs' : ∀ a ∈ a₁ :: restA, G.adj u a ∧ 2 ≤ G.deg a := fun a ha => hAu_cs a (hAu_eq ▸ ha)
          have ha1_info := hAu_cs' a₁ List.mem_cons_self
          by_cases htu_3 : 3 ≤ Au.length
          · -- 3c-i: `t_u ≥ 3` odd -> `apply_G7_even_tail` at `u` from `Sp₀`
            obtain ⟨a₁', a₂, a₃, restA', hAu_eq'⟩ := exists_three_of_len_ge_three htu_3
            have hndAu' : (a₁' :: a₂ :: a₃ :: restA').Nodup := by rw [← hAu_eq']; exact nodup_nontrivNeighborsEdge G u v
            have hrestA'_even : restA'.length % 2 = 0 := by
              have : Au.length = restA'.length + 3 := by rw [hAu_eq']; simp
              dsimp only [Au] at htu_odd this; omega
            have hAu_cs'' : ∀ a ∈ a₁' :: a₂ :: a₃ :: restA', G.adj u a ∧ 2 ≤ G.deg a :=
              fun a ha => hAu_cs a (hAu_eq' ▸ ha)
            obtain ⟨SA, SB, cuA, cuB, hrA, hrB, hOut, hInA, hInB,
              hValA, hValB, hMA, hMB, hSum⟩ :=
              apply_G7_even_tail hT ih u hndAu' hrestA'_even hAu_cs'' Sp₀ hSp0_u
                (fun a ha x hx => hSp0_Au a (hAu_eq' ▸ ha) x hx)
            have hInA' : ∀ x, inAnyComp cuA x = inComps G u Au x := fun x => by rw [hInA x, hAu_eq']
            have hInB' : ∀ x, inAnyComp cuB x = inComps G u Au x := fun x => by rw [hInB x, hAu_eq']
            have hIB_nil : ∀ x, inAnyComp ([] : List (CompData G)) x = inComps G v Bv x := fun x => by
              rw [hBv_nil]; rfl
            have hA := edge_combine_bound hT huv hrA cuA [] hValA CompListValid.nil hInA' hIB_nil
              hMA (fun _ h => by simp at h)
              (by rw [(hOut u (inComps_r_false G u _)).1, hSp0_u])
              (by rw [(hOut v (hAu_eq' ▸ hv_outA)).1, hSp0_v])
              (fun l hl => by rw [(hOut l (hAu_eq' ▸ hlu_outA l hl)).1, hSp0_lu l hl])
              (fun l hl => by rw [(hOut l (hAu_eq' ▸ hlv_outA l hl)).1, hSp0_lv l hl])
            have hB := edge_combine_bound hT huv hrB cuB [] hValB CompListValid.nil hInB' hIB_nil
              hMB (fun _ h => by simp at h)
              (by rw [(hOut u (inComps_r_false G u _)).2, hSp0_u])
              (by rw [(hOut v (hAu_eq' ▸ hv_outA)).2, hSp0_v])
              (fun l hl => by rw [(hOut l (hAu_eq' ▸ hlu_outA l hl)).2, hSp0_lu l hl])
              (fun l hl => by rw [(hOut l (hAu_eq' ▸ hlv_outA l hl)).2, hSp0_lv l hl])
            rw [sumNat_map_add_one] at hSum
            have hAu_sum : sumNat (Au.map (fun a => alpha (induceGraph G (comp G u a)))) =
                alpha (induceGraph G (comp G u a₁')) + alpha (induceGraph G (comp G u a₂)) +
                alpha (induceGraph G (comp G u a₃)) +
                sumNat (restA'.map (fun a => alpha (induceGraph G (comp G u a)))) := by
              rw [hAu_eq']; simp only [List.map_cons, sumNat_cons]; omega
            simp only [List.map_nil, sumNat_nil, Nat.add_zero] at hA hB
            dsimp only [lu, lv, Au, Bv, Fs1, Fs2] at *
            rw [hBv_nil] at halpha_edge
            simp only [List.map_nil, sumNat_nil, Nat.add_zero] at halpha_edge
            by_cases h0 : (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0 <;>
              simp only [h0, ↓reduceIte] at halpha_edge <;> omega
          · -- `t_u = 1` (`Au = [a₁]`)
            have htu_1 : Au.length = 1 := by dsimp only [Au] at htu_odd htu_3 ⊢; omega
            have hrestA_nil : restA = [] := by
              have : Au.length = restA.length + 1 := by rw [hAu_eq]; simp
              dsimp only [Au] at htu_1 this; exact List.eq_nil_of_length_eq_zero (by omega)
            have hAu_sing : Au = [a₁] := by rw [hAu_eq, hrestA_nil]
            have hua1 : G.adj u a₁ := ha1_info.1
            have ha1_deg : 2 ≤ G.deg a₁ := ha1_info.2
            have ha1_ne_v : a₁ ≠ v := (mem_nontrivNeighborsEdge.mp (hAu_sing ▸ List.mem_cons_self)).2.2
            have hlu_zero : lu.length = 0 := by dsimp only [lu, Au] at h_or htu_3 ⊢; omega
            revert hlu_zero; exact fun hlu_zero => by
              have hlu_nil : lu = [] := List.eq_nil_of_length_eq_zero hlu_zero
              have halpha_deg2 := alpha_edge_deg2_le_of_leaf hT (G.symm huv) hua1 hlu_nil hAu_sing hlv_pos
              dsimp only [Bv] at hBv_nil
              rw [hBv_nil] at halpha_deg2
              simp only [List.map_nil, sumNat_nil, Nat.add_zero] at halpha_deg2
              let lx := leafNeighborsEdge G a₁ u
              let Dk := nontrivNeighborsEdge G a₁ u
              have hDk_cs : ∀ d ∈ Dk, G.adj a₁ d ∧ 2 ≤ G.deg d := fun d hd =>
                ⟨(mem_nontrivNeighborsEdge.mp hd).1, (mem_nontrivNeighborsEdge.mp hd).2.1⟩
              have ha1_pos := leafNeighborsEdge_add_nontriv_pos (G.symm hua1) ha1_deg
              have hSp0_a1 : Sp₀ a₁ = true := hSp0_Au a₁ (hAu_sing ▸ List.mem_cons_self) a₁ (comp_self hua1)
              have hSp0_lx : ∀ x ∈ lx, Sp₀ x = true := fun x hx =>
                hSp0_Au a₁ (hAu_sing ▸ List.mem_cons_self) x
                  (comp_walkOn_mem (comp_self hua1) (.cons (decide_eq_true (G.ne_of_adj hua1).symm)
                    (mem_leafNeighborsEdge.mp hx).1 (.nil (decide_eq_true (mem_leafNeighborsEdge.mp hx).2.2))))
              have hSp0_Dk : ∀ d ∈ Dk, ∀ x, comp G a₁ d x = true → Sp₀ x = true := fun d hd x hx =>
                hSp0_Au a₁ (hAu_sing ▸ List.mem_cons_self) x
                  (comp_sub_edge hT (G.symm hua1) (hDk_cs d hd).1 (mem_nontrivNeighborsEdge.mp hd).2.2 hx)
              have hlx_disj_lv : ∀ x, x ∈ lx → x ∈ lv → False := fun x hx1 hx2 => by
                have h1 := mem_leafNeighborsEdge.mp hx1; have h2 := mem_leafNeighborsEdge.mp hx2
                exact comp_edge_disjoint hT huv x
                  ⟨comp_sub_edge hT huv hua1 ha1_ne_v (comp_walkOn_mem (comp_self hua1) (.cons (by simp [(G.ne_of_adj hua1).symm]) h1.1 (.nil (by simp [h1.2.2])))),
                   comp_walkOn_mem (comp_self huv) (.cons (by simp [huv_ne.symm]) h2.1 (.nil (by simp [h2.2.2])))⟩
              have hlx_outDk : ∀ x ∈ lx, inComps G a₁ Dk x = false := by
                intro x hx; rw [Bool.eq_false_iff]; intro hin
                obtain ⟨d, hd, hxd⟩ := (inComps_iff G a₁ Dk x).mp hin
                have hx_deg1 : G.deg x = 1 := (mem_leafNeighborsEdge.mp hx).2.1
                have hle := comp_unique_neighbor hT (hDk_cs d hd).1 hxd (mem_leafNeighborsEdge.mp hx).1
                subst hle; have := (hDk_cs x hd).2; omega
              have hlv_outDk : ∀ l ∈ lv, inComps G a₁ Dk l = false := by
                intro l hl; rw [Bool.eq_false_iff]; intro hin
                obtain ⟨d, hd, hld⟩ := (inComps_iff G a₁ Dk l).mp hin
                have hl_info := mem_leafNeighborsEdge.mp hl
                exact comp_edge_disjoint hT huv l
                  ⟨comp_sub_edge hT huv hua1 ha1_ne_v (comp_sub_edge hT (G.symm hua1) (hDk_cs d hd).1 (mem_nontrivNeighborsEdge.mp hd).2.2 hld),
                   comp_walkOn_mem (comp_self huv) (.cons (by simp [huv_ne.symm]) hl_info.1 (.nil (by simp [hl_info.2.2])))⟩
              have hu_outDk : inComps G a₁ Dk u = false := by
                rw [Bool.eq_false_iff]; intro hin
                obtain ⟨d, hd, hud⟩ := (inComps_iff G a₁ Dk u).mp hin
                exact (mem_nontrivNeighborsEdge.mp hd).2.2
                  (comp_unique hT (hDk_cs d hd).1 (G.symm hua1) hud (comp_self (G.symm hua1)))
              have hv_outDk : inComps G a₁ Dk v = false := by
                rw [Bool.eq_false_iff]; intro hin
                obtain ⟨d, hd, hvd⟩ := (inComps_iff G a₁ Dk v).mp hin
                exact comp_edge_disjoint hT huv v
                  ⟨comp_sub_edge hT huv hua1 ha1_ne_v (comp_sub_edge hT (G.symm hua1) (hDk_cs d hd).1 (mem_nontrivNeighborsEdge.mp hd).2.2 hvd),
                   comp_self huv⟩
              have hu_not_lx : u ∉ lx := fun h => (mem_leafNeighborsEdge.mp h).2.2 rfl
              have hu_not_lv : u ∉ lv := fun h => (mem_leafNeighborsEdge.mp h).2.2 rfl
              have hnd_lxlv : (lx ++ lv).Nodup := List.nodup_append.mpr
                ⟨nodup_leafNeighborsEdge G a₁ u, nodup_leafNeighborsEdge G v u, fun x hx y hy heq => hlx_disj_lv x hx (heq ▸ hy)⟩
              have hBv_nil_in : ∀ x, inAnyComp ([] : List (CompData G)) x = inComps G v Bv x := fun x => by
                dsimp only [Bv]; rw [hBv_nil]; rfl
              have h2Fs2 : 2 * Fs2 G u v ≥ alpha G + 1 := by
                rw [Fs2_symm G u v]
                by_cases ht1_zero : Dk.length = 0
                · -- `t₁ = 0`, `s₁ ≥ 1`: jump `x₁ → a₁ → u`
                  have hDk_nil : Dk = [] := List.eq_nil_of_length_eq_zero ht1_zero
                  have hs1_pos : 1 ≤ lx.length := by dsimp only [lx, Dk] at ht1_zero ha1_pos ⊢; omega
                  have hlx_ne : lx ≠ [] := by intro h; rw [h] at hs1_pos; simp at hs1_pos
                  obtain ⟨x₁, lx', hlx_eq⟩ := List.exists_cons_of_ne_nil hlx_ne
                  have hx1_mem : x₁ ∈ lx := hlx_eq ▸ List.mem_cons_self
                  have hx1_info := mem_leafNeighborsEdge.mp hx1_mem
                  have hx1_ne_v : x₁ ≠ v := fun h => by
                    subst h
                    exact comp_edge_disjoint hT huv x₁
                      ⟨comp_sub_edge hT huv hua1 ha1_ne_v (comp_walkOn_mem (comp_self hua1)
                        (.cons (decide_eq_true (G.ne_of_adj hua1).symm) hx1_info.1 (.nil (decide_eq_true hx1_info.2.2)))),
                       comp_self huv⟩
                  let Sp₁ := moveCfg Sp₀ x₁ a₁ u
                  have hr1 : Reach G Sp₀ Sp₁ :=
                    (Reach.refl Sp₀).move x₁ a₁ u (G.symm hx1_info.1) (G.symm hua1)
                      (hSp0_lx x₁ hx1_mem) hSp0_a1 hSp0_u
                  have hSp1_v : Sp₁ v = false := by
                    dsimp [Sp₁]; rw [moveCfg_other Sp₀ hx1_ne_v.symm ha1_ne_v.symm huv_ne.symm, hSp0_v]
                  have hSp1_a1 : Sp₁ a₁ = false := moveCfg_y Sp₀ (G.ne_of_adj hx1_info.1).symm
                  have hSp1_u : Sp₁ u = true := moveCfg_z Sp₀ hx1_info.2.2 (G.ne_of_adj hua1).symm
                  have hnd_lx' : lx'.Nodup := (List.nodup_cons.mp (by rw [← hlx_eq]; exact nodup_leafNeighborsEdge G a₁ u)).2
                  have hx1_not_lx' : x₁ ∉ lx' := (List.nodup_cons.mp (by rw [← hlx_eq]; exact nodup_leafNeighborsEdge G a₁ u)).1
                  have hu_not_lx' : u ∉ lx' := fun h => hu_not_lx (hlx_eq ▸ List.mem_cons_of_mem _ h)
                  have hnd_pegs : (u :: (lx' ++ lv)).Nodup := by
                    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hnd_lx', nodup_leafNeighborsEdge G v u,
                      fun x hx y hy heq => hlx_disj_lv x (hlx_eq ▸ List.mem_cons_of_mem _ hx) (heq ▸ hy)⟩⟩
                    simp only [List.mem_append]; rintro (h | h); exact hu_not_lx' h; exact hu_not_lv h
                  have hpegs : ∀ p ∈ u :: (lx' ++ lv), inAnyComp (([] : List (CompData G)) ++ []) p = false ∧ Sp₁ p = true := by
                    intro p hp; refine ⟨by simp [inAnyComp], ?_⟩
                    simp only [List.mem_cons, List.mem_append] at hp
                    rcases hp with rfl | hpx | hpl
                    · exact hSp1_u
                    · have hp_lx : p ∈ lx := hlx_eq ▸ List.mem_cons_of_mem _ hpx
                      have hpx1 : p ≠ x₁ := fun h => hx1_not_lx' (h ▸ hpx)
                      have hpa1 : p ≠ a₁ := (G.ne_of_adj (mem_leafNeighborsEdge.mp hp_lx).1).symm
                      have hpu : p ≠ u := (mem_leafNeighborsEdge.mp hp_lx).2.2
                      dsimp [Sp₁]; rw [moveCfg_other Sp₀ hpx1 hpa1 hpu, hSp0_lx p hp_lx]
                    · have hpx1 : p ≠ x₁ := fun h => hlx_disj_lv x₁ hx1_mem (h ▸ hpl)
                      have hp_info := mem_leafNeighborsEdge.mp hpl
                      have hpa1 : p ≠ a₁ := fun h => comp_edge_disjoint hT huv p
                        ⟨h ▸ comp_sub_edge hT huv hua1 ha1_ne_v (comp_self hua1),
                         comp_walkOn_mem (comp_self huv) (.cons (by simp [huv_ne.symm]) hp_info.1 (.nil (by simp [hp_info.2.2])))⟩
                      have hpu : p ≠ u := hp_info.2.2
                      dsimp [Sp₁]; rw [moveCfg_other Sp₀ hpx1 hpa1 hpu, hSp0_lv p hpl]
                  have hle := deg2_combine_bound hT (G.symm huv) hua1 hlu_nil hAu_sing hr1 [] []
                    CompListValid.nil CompListValid.nil hBv_nil_in (fun _ => by dsimp only [Dk] at hDk_nil; rw [hDk_nil]; rfl)
                    (fun _ h => by simp at h) (fun _ h => by simp at h)
                    hSp1_v hSp1_a1 (u :: (lx' ++ lv)) hnd_pegs hpegs
                  simp only [List.length_cons, List.length_append, List.map_nil, sumNat_nil, Nat.add_zero] at hle
                  have hlx_len : lx.length = lx'.length + 1 := by rw [hlx_eq]; simp
                  dsimp only [Dk] at hDk_nil; rw [hDk_nil] at halpha_deg2
                  simp only [List.map_nil, sumNat_nil, Nat.add_zero] at halpha_deg2
                  change _ ≤ Fs2 G u v at hle
                  rw [Fs2_symm] at hle
                  dsimp only [lv, lx] at hle hlx_len halpha_deg2 hlv_pos ⊢
                  omega
                · by_cases ht1_even : Dk.length % 2 = 0
                  · -- `t₁ ≥ 2` even: `apply_G2_even_tail` on `Dk` from `(u, a₁)`
                    have ht1_2 : 2 ≤ Dk.length := by dsimp only [Dk] at ht1_zero ht1_even ⊢; omega
                    obtain ⟨d₁, d₂, restD, hDk_eq⟩ := exists_two_of_len_ge_two ht1_2
                    have hndDk : (d₁ :: d₂ :: restD).Nodup := by rw [← hDk_eq]; exact nodup_nontrivNeighborsEdge G a₁ u
                    have hrestD_even : restD.length % 2 = 0 := by
                      have : Dk.length = restD.length + 2 := by rw [hDk_eq]; simp
                      dsimp only [Dk] at ht1_even this; omega
                    have hDk_cs' : ∀ d ∈ d₁ :: d₂ :: restD, G.adj a₁ d ∧ 2 ≤ G.deg d :=
                      fun d hd => hDk_cs d (hDk_eq ▸ hd)
                    obtain ⟨SA, SB, cDA, cDB, hrA, hrB, hSAa1, hSBa1, hOut, hInA, hInB,
                      hValA, hValB, hMA, hMB, hSum⟩ :=
                      apply_G2_even_tail hT ih hua1 hndDk hrestD_even hDk_cs'
                        Sp₀ hSp0_u hSp0_a1 (fun d hd x hx => hSp0_Dk d (hDk_eq ▸ hd) x hx)
                    have hInA' : ∀ x, inAnyComp cDA x = inComps G a₁ Dk x := fun x => by rw [hInA x, hDk_eq]
                    have hInB' : ∀ x, inAnyComp cDB x = inComps G a₁ Dk x := fun x => by rw [hInB x, hDk_eq]
                    have hRun : ∀ (S : Fin n → Bool) (cD : List (CompData G)),
                        Reach G Sp₀ S →
                        (∀ x, x ≠ a₁ → inComps G a₁ Dk x = false → S x = Sp₀ x) →
                        (∀ x, inAnyComp cD x = inComps G a₁ Dk x) →
                        CompListValid cD →
                        (∀ d ∈ cD, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) →
                        S a₁ = false →
                        (lx ++ lv).length + sumNat (cD.map (fun d => card d.target)) ≤ Fs2 G v u := by
                      intro S cD hrR hOR hIR hValR hMR hSa1
                      have hle := deg2_combine_bound hT (G.symm huv) hua1 hlu_nil hAu_sing hrR [] cD
                        CompListValid.nil hValR hBv_nil_in hIR (fun _ h => by simp at h) hMR
                        (by rw [hOR v ha1_ne_v.symm hv_outDk, hSp0_v]) hSa1 (lx ++ lv) hnd_lxlv
                        (fun p hp => by
                          rcases List.mem_append.mp hp with hpx | hpl
                          · have hp_ne : p ≠ a₁ := (G.ne_of_adj (mem_leafNeighborsEdge.mp hpx).1).symm
                            refine ⟨by simp [hIR, hlx_outDk p hpx], ?_⟩
                            rw [hOR p hp_ne (hlx_outDk p hpx), hSp0_lx p hpx]
                          · have hp_info := mem_leafNeighborsEdge.mp hpl
                            have hp_ne : p ≠ a₁ := fun h => comp_edge_disjoint hT huv p
                              ⟨h ▸ comp_sub_edge hT huv hua1 ha1_ne_v (comp_self hua1),
                               comp_walkOn_mem (comp_self huv) (.cons (by simp [huv_ne.symm]) hp_info.1 (.nil (by simp [hp_info.2.2])))⟩
                            refine ⟨by simp [hIR, hlv_outDk p hpl], ?_⟩
                            rw [hOR p hp_ne (hlv_outDk p hpl), hSp0_lv p hpl])
                      simp only [List.map_nil, sumNat_nil, Nat.add_zero] at hle
                      rw [Fs2_symm G v u]; exact hle
                    have hA := hRun SA cDA hrA (fun x hx1 hx2 => (hOut x hx1 (hDk_eq ▸ hx2)).1) hInA' hValA hMA hSAa1
                    have hB := hRun SB cDB hrB (fun x hx1 hx2 => (hOut x hx1 (hDk_eq ▸ hx2)).2) hInB' hValB hMB hSBa1
                    rw [← hDk_eq, sumNat_map_add_one] at hSum
                    simp only [List.length_append] at hA hB
                    dsimp only [lv, lx, Dk, Fs2] at *
                    omega
                  · -- `t₁ ≥ 1` odd: `apply_jump_even_tail` on `Dk` from `(u, a₁)`
                    have ht1_odd : Dk.length % 2 = 1 := by omega
                    have hDk_ne : Dk ≠ [] := by intro h; rw [h] at ht1_zero; exact ht1_zero rfl
                    obtain ⟨d₁, restD, hDk_eq⟩ := List.exists_cons_of_ne_nil hDk_ne
                    have hd1_not_rest : d₁ ∉ restD := (List.nodup_cons.mp (by rw [← hDk_eq]; exact nodup_nontrivNeighborsEdge G a₁ u)).1
                    have hndDk' : (d₁ :: restD).Nodup := by rw [← hDk_eq]; exact nodup_nontrivNeighborsEdge G a₁ u
                    have hrestD_even : restD.length % 2 = 0 := by
                      have : Dk.length = restD.length + 1 := by rw [hDk_eq]; simp
                      dsimp only [Dk] at ht1_odd this; omega
                    have hDk_cs' : ∀ d ∈ d₁ :: restD, G.adj a₁ d ∧ 2 ≤ G.deg d :=
                      fun d hd => hDk_cs d (hDk_eq ▸ hd)
                    have hd1_info := hDk_cs' d₁ List.mem_cons_self
                    have hcs_restD : ∀ d ∈ restD, G.adj a₁ d ∧ 2 ≤ G.deg d :=
                      fun d hd => hDk_cs' d (List.mem_cons_of_mem _ hd)
                    obtain ⟨SA, SB, compsA, compsB, hrA, hrB, hSAu, hSBu, hSAa1, hSBa1, hOut, hInA, hInB,
                      hValA, hValB, hMA, hMB, hSum⟩ :=
                      apply_jump_even_tail hT ih hua1 hndDk' hrestD_even hDk_cs'
                        Sp₀ hSp0_u hSp0_a1 (fun d hd x hx => hSp0_Dk d (hDk_eq ▸ hd) x hx)
                    have hInA' : ∀ x, inAnyComp compsA x = inComps G a₁ Dk x := fun x => by rw [hInA x, hDk_eq]
                    have hInB' : ∀ x, inAnyComp compsB x = inComps G a₁ Dk x := fun x => by rw [hInB x, hDk_eq]
                    have hnd_pegs : (u :: (lx ++ lv)).Nodup :=
                      List.nodup_cons.mpr ⟨by simp [hu_not_lx, hu_not_lv], hnd_lxlv⟩
                    have hRun : ∀ (S : Fin n → Bool) (cD : List (CompData G)),
                        Reach G Sp₀ S →
                        (∀ x, x ≠ u → x ≠ a₁ → inComps G a₁ Dk x = false → S x = Sp₀ x) →
                        (∀ x, inAnyComp cD x = inComps G a₁ Dk x) →
                        CompListValid cD →
                        (∀ d ∈ cD, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) →
                        S u = true → S a₁ = false →
                        (u :: (lx ++ lv)).length + sumNat (cD.map (fun d => card d.target)) ≤ Fs2 G v u := by
                      intro S cD hrR hOR hIR hValR hMR hSu hSa1
                      have hle := deg2_combine_bound hT (G.symm huv) hua1 hlu_nil hAu_sing hrR [] cD
                        CompListValid.nil hValR hBv_nil_in hIR (fun _ h => by simp at h) hMR
                        (by rw [hOR v huv_ne.symm ha1_ne_v.symm hv_outDk, hSp0_v]) hSa1 (u :: (lx ++ lv)) hnd_pegs
                        (fun p hp => by
                          simp only [List.mem_cons, List.mem_append] at hp
                          rcases hp with rfl | hpx | hpl
                          · exact ⟨by simp [hIR, hu_outDk], hSu⟩
                          · have hpu : p ≠ u := (mem_leafNeighborsEdge.mp hpx).2.2
                            have hpa1 : p ≠ a₁ := (G.ne_of_adj (mem_leafNeighborsEdge.mp hpx).1).symm
                            refine ⟨by simp [hIR, hlx_outDk p hpx], ?_⟩
                            rw [hOR p hpu hpa1 (hlx_outDk p hpx), hSp0_lx p hpx]
                          · have hp_info := mem_leafNeighborsEdge.mp hpl
                            have hpu : p ≠ u := hp_info.2.2
                            have hpa1 : p ≠ a₁ := fun h => comp_edge_disjoint hT huv p
                              ⟨h ▸ comp_sub_edge hT huv hua1 ha1_ne_v (comp_self hua1),
                               comp_walkOn_mem (comp_self huv) (.cons (by simp [huv_ne.symm]) hp_info.1 (.nil (by simp [hp_info.2.2])))⟩
                            refine ⟨by simp [hIR, hlv_outDk p hpl], ?_⟩
                            rw [hOR p hpu hpa1 (hlv_outDk p hpl), hSp0_lv p hpl])
                      simp only [List.map_nil, sumNat_nil, Nat.add_zero] at hle
                      rw [Fs2_symm G v u]; exact hle
                    have hA := hRun SA compsA hrA (fun x hx1 hx2 hx3 => (hOut x hx1 hx2 (hDk_eq ▸ hx3)).1) hInA' hValA hMA hSAu hSAa1
                    have hB := hRun SB compsB hrB (fun x hx1 hx2 hx3 => (hOut x hx1 hx2 (hDk_eq ▸ hx3)).2) hInB' hValB hMB hSBu hSBa1
                    rw [sumNat_map_add_one] at hSum
                    have hDk_sum : sumNat (Dk.map (fun d => alpha (induceGraph G (comp G a₁ d)))) =
                        alpha (induceGraph G (comp G a₁ d₁)) + sumNat (restD.map (fun d => alpha (induceGraph G (comp G a₁ d)))) := by
                      rw [hDk_eq, List.map_cons, sumNat_cons]
                    simp only [List.length_cons, List.length_append] at hA hB
                    dsimp only [lv, lx, Dk, Fs2] at *
                    omega
              omega

/-- `(D3)` Subcase 3c-iii: `t_v = 0, s_v ≥ 1, t_u = 1, s_u ≥ 1`. -/
private theorem prove_D3_case3c_iii {n : Nat} (_hn : 4 ≤ n) {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    {u v : Fin n} (huv : G.adj u v) (ctx : D3Ctx G u v)
    (htv_zero : (nontrivNeighborsEdge G v u).length = 0)
    (htu_1 : (nontrivNeighborsEdge G u v).length = 1)
    (hlv_pos : 1 ≤ (leafNeighborsEdge G v u).length)
    (hlu_pos : 1 ≤ (leafNeighborsEdge G u v).length) :
    Fs1 G v + Fs2 G u v ≥ alpha G := by
              let lu := leafNeighborsEdge G u v
              let lv := leafNeighborsEdge G v u
              let Au := nontrivNeighborsEdge G u v
              let Bv := nontrivNeighborsEdge G v u
              let Sv₀ := initCfg (singleton v)
              let Sp₀ := initCfg (pair u v)
              have huv_ne := ctx.huv_ne
              have hAu_cs : ∀ a ∈ Au, G.adj u a ∧ 2 ≤ G.deg a := ctx.hAu_cs
              have hSv0_v : Sv₀ v = false := ctx.hSv0_v
              have hSv0_u : Sv₀ u = true := ctx.hSv0_u
              have hSv0_Au : ∀ a ∈ Au, ∀ x, comp G u a x = true → Sv₀ x = true := ctx.hSv0_Au
              have hSv0_lu : ∀ l ∈ lu, Sv₀ l = true := ctx.hSv0_lu
              have hSv0_lv : ∀ l ∈ lv, Sv₀ l = true := ctx.hSv0_lv
              have hSp0_u : Sp₀ u = false := ctx.hSp0_u
              have hSp0_v : Sp₀ v = false := ctx.hSp0_v
              have hSp0_Au : ∀ a ∈ Au, ∀ x, comp G u a x = true → Sp₀ x = true := ctx.hSp0_Au
              have hSp0_lu : ∀ l ∈ lu, Sp₀ l = true := ctx.hSp0_lu
              have hSp0_lv : ∀ l ∈ lv, Sp₀ l = true := ctx.hSp0_lv
              have hv_outA : inComps G u Au v = false := ctx.hv_outA
              have hlu_outA : ∀ l ∈ lu, inComps G u Au l = false := ctx.hlu_outA
              have hlv_outA : ∀ l ∈ lv, inComps G u Au l = false := ctx.hlv_outA
              have halpha_edge := alpha_le_at_edge hT huv
              have hBv_nil : Bv = [] := List.eq_nil_of_length_eq_zero htv_zero
              have htu_1' : Au.length = 1 := htu_1
              obtain ⟨a₁, hAu_sing⟩ := exists_eq_singleton_of_len_one htu_1'
              have ha1_info := hAu_cs a₁ (hAu_sing ▸ List.mem_cons_self)
              have hua1 : G.adj u a₁ := ha1_info.1
              have ha1_deg : 2 ≤ G.deg a₁ := ha1_info.2
              have ha1_ne_v : a₁ ≠ v := (mem_nontrivNeighborsEdge.mp (hAu_sing ▸ List.mem_cons_self)).2.2
              have hlu_ne : lu ≠ [] := by intro h; dsimp only [lu] at h; rw [h] at hlu_pos; simp at hlu_pos
              have hlv_ne : lv ≠ [] := by intro h; dsimp only [lv] at h; rw [h] at hlv_pos; simp at hlv_pos
              obtain ⟨l₁, lu', hlu_eq⟩ := List.exists_cons_of_ne_nil hlu_ne
              obtain ⟨y₁, lv', hlv_eq⟩ := List.exists_cons_of_ne_nil hlv_ne
              have hl1_mem : l₁ ∈ lu := hlu_eq ▸ List.mem_cons_self
              have hy1_mem : y₁ ∈ lv := hlv_eq ▸ List.mem_cons_self
              have hl1_info := mem_leafNeighborsEdge.mp hl1_mem
              have hy1_info := mem_leafNeighborsEdge.mp hy1_mem
              let pA := ihPairedComp hT ih hua1 ha1_deg
              have ha1_ne_y1 : a₁ ≠ y₁ := fun h => comp_edge_disjoint hT huv y₁
                ⟨h ▸ comp_sub_edge hT huv hua1 ha1_ne_v (comp_self hua1),
                 comp_walkOn_mem (comp_self huv) (.cons (by simp [huv_ne.symm]) hy1_info.1 (.nil (by simp [hy1_info.2.2])))⟩
              have ha1_ne_l1 : a₁ ≠ l₁ := fun h => by have := hl1_info.2.1; subst h; omega
              have hl1_ne_y1 : l₁ ≠ y₁ := fun h => comp_edge_disjoint hT huv l₁
                ⟨comp_walkOn_mem (comp_self (G.symm huv)) (.cons (by simp [huv_ne]) hl1_info.1 (.nil (by simp [hl1_info.2.2]))),
                 h ▸ comp_walkOn_mem (comp_self huv) (.cons (by simp [huv_ne.symm]) hy1_info.1 (.nil (by simp [hy1_info.2.2])))⟩
              have hl1_not_lu' : l₁ ∉ lu' := (List.nodup_cons.mp (by rw [← hlu_eq]; exact nodup_leafNeighborsEdge G u v)).1
              have hnd_lu' : lu'.Nodup := (List.nodup_cons.mp (by rw [← hlu_eq]; exact nodup_leafNeighborsEdge G u v)).2
              have hy1_not_lv' : y₁ ∉ lv' := (List.nodup_cons.mp (by rw [← hlv_eq]; exact nodup_leafNeighborsEdge G v u)).1
              have hnd_lv' : lv'.Nodup := (List.nodup_cons.mp (by rw [← hlv_eq]; exact nodup_leafNeighborsEdge G v u)).2
              have hlu_disj_lv : ∀ x, x ∈ lu → x ∈ lv → False := fun x hx1 hx2 => by
                have h1 := mem_leafNeighborsEdge.mp hx1; have h2 := mem_leafNeighborsEdge.mp hx2
                exact comp_edge_disjoint hT huv x
                  ⟨comp_walkOn_mem (comp_self (G.symm huv)) (.cons (by simp [huv_ne]) h1.1 (.nil (by simp [h1.2.2]))),
                   comp_walkOn_mem (comp_self huv) (.cons (by simp [huv_ne.symm]) h2.1 (.nil (by simp [h2.2.2])))⟩
              -- Run 1 from `Sv₀`: `a₁ → u → v`, `y₁ → v → u`, `l₁ → u → v` (+ `y₂ → v → y₁` if `s_v ≥ 2`)
              let Sv₁ := moveCfg Sv₀ a₁ u v
              have hr1 : Reach G Sv₀ Sv₁ :=
                (Reach.refl Sv₀).move a₁ u v (G.symm hua1) huv
                  (hSv0_Au a₁ (hAu_sing ▸ List.mem_cons_self) a₁ (comp_self hua1)) hSv0_u hSv0_v
              have hSv1_y1 : Sv₁ y₁ = true := by
                dsimp [Sv₁]; rw [moveCfg_other Sv₀ ha1_ne_y1.symm hy1_info.2.2 (G.ne_of_adj hy1_info.1).symm, hSv0_lv y₁ hy1_mem]
              have hSv1_v : Sv₁ v = true := moveCfg_z Sv₀ ha1_ne_v huv_ne
              have hSv1_u : Sv₁ u = false := moveCfg_y Sv₀ (G.ne_of_adj hua1).symm
              let Sv₂ := moveCfg Sv₁ y₁ v u
              have hr2 : Reach G Sv₀ Sv₂ := hr1.move y₁ v u (G.symm hy1_info.1) (G.symm huv) hSv1_y1 hSv1_v hSv1_u
              have hSv2_l1 : Sv₂ l₁ = true := by
                dsimp [Sv₂]; rw [moveCfg_other Sv₁ hl1_ne_y1 hl1_info.2.2 (G.ne_of_adj hl1_info.1).symm]
                dsimp [Sv₁]; rw [moveCfg_other Sv₀ ha1_ne_l1.symm (G.ne_of_adj hl1_info.1).symm hl1_info.2.2, hSv0_lu l₁ hl1_mem]
              have hSv2_u : Sv₂ u = true := moveCfg_z Sv₁ hy1_info.2.2 huv_ne.symm
              have hSv2_v : Sv₂ v = false := moveCfg_y Sv₁ (G.ne_of_adj hy1_info.1).symm
              let Sv₃ := moveCfg Sv₂ l₁ u v
              have hr3 : Reach G Sv₀ Sv₃ := hr2.move l₁ u v (G.symm hl1_info.1) huv hSv2_l1 hSv2_u hSv2_v
              have hSv3_u : Sv₃ u = false := moveCfg_y Sv₂ (G.ne_of_adj hl1_info.1).symm
              have hSv3_v : Sv₃ v = true := moveCfg_z Sv₂ hl1_info.2.2 huv_ne
              have hSv3_y1 : Sv₃ y₁ = false := by
                dsimp [Sv₃]; rw [moveCfg_other Sv₂ hl1_ne_y1.symm hy1_info.2.2 (G.ne_of_adj hy1_info.1).symm]
                exact moveCfg_x Sv₁ _ _ _
              have hSv3_a1 : Sv₃ a₁ = false := by
                dsimp [Sv₃]; rw [moveCfg_other Sv₂ ha1_ne_l1 (G.ne_of_adj hua1).symm ha1_ne_v]
                dsimp [Sv₂]; rw [moveCfg_other Sv₁ ha1_ne_y1 ha1_ne_v (G.ne_of_adj hua1).symm]
                exact moveCfg_x Sv₀ _ _ _
              have hSv3_A1_rest : ∀ x, comp G u a₁ x = true → x ≠ a₁ → Sv₃ x = true := by
                intro x hx hxa1
                have hxu : x ≠ u := comp_ne_r hx
                have hxv : x ≠ v := fun h => ha1_ne_v (comp_unique hT hua1 huv hx (by rw [h]; exact comp_self huv))
                have hxl1 : x ≠ l₁ := fun h => by
                  have := hlu_outA l₁ hl1_mem; rw [hAu_sing, inComps_cons, ← h, hx] at this; simp at this
                have hxy1 : x ≠ y₁ := fun h => by
                  have := hlv_outA y₁ hy1_mem; rw [hAu_sing, inComps_cons, ← h, hx] at this; simp at this
                dsimp [Sv₃]; rw [moveCfg_other Sv₂ hxl1 hxu hxv]
                dsimp [Sv₂]; rw [moveCfg_other Sv₁ hxy1 hxv hxu]
                dsimp [Sv₁]; rw [moveCfg_other Sv₀ hxa1 hxu hxv]
                exact hSv0_Au a₁ (hAu_sing ▸ List.mem_cons_self) x hx
              let cA1 := mkCompAt hT hua1 pA.ac
              have hcA1_in : ∀ x, inAnyComp [cA1.1] x = inComps G u Au x := fun x => by
                change (cA1.1.emb.inSet x || false) = _; rw [Bool.or_false, cA1.2.1, hAu_sing, inComps_cons, inComps_nil, Bool.or_false]
              have hIB_nil : ∀ x, inAnyComp ([] : List (CompData G)) x = inComps G v Bv x := fun x => by rw [hBv_nil]; rfl
              have hVA1 : CompListValid [cA1.1] :=
                CompListValid_cons_comp hT hua1 cA1.2.1 CompListValid.nil (cs := []) (fun _ => rfl) (by simp) (fun _ h => by simp at h)
              -- Run 2 from `Sp₀`: `gadget_G1` pairing `(a₁, l₁)` at hole `u`
              have hSp0_a1 : Sp₀ a₁ = true := hSp0_Au a₁ (hAu_sing ▸ List.mem_cons_self) a₁ (comp_self hua1)
              have hSp0_a1' : Sp₀ pA.c' = true := hSp0_Au a₁ (hAu_sing ▸ List.mem_cons_self) pA.c' pA.mem_c'
              have ha1'_ne_l1 : l₁ ≠ pA.c' := fun h => by
                have := hlu_outA l₁ hl1_mem; rw [h, hAu_sing, inComps_cons, pA.mem_c'] at this; simp at this
              let Sp₁ := clearHoles Sp₀ [pA.c', l₁]
              have hrp1 : Reach G Sp₀ Sp₁ :=
                gadget_G1 hua1 pA.adj_cc' hl1_info.1 hSp0_u hSp0_a1 hSp0_a1' (hSp0_lu l₁ hl1_mem) ha1_ne_l1.symm ha1'_ne_l1
              let cA1' := mkCompAt hT hua1 pA.ac'
              have hcA1'_in : ∀ x, inAnyComp [cA1'.1] x = inComps G u Au x := fun x => by
                change (cA1'.1.emb.inSet x || false) = _; rw [Bool.or_false, cA1'.2.1, hAu_sing, inComps_cons, inComps_nil, Bool.or_false]
              have hVA1' : CompListValid [cA1'.1] :=
                CompListValid_cons_comp hT hua1 cA1'.2.1 CompListValid.nil (cs := []) (fun _ => rfl) (by simp) (fun _ h => by simp at h)
              have hMA1' : ∀ d ∈ [cA1'.1], ∀ a : Fin d.m, Sp₁ (d.emb.toFun a) = !(d.hole a) := by
                intro d hd a; rcases List.mem_singleton.mp hd with rfl
                apply cA1'.2.2.1 Sp₁; intro x hx
                rw [pA.ac'_eq]; dsimp [Sp₁]
                by_cases hxp : x = pA.c'
                · subst hxp; simp [clearHoles_mem]
                · have hxl1 : x ≠ l₁ := fun h => by
                    have := hlu_outA l₁ hl1_mem; rw [hAu_sing, inComps_cons, ← h, hx] at this; simp at this
                  rw [clearHoles_not_mem _ (by simp [hxp, hxl1]), hSp0_Au a₁ (hAu_sing ▸ List.mem_cons_self) x hx]
                  simp [hxp]
              have hSp1_u : Sp₁ u = false := by
                dsimp [Sp₁]; rw [clearHoles_not_mem _ (by simp [(comp_ne_r pA.mem_c').symm, G.ne_of_adj hl1_info.1]), hSp0_u]
              have hSp1_v : Sp₁ v = false := by
                have ha1'_ne_v : pA.c' ≠ v := fun h => ha1_ne_v (comp_unique hT hua1 huv pA.mem_c' (by rw [h]; exact comp_self huv))
                dsimp [Sp₁]; rw [clearHoles_not_mem _ (by simp [ha1'_ne_v.symm, hl1_info.2.2.symm]), hSp0_v]
              have hnd_lu'_lv : (lu' ++ lv).Nodup := List.nodup_append.mpr
                ⟨hnd_lu', nodup_leafNeighborsEdge G v u, fun x hx y hy heq =>
                  hlu_disj_lv x (hlu_eq ▸ List.mem_cons_of_mem _ hx) (heq ▸ hy)⟩
              have hpegs2 : ∀ p ∈ lu' ++ lv, inAnyComp ([cA1'.1] ++ []) p = false ∧ Sp₁ p = true := by
                intro p hp; rcases List.mem_append.mp hp with hpu | hpv
                · have hp_lu : p ∈ lu := hlu_eq ▸ List.mem_cons_of_mem _ hpu
                  have hpa1' : p ≠ pA.c' := fun h => by
                    have := hlu_outA p hp_lu; rw [hAu_sing, inComps_cons, h, pA.mem_c'] at this; simp at this
                  have hpl1 : p ≠ l₁ := fun h => hl1_not_lu' (h ▸ hpu)
                  refine ⟨by simp [hcA1'_in, hlu_outA p hp_lu], ?_⟩
                  dsimp [Sp₁]; rw [clearHoles_not_mem _ (by simp [hpa1', hpl1]), hSp0_lu p hp_lu]
                · have hpa1' : p ≠ pA.c' := fun h => by
                    have := hlv_outA p hpv; rw [hAu_sing, inComps_cons, h, pA.mem_c'] at this; simp at this
                  have hpl1 : p ≠ l₁ := fun h => hlu_disj_lv l₁ hl1_mem (h ▸ hpv)
                  refine ⟨by simp [hcA1'_in, hlv_outA p hpv], ?_⟩
                  dsimp [Sp₁]; rw [clearHoles_not_mem _ (by simp [hpa1', hpl1]), hSp0_lv p hpv]
              have hRun2 := edge_pegs_combine_bound hT huv hrp1 [cA1'.1] [] hVA1' CompListValid.nil
                hcA1'_in hIB_nil hMA1' (fun _ h => by simp at h)
                (fun _ h => Bool.noConfusion (hSp1_u.symm.trans h))
                (fun _ h => Bool.noConfusion (hSp1_v.symm.trans h))
                (lu' ++ lv) hnd_lu'_lv hpegs2
              simp only [List.length_append, List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at hRun2
              rw [cA1'.2.2.2] at hRun2
              have hlu_len : lu.length = lu'.length + 1 := by rw [hlu_eq]; simp
              have hP2_A1 := pA.sum_ge
              dsimp only [Au, Bv] at hAu_sing hBv_nil
              rw [hAu_sing, hBv_nil] at halpha_edge
              simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at halpha_edge
              -- Split Run 1 on `lv' = []` vs `lv' = y₂ :: lv''`
              cases hlv'_eq : lv' with
              | nil =>
                have hlv_len1 : lv.length = 1 := by rw [hlv_eq, hlv'_eq]; simp
                have hv_not_lu' : v ∉ lu' := fun h => (mem_leafNeighborsEdge.mp (hlu_eq ▸ List.mem_cons_of_mem _ h)).2.2 rfl
                have hMA1 : ∀ d ∈ [cA1.1], ∀ a : Fin d.m, Sv₃ (d.emb.toFun a) = !(d.hole a) := by
                  intro d hd a; rcases List.mem_singleton.mp hd with rfl
                  apply cA1.2.2.1 Sv₃; intro x hx
                  rw [pA.ac_eq]; by_cases hxa1 : x = a₁
                  · subst hxa1; simp [hSv3_a1]
                  · rw [hSv3_A1_rest x hx hxa1]; simp [hxa1]
                have hSv3_iso : ∀ y, Sv₃ v = true → G.adj v y → Sv₃ y = false ∧ inAnyComp ([cA1.1] ++ []) y = false := by
                  intro y _ hvy
                  by_cases hyu : y = u
                  · subst hyu; exact ⟨hSv3_u, by simp [hcA1_in, inComps_r_false]⟩
                  · have hy_outA : inComps G u Au y = false := by
                      rw [Bool.eq_false_iff]; intro hin
                      obtain ⟨a, ha, hya⟩ := (inComps_iff G u Au y).mp hin
                      exact comp_edge_disjoint hT huv y
                        ⟨comp_sub_edge hT huv (hAu_cs a ha).1 (mem_nontrivNeighborsEdge.mp ha).2.2 hya,
                         comp_walkOn_mem (comp_self huv) (.cons (by simp [huv_ne.symm]) hvy (.nil (by simp [hyu])))⟩
                    have hny_in : inAnyComp ([cA1.1] ++ []) y = false := by simp [hcA1_in, hy_outA]
                    have hy_deg := deg_pos_of_adj (G.symm hvy)
                    have hy_deg1 : G.deg y = 1 := by
                      by_cases hd1 : G.deg y = 1
                      · exact hd1
                      · exfalso
                        have hm : y ∈ Bv := mem_nontrivNeighborsEdge.mpr ⟨hvy, by omega, hyu⟩
                        dsimp only [Bv] at hm hBv_nil; rw [hBv_nil] at hm; simp at hm
                    have hm : y ∈ lv := mem_leafNeighborsEdge.mpr ⟨hvy, hy_deg1, hyu⟩
                    rw [hlv_eq, hlv'_eq] at hm
                    rcases List.mem_singleton.mp hm with rfl
                    exact ⟨hSv3_y1, hny_in⟩
                have hpegs1 : ∀ p ∈ v :: lu', inAnyComp ([cA1.1] ++ []) p = false ∧ Sv₃ p = true := by
                  intro p hp; rcases List.mem_cons.mp hp with rfl | hpu
                  · exact ⟨by simp [hcA1_in, hv_outA], hSv3_v⟩
                  · have hp_lu : p ∈ lu := hlu_eq ▸ List.mem_cons_of_mem _ hpu
                    have hpl1 : p ≠ l₁ := fun h => hl1_not_lu' (h ▸ hpu)
                    have hp_info := mem_leafNeighborsEdge.mp hp_lu
                    have hpa1 : p ≠ a₁ := fun h => by
                      have := hlu_outA p hp_lu; dsimp only [Au] at this hAu_sing
                      rw [hAu_sing, inComps_cons, h, comp_self hua1] at this; simp at this
                    have hpy1 : p ≠ y₁ := fun h => hlu_disj_lv p hp_lu (h ▸ hy1_mem)
                    refine ⟨by simp [hcA1_in, hlu_outA p hp_lu], ?_⟩
                    dsimp [Sv₃]; rw [moveCfg_other Sv₂ hpl1 (G.ne_of_adj hp_info.1).symm hp_info.2.2]
                    dsimp [Sv₂]; rw [moveCfg_other Sv₁ hpy1 hp_info.2.2 (G.ne_of_adj hp_info.1).symm]
                    dsimp [Sv₁]; rw [moveCfg_other Sv₀ hpa1 (G.ne_of_adj hp_info.1).symm hp_info.2.2, hSv0_lu p hp_lu]
                have hRun1 := edge_pegs_combine_bound hT huv hr3 [cA1.1] [] hVA1 CompListValid.nil
                  hcA1_in hIB_nil hMA1 (fun _ h => by simp at h)
                  (fun _ h => Bool.noConfusion (hSv3_u.symm.trans h))
                  hSv3_iso (v :: lu') (List.nodup_cons.mpr ⟨hv_not_lu', hnd_lu'⟩) hpegs1
                simp only [List.length_cons, List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at hRun1
                rw [cA1.2.2.2] at hRun1
                have hcA0 := le_Fs1_of_reach_indep pA.reach0 pA.indep0
                have hcA1 := le_Fs1_of_reach_indep pA.reach1 pA.indep1
                change _ ≤ Fs1 G v at hRun1
                change _ ≤ Fs2 G u v at hRun2
                dsimp only [lu, lv] at hRun1 hRun2 hlu_len hlv_len1 halpha_edge ⊢
                by_cases h0 : (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0 <;>
                  simp only [h0, ↓reduceIte] at halpha_edge <;> omega
              | cons y₂ lv'' =>
                have hlv_len : lv.length = lv''.length + 2 := by rw [hlv_eq, hlv'_eq]; simp
                have hy2_mem : y₂ ∈ lv := by rw [hlv_eq, hlv'_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
                have hy2_info := mem_leafNeighborsEdge.mp hy2_mem
                have hy2_ne_y1 : y₂ ≠ y₁ := fun h => hy1_not_lv' (hlv'_eq ▸ (h ▸ List.mem_cons_self))
                have hy2_ne_l1 : y₂ ≠ l₁ := fun h => hlu_disj_lv l₁ hl1_mem (h ▸ hy2_mem)
                have hy2_ne_a1 : y₂ ≠ a₁ := fun h => by
                  have := hlv_outA y₂ hy2_mem; dsimp only [Au] at this hAu_sing
                  rw [hAu_sing, inComps_cons, h, comp_self hua1] at this; simp at this
                have hSv3_y2 : Sv₃ y₂ = true := by
                  dsimp [Sv₃]; rw [moveCfg_other Sv₂ hy2_ne_l1 hy2_info.2.2 (G.ne_of_adj hy2_info.1).symm]
                  dsimp [Sv₂]; rw [moveCfg_other Sv₁ hy2_ne_y1 (G.ne_of_adj hy2_info.1).symm hy2_info.2.2]
                  dsimp [Sv₁]; rw [moveCfg_other Sv₀ hy2_ne_a1 hy2_info.2.2 (G.ne_of_adj hy2_info.1).symm, hSv0_lv y₂ hy2_mem]
                let Sv₄ := moveCfg Sv₃ y₂ v y₁
                have hr4 : Reach G Sv₀ Sv₄ := hr3.move y₂ v y₁ (G.symm hy2_info.1) hy1_info.1 hSv3_y2 hSv3_v hSv3_y1
                have hSv4_u : Sv₄ u = false := by
                  dsimp [Sv₄]; rw [moveCfg_other Sv₃ hy2_info.2.2.symm huv_ne hy1_info.2.2.symm, hSv3_u]
                have hSv4_v : Sv₄ v = false := moveCfg_y Sv₃ (G.ne_of_adj hy2_info.1).symm
                have hSv4_y1 : Sv₄ y₁ = true := moveCfg_z Sv₃ hy2_ne_y1 (G.ne_of_adj hy1_info.1)
                have hSv4_a1 : Sv₄ a₁ = false := by
                  dsimp [Sv₄]; rw [moveCfg_other Sv₃ hy2_ne_a1.symm ha1_ne_v ha1_ne_y1, hSv3_a1]
                have hMA1 : ∀ d ∈ [cA1.1], ∀ a : Fin d.m, Sv₄ (d.emb.toFun a) = !(d.hole a) := by
                  intro d hd a; rcases List.mem_singleton.mp hd with rfl
                  apply cA1.2.2.1 Sv₄; intro x hx
                  rw [pA.ac_eq]; by_cases hxa1 : x = a₁
                  · subst hxa1; simp [hSv4_a1]
                  · have hxy2 : x ≠ y₂ := fun h => by
                      have := hlv_outA y₂ hy2_mem; dsimp only [Au] at this hAu_sing
                      rw [hAu_sing, inComps_cons, ← h, hx] at this; simp at this
                    have hxv : x ≠ v := fun h => ha1_ne_v (comp_unique hT hua1 huv hx (by rw [h]; exact comp_self huv))
                    have hxy1 : x ≠ y₁ := fun h => by
                      have := hlv_outA y₁ hy1_mem; dsimp only [Au] at this hAu_sing
                      rw [hAu_sing, inComps_cons, ← h, hx] at this; simp at this
                    dsimp [Sv₄]; rw [moveCfg_other Sv₃ hxy2 hxv hxy1, hSv3_A1_rest x hx hxa1]
                    simp [hxa1]
                have hy2_not_lv'' : y₂ ∉ lv'' := (List.nodup_cons.mp (hlv'_eq ▸ hnd_lv')).1
                have hnd_lv'' : lv''.Nodup := (List.nodup_cons.mp (hlv'_eq ▸ hnd_lv')).2
                have hnd_pegs1 : (y₁ :: (lu' ++ lv'')).Nodup := by
                  refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hnd_lu', hnd_lv'', fun x hx y hy heq =>
                    hlu_disj_lv x (hlu_eq ▸ List.mem_cons_of_mem _ hx) (hlv_eq ▸ List.mem_cons_of_mem _ (hlv'_eq ▸ List.mem_cons_of_mem _ (heq ▸ hy)))⟩⟩
                  simp only [List.mem_append]; rintro (h | h)
                  · exact hlu_disj_lv y₁ (hlu_eq ▸ List.mem_cons_of_mem _ h) hy1_mem
                  · exact hy1_not_lv' (hlv'_eq ▸ List.mem_cons_of_mem _ h)
                have hpegs1 : ∀ p ∈ y₁ :: (lu' ++ lv''), inAnyComp ([cA1.1] ++ []) p = false ∧ Sv₄ p = true := by
                  intro p hp; simp only [List.mem_cons, List.mem_append] at hp
                  rcases hp with rfl | hpu | hpv
                  · exact ⟨by simp [hcA1_in, hlv_outA p hy1_mem], hSv4_y1⟩
                  · have hp_lu : p ∈ lu := hlu_eq ▸ List.mem_cons_of_mem _ hpu
                    have hp_info := mem_leafNeighborsEdge.mp hp_lu
                    have hpy2 : p ≠ y₂ := fun h => hlu_disj_lv p hp_lu (h ▸ hy2_mem)
                    have hpy1 : p ≠ y₁ := fun h => hlu_disj_lv p hp_lu (h ▸ hy1_mem)
                    have hpl1 : p ≠ l₁ := fun h => hl1_not_lu' (h ▸ hpu)
                    have hpa1 : p ≠ a₁ := fun h => by
                      have := hlu_outA p hp_lu; dsimp only [Au] at this hAu_sing
                      rw [hAu_sing, inComps_cons, h, comp_self hua1] at this; simp at this
                    refine ⟨by simp [hcA1_in, hlu_outA p hp_lu], ?_⟩
                    dsimp [Sv₄]; rw [moveCfg_other Sv₃ hpy2 hp_info.2.2 hpy1]
                    dsimp [Sv₃]; rw [moveCfg_other Sv₂ hpl1 (G.ne_of_adj hp_info.1).symm hp_info.2.2]
                    dsimp [Sv₂]; rw [moveCfg_other Sv₁ hpy1 hp_info.2.2 (G.ne_of_adj hp_info.1).symm]
                    dsimp [Sv₁]; rw [moveCfg_other Sv₀ hpa1 (G.ne_of_adj hp_info.1).symm hp_info.2.2, hSv0_lu p hp_lu]
                  · have hp_lv : p ∈ lv := hlv_eq ▸ List.mem_cons_of_mem _ (hlv'_eq ▸ List.mem_cons_of_mem _ hpv)
                    have hp_info := mem_leafNeighborsEdge.mp hp_lv
                    have hpy2 : p ≠ y₂ := fun h => hy2_not_lv'' (h ▸ hpv)
                    have hpy1 : p ≠ y₁ := fun h => hy1_not_lv' (hlv'_eq ▸ List.mem_cons_of_mem _ (h ▸ hpv))
                    have hpl1 : p ≠ l₁ := fun h => hlu_disj_lv l₁ hl1_mem (h ▸ hp_lv)
                    have hpa1 : p ≠ a₁ := fun h => by
                      have := hlv_outA p hp_lv; dsimp only [Au] at this hAu_sing
                      rw [hAu_sing, inComps_cons, h, comp_self hua1] at this; simp at this
                    refine ⟨by simp [hcA1_in, hlv_outA p hp_lv], ?_⟩
                    dsimp [Sv₄]; rw [moveCfg_other Sv₃ hpy2 (G.ne_of_adj hp_info.1).symm hpy1]
                    dsimp [Sv₃]; rw [moveCfg_other Sv₂ hpl1 hp_info.2.2 (G.ne_of_adj hp_info.1).symm]
                    dsimp [Sv₂]; rw [moveCfg_other Sv₁ hpy1 (G.ne_of_adj hp_info.1).symm hp_info.2.2]
                    dsimp [Sv₁]; rw [moveCfg_other Sv₀ hpa1 hp_info.2.2 (G.ne_of_adj hp_info.1).symm, hSv0_lv p hp_lv]
                have hRun1 := edge_pegs_combine_bound hT huv hr4 [cA1.1] [] hVA1 CompListValid.nil
                  hcA1_in hIB_nil hMA1 (fun _ h => by simp at h)
                  (fun _ h => Bool.noConfusion (hSv4_u.symm.trans h))
                  (fun _ h => Bool.noConfusion (hSv4_v.symm.trans h))
                  (y₁ :: (lu' ++ lv'')) hnd_pegs1 hpegs1
                simp only [List.length_cons, List.length_append, List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at hRun1
                rw [cA1.2.2.2] at hRun1
                have hcA0 := le_Fs1_of_reach_indep pA.reach0 pA.indep0
                have hcA1 := le_Fs1_of_reach_indep pA.reach1 pA.indep1
                change _ ≤ Fs1 G v at hRun1
                change _ ≤ Fs2 G u v at hRun2
                dsimp only [lu, lv] at hRun1 hRun2 hlu_len hlv_len halpha_edge ⊢
                by_cases h0 : (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0 <;>
                  simp only [h0, ↓reduceIte] at halpha_edge <;> omega

/-- Part 3 `(D3)`: for `n ≥ 4`, every ordered edge `(u, v)` satisfies `Fs1 G v + Fs2 G u v ≥ alpha G`. -/
private theorem prove_D3 {n : Nat} (hn : 4 ≤ n) {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H) :
    ∀ u v : Fin n, G.adj u v → Fs1 G v + Fs2 G u v ≥ alpha G := by
  intro u v huv
  have ctx := mkD3Ctx hT huv
  have huv_ne := ctx.huv_ne
  let lv := leafNeighborsEdge G v u
  let Au := nontrivNeighborsEdge G u v
  let Bv := nontrivNeighborsEdge G v u
  let Sv₀ := initCfg (singleton v)
  have hBv_cs : ∀ b ∈ Bv, G.adj v b ∧ 2 ≤ G.deg b := ctx.hBv_cs
  have hD2 := prove_D2 hn hT ih u v huv
  have hP3 := prove_P3 hn hT ih v
  have hu_not_Bv := ctx.hu_not_Bv
  have hSv0_v : Sv₀ v = false := ctx.hSv0_v
  have hSv0_lv : ∀ l ∈ lv, Sv₀ l = true := ctx.hSv0_lv
  have hlv_outB : ∀ l ∈ lv, inComps G v Bv l = false := ctx.hlv_outB
  have h_u_leaf := ctx.h_u_leaf
  have h_u_nontriv := ctx.h_u_nontriv
  by_cases htv_even : Bv.length % 2 = 0
  · by_cases htu_even : Au.length % 2 = 0
    · by_cases h2_or : 2 ≤ Au.length ∨ 2 ≤ Bv.length
      · exact prove_D3_case2bc hn hT ih huv ctx htv_even htu_even h2_or
      · have htu_zero : Au.length = 0 := by dsimp only [Au] at htu_even h2_or ⊢; omega
        have htv_zero : Bv.length = 0 := by dsimp only [Bv] at htv_even h2_or ⊢; omega
        exact prove_D3_case2a hn hT ih huv ctx htu_zero htv_zero
    · have htu_odd : Au.length % 2 = 1 := by dsimp only [Au] at htu_even ⊢; omega
      by_cases h3ab_or : 2 ≤ Bv.length ∨ lv.length = 0
      · exact prove_D3_case3_ab hn hT ih huv ctx htv_even htu_odd h3ab_or
      · have htv_zero : Bv.length = 0 := by dsimp only [Bv] at htv_even h3ab_or ⊢; omega
        have hlv_pos : 1 ≤ lv.length := by omega
        by_cases h_or : 3 ≤ Au.length ∨ (leafNeighborsEdge G u v).length = 0
        · exact prove_D3_case3c_i_ii hn hT ih huv ctx htv_zero htu_odd hlv_pos h_or
        · have htu_1 : Au.length = 1 := by dsimp only [Au] at htu_odd h_or ⊢; omega
          have hlu_pos : 1 ≤ (leafNeighborsEdge G u v).length := by omega
          exact prove_D3_case3c_iii hn hT ih huv ctx htv_zero htu_1 hlv_pos hlu_pos
  · -- **Case 1: `t_v` odd**
    have htv_odd : Bv.length % 2 = 1 := by dsimp only [Bv] at htv_even ⊢; omega
    by_cases hdeg_u2 : 2 ≤ G.deg u
    · -- Subcase 1a: `|V(T_u)| ≥ 2` (`2 ≤ G.deg u`) -> G1-pair `(u :: Bv)` at hole `v`
      obtain ⟨hiffL, hiffB, hlenL, hsumB⟩ := h_u_nontriv hdeg_u2
      have halpha_v := alpha_le_at_vertex hT v
      have hnd_uBv : (u :: Bv).Nodup := List.nodup_cons.mpr ⟨hu_not_Bv, nodup_nontrivNeighborsEdge G v u⟩
      have huBv_even : (u :: Bv).length % 2 = 0 := by simp only [List.length_cons]; omega
      have huBv_cs : ∀ c ∈ u :: Bv, G.adj v c ∧ 2 ≤ G.deg c := fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hb
        · exact ⟨G.symm huv, hdeg_u2⟩
        · exact hBv_cs c hb
      have hSv0_uBv : ∀ c ∈ u :: Bv, ∀ x, comp G v c x = true → Sv₀ x = true := fun c hc x hx =>
        initCfg_eq_true (singleton_ne (comp_ne_r hx))
      obtain ⟨SA, SB, compsA, compsB, hrA, hrB, hOut, hInA, hInB,
        hValA, hValB, hMA, hMB, hSum⟩ :=
        pairEven_sum_bound hT v (u :: Bv) hnd_uBv huBv_even (fun c hc => (huBv_cs c hc).1)
          (ihPairedList hT ih huBv_cs) Sv₀ hSv0_v hSv0_uBv
      have hInA' : ∀ x, inAnyComp compsA x = inComps G v (nontrivNeighbors G v) x := fun x => by
        rw [hInA x]; refine Bool.eq_iff_iff.mpr ?_; simp only [inComps_iff]; constructor
        · rintro ⟨c, hc, hxc⟩; exact ⟨c, (hiffB c).mpr hc, hxc⟩
        · rintro ⟨c, hc, hxc⟩; exact ⟨c, (hiffB c).mp hc, hxc⟩
      have hInB' : ∀ x, inAnyComp compsB x = inComps G v (nontrivNeighbors G v) x := fun x => by
        rw [hInB x]; refine Bool.eq_iff_iff.mpr ?_; simp only [inComps_iff]; constructor
        · rintro ⟨c, hc, hxc⟩; exact ⟨c, (hiffB c).mpr hc, hxc⟩
        · rintro ⟨c, hc, hxc⟩; exact ⟨c, (hiffB c).mp hc, hxc⟩
      have hl_out : ∀ l ∈ leafNeighbors G v, inComps G v (u :: Bv) l = false := fun l hl => by
        have hl_lv := (hiffL l).mp hl
        have hl_info := mem_leafNeighborsEdge.mp hl_lv
        rw [inComps_cons, Bool.or_eq_false_iff]
        refine ⟨?_, hlv_outB l hl_lv⟩
        rw [Bool.eq_false_iff]; intro hin
        exact comp_edge_disjoint hT huv l ⟨hin, comp_walkOn_mem (comp_self huv) (.cons (by simp [huv_ne.symm]) hl_info.1 (.nil (by simp [hl_info.2.2])))⟩
      have hLA : ∀ l ∈ leafNeighbors G v, SA l = true := fun l hl => by
        rw [(hOut l (hl_out l hl)).1]; exact hSv0_lv l ((hiffL l).mp hl)
      have hLB : ∀ l ∈ leafNeighbors G v, SB l = true := fun l hl => by
        rw [(hOut l (hl_out l hl)).2]; exact hSv0_lv l ((hiffL l).mp hl)
      have hA := vertex_combine_bound hT hrA compsA hValA hInA' hMA
        (by rw [(hOut v (inComps_r_false G v (u :: Bv))).1, hSv0_v]) hLA
      have hB := vertex_combine_bound hT hrB compsB hValB hInB' hMB
        (by rw [(hOut v (inComps_r_false G v (u :: Bv))).2, hSv0_v]) hLB
      rw [sumNat_map_add_one] at hSum
      simp only [List.length_cons, List.map_cons, sumNat_cons] at hSum
      have h1_Tu : 1 ≤ alpha (induceGraph G (comp G v u)) := by
        obtain ⟨a, _⟩ := exists_induceEmb_toFun G (comp_self (G.symm huv))
        have hIa : IsIndep (induceGraph G (comp G v u)) (singleton a) := by
          intro x y hxy ⟨hx, hy⟩; simp only [singleton, decide_eq_true_eq] at hx hy; subst hx hy
          exact (induceGraph G _).loopless _ hxy
        have hc : card (singleton a) = 1 := countP_singleton_eq_one a
        rw [← hc]; exact le_alpha_of_indep hIa
      dsimp only [lv, Bv, Fs1, Fs2] at *
      by_cases hlv0 : (leafNeighbors G v).length = 0 <;>
        simp only [hlv0, ↓reduceIte] at halpha_v <;> omega
    · -- Subcase 1b: `|V(T_u)| = 1` (`G.deg u = 1`, `u` is a leaf at `v`)
      have hu_deg1 : G.deg u = 1 := by have := deg_pos_of_adj huv; omega
      obtain ⟨hiffL, hiffB, hlenL, hsumB⟩ := h_u_leaf hu_deg1
      exact prove_D3_case1b hT ih huv hu_deg1 htv_odd hP3 hiffL hiffB hlenL hsumB

/-! ## Part 4: Proofs of `(P₁)` and `(P₂)` for `n ≥ 4` -/

/-- Any MIS of `G` splits cleanly across any edge `uv`: `α(G) ≤ α(T_u) + α(T_v)`. -/
private theorem alpha_le_sum_comp {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v) :
    alpha G ≤ alpha (induceGraph G (comp G v u)) + alpha (induceGraph G (comp G u v)) := by
  obtain ⟨I, hI, hcard⟩ := exists_indep_of_alpha G
  have hdisj : ∀ x ∈ List.finRange n, ¬ (comp G v u x = true ∧ comp G u v x = true) :=
    fun x _ => comp_edge_disjoint hT huv x
  have heq : card I = (List.finRange n).countP (fun x => (comp G v u x || comp G u v x) && I x) :=
    countP_congr (fun x _ => by rcases comp_edge_cover hT huv x with h1 | h2; simp [h1]; simp [h2])
  have hpart : card I = (List.finRange n).countP (fun x => comp G v u x && I x) +
      (List.finRange n).countP (fun x => comp G u v x && I x) := by
    rw [heq]; exact countP_disjoint_or _ _ _ _ hdisj
  have hu := countP_comp_le_alpha_aux G (comp G v u) I hI
  have hv := countP_comp_le_alpha_aux G (comp G u v) I hI
  omega

private theorem exists_ne_two {n : Nat} (hn : 3 ≤ n) (u v : Fin n) : ∃ w : Fin n, w ≠ u ∧ w ≠ v := by
  by_cases h0 : (0 : Nat) ≠ u.val ∧ (0 : Nat) ≠ v.val
  · exact ⟨⟨0, by omega⟩, fun h => h0.1 (congrArg Fin.val h), fun h => h0.2 (congrArg Fin.val h)⟩
  · by_cases h1 : (1 : Nat) ≠ u.val ∧ (1 : Nat) ≠ v.val
    · exact ⟨⟨1, by omega⟩, fun h => h1.1 (congrArg Fin.val h), fun h => h1.2 (congrArg Fin.val h)⟩
    · exact ⟨⟨2, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega, fun h => by have := congrArg Fin.val h; simp at this; omega⟩

/-- Leaf-edge strengthening: for `n ≥ 4`, if `G.adj u v` and `G.deg v = 1`, then
    `Fs1 G u + Fs1 G v ≥ alpha G + 1`. -/
private theorem prove_P1_leaf_edge {n : Nat} (hn : 4 ≤ n) {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    {u v : Fin n} (huv : G.adj u v) (hv_deg1 : G.deg v = 1) :
    Fs1 G u + Fs1 G v ≥ alpha G + 1 := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  let lu' := leafNeighborsEdge G u v
  let Au := nontrivNeighborsEdge G u v
  have hAu_cs : ∀ a ∈ Au, G.adj u a ∧ 2 ≤ G.deg a := fun a ha =>
    ⟨(mem_nontrivNeighborsEdge.mp ha).1, (mem_nontrivNeighborsEdge.mp ha).2.1⟩
  have hBv_nil : nontrivNeighborsEdge G v u = [] := by
    cases h : nontrivNeighborsEdge G v u with
    | nil => rfl
    | cons b _ =>
      exfalso; obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff v).mp hv_deg1
      have hb := mem_nontrivNeighborsEdge.mp (h ▸ List.mem_cons_self)
      exact hb.2.2 ((huniq b hb.1).trans (huniq u (G.symm huv)).symm)
  have hlv_nil : leafNeighborsEdge G v u = [] := by
    cases h : leafNeighborsEdge G v u with
    | nil => rfl
    | cons l _ =>
      exfalso; obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff v).mp hv_deg1
      have hl := mem_leafNeighborsEdge.mp (h ▸ List.mem_cons_self)
      exact hl.2.2 ((huniq l hl.1).trans (huniq u (G.symm huv)).symm)
  have hIB_nil : ∀ x, inAnyComp ([] : List (CompData G)) x = inComps G v (nontrivNeighborsEdge G v u) x := fun x => by
    rw [hBv_nil]; rfl
  have hv_mem_L : v ∈ leafNeighbors G u := mem_leafNeighbors.mpr ⟨huv, hv_deg1⟩
  have hiffL : ∀ l, l ∈ leafNeighbors G u ↔ l ∈ v :: lu' := fun l => by
    simp only [List.mem_cons, mem_leafNeighbors, mem_leafNeighborsEdge, lu']
    constructor
    · rintro ⟨hul, hdeg⟩
      by_cases hlv : l = v
      · exact Or.inl hlv
      · exact Or.inr ⟨hul, hdeg, hlv⟩
    · rintro (rfl | ⟨hul, hdeg, _⟩)
      · exact ⟨huv, hv_deg1⟩
      · exact ⟨hul, hdeg⟩
  have hiffA : ∀ a, a ∈ nontrivNeighbors G u ↔ a ∈ Au := fun a => by
    simp only [mem_nontrivNeighbors, mem_nontrivNeighborsEdge, Au]
    constructor
    · rintro ⟨hua, hdeg⟩
      refine ⟨hua, hdeg, fun hav => by rw [hav, hv_deg1] at hdeg; omega⟩
    · rintro ⟨hua, hdeg, _⟩; exact ⟨hua, hdeg⟩
  have hv_not_lu' : v ∉ lu' := fun h => (mem_leafNeighborsEdge.mp h).2.2 rfl
  have hnd_vlu : (v :: lu').Nodup := List.nodup_cons.mpr ⟨hv_not_lu', nodup_leafNeighborsEdge G u v⟩
  have hlenL : (leafNeighbors G u).length = 1 + lu'.length := by
    have h1 := nodup_length_eq_of_iff (nodup_leafNeighbors G u) hnd_vlu hiffL
    simpa [List.length_cons, Nat.add_comm] using h1
  have hsumA : sumNat ((nontrivNeighbors G u).map (fun a => alpha (induceGraph G (comp G u a)))) =
      sumNat (Au.map (fun a => alpha (induceGraph G (comp G u a)))) :=
    nodup_sumNat_eq_of_iff (fun a => alpha (induceGraph G (comp G u a)))
      (nodup_nontrivNeighbors G u) (nodup_nontrivNeighborsEdge G u v) hiffA
  have halpha_u := alpha_eq_at_vertex_of_leaves hT u (by omega)
  let Su₀ := initCfg (singleton u)
  have hSu0_u : Su₀ u = false := initCfg_eq_false (singleton_self u)
  have hSu0_v : Su₀ v = true := initCfg_eq_true (singleton_ne huv_ne.symm)
  have hSu0_lu' : ∀ l ∈ lu', Su₀ l = true := fun l hl =>
    initCfg_eq_true (singleton_ne (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm)
  have hSu0_Au : ∀ a ∈ Au, ∀ x, comp G u a x = true → Su₀ x = true := fun _ _ _ hx =>
    initCfg_eq_true (singleton_ne (comp_ne_r hx))
  let Sv₀ := initCfg (singleton v)
  have hSv0_v : Sv₀ v = false := initCfg_eq_false (singleton_self v)
  have hSv0_u : Sv₀ u = true := initCfg_eq_true (singleton_ne huv_ne)
  have hSv0_lu' : ∀ l ∈ lu', Sv₀ l = true := fun l hl =>
    initCfg_eq_true (singleton_ne (mem_leafNeighborsEdge.mp hl).2.2)
  have hSv0_Au : ∀ a ∈ Au, ∀ x, comp G u a x = true → Sv₀ x = true := fun a ha x hx =>
    initCfg_eq_true (singleton_ne (fun h => by
      have ha_info := mem_nontrivNeighborsEdge.mp ha
      exact ha_info.2.2 (comp_unique hT ha_info.1 huv hx (by rw [h]; exact comp_self huv))))
  have hv_outA : inComps G u Au v = false := by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨a, ha, hva⟩ := (inComps_iff G u Au v).mp hin
    exact (mem_nontrivNeighborsEdge.mp ha).2.2 (comp_unique hT (mem_nontrivNeighborsEdge.mp ha).1 huv hva (comp_self huv))
  have hlu'_outA : ∀ l ∈ lu', inComps G u Au l = false := fun l hl => by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨a, ha, hla⟩ := (inComps_iff G u Au l).mp hin
    have hle := comp_unique_neighbor hT (hAu_cs a ha).1 hla (mem_leafNeighborsEdge.mp hl).1
    subst hle; have := (hAu_cs l ha).2; have := (mem_leafNeighborsEdge.mp hl).2.1; omega
  have hAu_in_u : ∀ c, c ∈ Au ↔ c ∈ nontrivNeighbors G u := fun c => (hiffA c).symm
  by_cases htu_zero : Au.length = 0
  · -- `t_u = 0` (star `K_{1, s}` centered at `u`)
    have hAu_nil : Au = [] := List.eq_nil_of_length_eq_zero htu_zero
    have hCr_nil : nontrivNeighbors G u = [] := by
      cases h : nontrivNeighbors G u with
      | nil => rfl
      | cons a _ =>
        have ha := (hiffA a).mp (h ▸ List.mem_cons_self)
        rw [hAu_nil] at ha; simp at ha
    have hCr_in : ∀ x, inAnyComp ([] : List (CompData G)) x = inComps G u (nontrivNeighbors G u) x := fun x => by
      rw [hCr_nil]; rfl
    have hle_u := vertex_combine_bound hT (Reach.refl Su₀) [] CompListValid.nil hCr_in (fun _ h => by simp at h) hSu0_u
      (fun l hl => by
        rcases List.mem_cons.mp ((hiffL l).mp hl) with rfl | hlu
        · exact hSu0_v
        · exact hSu0_lu' l hlu)
    simp only [List.map_nil, sumNat_nil, Nat.add_zero] at hle_u
    obtain ⟨w, hwu, hwv⟩ := exists_ne_two (by omega) u v
    obtain ⟨c, huc, hcw⟩ := comp_cover hT hwu
    have hcv : c ≠ v := fun h => hwv (comp_eq_singleton_of_deg_one huv hv_deg1 w (h ▸ hcw))
    have hc_deg1 : G.deg c = 1 := by
      by_cases hd2 : 2 ≤ G.deg c
      · have hm : c ∈ Au := mem_nontrivNeighborsEdge.mpr ⟨huc, hd2, hcv⟩
        rw [hAu_nil] at hm; simp at hm
      · have := deg_pos_of_adj (G.symm huc); omega
    have hc_mem : c ∈ lu' := mem_leafNeighborsEdge.mpr ⟨huc, hc_deg1, hcv⟩
    let Sv₁ := moveCfg Sv₀ c u v
    have hr_v1 : Reach G Sv₀ Sv₁ :=
      (Reach.refl Sv₀).move c u v (G.symm huc) huv (hSv0_lu' c hc_mem) hSv0_u hSv0_v
    have hSv1_v : Sv₁ v = true := moveCfg_z Sv₀ hcv huv_ne
    have hSv1_u : Sv₁ u = false := moveCfg_y Sv₀ (G.ne_of_adj huc).symm
    have hSv1_v_iso : ∀ y, Sv₁ v = true → G.adj v y → Sv₁ y = false ∧ inAnyComp (([] : List (CompData G)) ++ []) y = false := by
      intro y _ hvy
      obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff v).mp hv_deg1
      have hyu : y = u := (huniq y hvy).trans (huniq u (G.symm huv)).symm
      rw [hyu]; exact ⟨hSv1_u, rfl⟩
    have hIA_nil : ∀ x, inAnyComp ([] : List (CompData G)) x = inComps G u Au x := fun x => by
      rw [hAu_nil]; rfl
    have hle_v := edge_pegs_combine_bound hT (G.symm huv) hr_v1 [] [] CompListValid.nil CompListValid.nil
      hIB_nil hIA_nil (fun _ h => by simp at h) (fun _ h => by simp at h)
      hSv1_v_iso (fun _ h => Bool.noConfusion (hSv1_u.symm.trans h))
      [v] (by simp) (fun p hp => by rw [List.mem_singleton.mp hp]; exact ⟨rfl, hSv1_v⟩)
    simp only [List.length_singleton, List.map_nil, sumNat_nil, Nat.add_zero] at hle_v
    rw [hCr_nil] at halpha_u
    simp only [List.map_nil, sumNat_nil, Nat.add_zero] at halpha_u
    change _ ≤ Fs1 G u at hle_u
    change _ ≤ Fs1 G v at hle_v
    omega
  · by_cases htu_even : Au.length % 2 = 0
    · -- `t_u ≥ 2` even
      have htu_2 : 2 ≤ Au.length := by dsimp only [Au] at htu_zero htu_even ⊢; omega
      obtain ⟨a₁, a₂, restA, hAu_eq⟩ := exists_two_of_len_ge_two htu_2
      have hndAu : (a₁ :: a₂ :: restA).Nodup := by rw [← hAu_eq]; exact nodup_nontrivNeighborsEdge G u v
      have hrestA_even : restA.length % 2 = 0 := by
        have : Au.length = restA.length + 2 := by rw [hAu_eq]; simp
        dsimp only [Au] at htu_even this; omega
      have hAu_cs' : ∀ a ∈ a₁ :: a₂ :: restA, G.adj u a ∧ 2 ≤ G.deg a := fun a ha => hAu_cs a (hAu_eq ▸ ha)
      -- From `u`: `pairEven_sum_bound` on `(u, Au)`
      obtain ⟨SA, SB, cuA, cuB, hrA, hrB, hOutU, hInUA, hInUB, hValUA, hValUB, hMUA, hMUB, hSumU⟩ :=
        pairEven_sum_bound hT u Au (nodup_nontrivNeighborsEdge G u v) htu_even
          (fun a ha => (hAu_cs a ha).1) (ihPairedList hT ih hAu_cs) Su₀ hSu0_u
          (fun a ha x hx => hSu0_Au a ha x hx)
      have hInUA' : ∀ x, inAnyComp cuA x = inComps G u (nontrivNeighbors G u) x := fun x => by
        rw [hInUA x]; refine Bool.eq_iff_iff.mpr ?_; simp only [inComps_iff]
        exact ⟨fun ⟨a, ha, hxa⟩ => ⟨a, (hiffA a).mpr ha, hxa⟩, fun ⟨a, ha, hxa⟩ => ⟨a, (hiffA a).mp ha, hxa⟩⟩
      have hInUB' : ∀ x, inAnyComp cuB x = inComps G u (nontrivNeighbors G u) x := fun x => by
        rw [hInUB x]; refine Bool.eq_iff_iff.mpr ?_; simp only [inComps_iff]
        exact ⟨fun ⟨a, ha, hxa⟩ => ⟨a, (hiffA a).mpr ha, hxa⟩, fun ⟨a, ha, hxa⟩ => ⟨a, (hiffA a).mp ha, hxa⟩⟩
      have hl_outA : ∀ l ∈ leafNeighbors G u, inComps G u Au l = false := fun l hl => by
        rcases List.mem_cons.mp ((hiffL l).mp hl) with rfl | hlu
        · exact hv_outA
        · exact hlu'_outA l hlu
      have hl_true : ∀ l ∈ leafNeighbors G u, Su₀ l = true := fun l hl => by
        rcases List.mem_cons.mp ((hiffL l).mp hl) with rfl | hlu
        · exact hSu0_v
        · exact hSu0_lu' l hlu
      have hAu1 := vertex_combine_bound hT hrA cuA hValUA hInUA' hMUA
        (by rw [(hOutU u (inComps_r_false G u Au)).1, hSu0_u])
        (fun l hl => by rw [(hOutU l (hl_outA l hl)).1]; exact hl_true l hl)
      have hAu2 := vertex_combine_bound hT hrB cuB hValUB hInUB' hMUB
        (by rw [(hOutU u (inComps_r_false G u Au)).2, hSu0_u])
        (fun l hl => by rw [(hOutU l (hl_outA l hl)).2]; exact hl_true l hl)
      -- From `v`: `apply_G2_even_tail` on `(v, u; Au)`
      obtain ⟨VA, VB, cvA, cvB, hrVA, hrVB, hVAu, hVBu, hOutV, hInVA, hInVB, hValVA, hValVB, hMVA, hMVB, hSumV⟩ :=
        apply_G2_even_tail hT ih (G.symm huv) hndAu hrestA_even hAu_cs' Sv₀ hSv0_v hSv0_u
          (fun a ha x hx => hSv0_Au a (hAu_eq ▸ ha) x hx)
      have hInVA' : ∀ x, inAnyComp cvA x = inComps G u Au x := fun x => by rw [hInVA x, hAu_eq]
      have hInVB' : ∀ x, inAnyComp cvB x = inComps G u Au x := fun x => by rw [hInVB x, hAu_eq]
      have hv_outAu' : inComps G u (a₁ :: a₂ :: restA) v = false := by rw [← hAu_eq]; exact hv_outA
      have hAv1 := edge_combine_bound hT (G.symm huv) hrVA [] cvA CompListValid.nil hValVA hIB_nil hInVA'
        (fun _ h => by simp at h) hMVA
        (by rw [(hOutV v huv_ne.symm hv_outAu').1, hSv0_v]) hVAu
        (fun l hl => by rw [hlv_nil] at hl; simp at hl)
        (fun l hl => by
          have hl_ne_u : l ≠ u := (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm
          have hl_out : inComps G u (a₁ :: a₂ :: restA) l = false := by rw [← hAu_eq]; exact hlu'_outA l hl
          rw [(hOutV l hl_ne_u hl_out).1, hSv0_lu' l hl])
      have hAv2 := edge_combine_bound hT (G.symm huv) hrVB [] cvB CompListValid.nil hValVB hIB_nil hInVB'
        (fun _ h => by simp at h) hMVB
        (by rw [(hOutV v huv_ne.symm hv_outAu').2, hSv0_v]) hVBu
        (fun l hl => by rw [hlv_nil] at hl; simp at hl)
        (fun l hl => by
          have hl_ne_u : l ≠ u := (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm
          have hl_out : inComps G u (a₁ :: a₂ :: restA) l = false := by rw [← hAu_eq]; exact hlu'_outA l hl
          rw [(hOutV l hl_ne_u hl_out).2, hSv0_lu' l hl])
      rw [sumNat_map_add_one] at hSumU hSumV
      rw [← hAu_eq] at hSumV
      have hAu_sum : sumNat (Au.map (fun a => alpha (induceGraph G (comp G u a)))) =
          alpha (induceGraph G (comp G u a₁)) + alpha (induceGraph G (comp G u a₂)) +
          sumNat (restA.map (fun a => alpha (induceGraph G (comp G u a)))) := by
        rw [hAu_eq]; simp only [List.map_cons, sumNat_cons]; omega
      have hAu_len : Au.length = restA.length + 2 := by rw [hAu_eq]; simp
      simp only [List.map_nil, sumNat_nil, Nat.add_zero] at hSumV hAv1 hAv2
      change _ ≤ Fs1 G u at hAu1 hAu2
      change _ ≤ Fs1 G v at hAv1 hAv2
      dsimp only [lu', Au] at htu_2 hAu_len hAu1 hAu2 hAv1 hAv2 hSumU hSumV hAu_sum hlenL hsumA halpha_u ⊢
      omega
    · have htu_odd : Au.length % 2 = 1 := by omega
      have hAu_ne : Au ≠ [] := by intro h; rw [h] at htu_zero; exact htu_zero rfl
      obtain ⟨a₁, restA, hAu_eq⟩ := List.exists_cons_of_ne_nil hAu_ne
      have ha1_info := hAu_cs a₁ (hAu_eq ▸ List.mem_cons_self)
      by_cases htu_3 : 3 ≤ Au.length
      · -- `t_u ≥ 3` odd
        obtain ⟨a₁', a₂, a₃, restA', hAu_eq'⟩ := exists_three_of_len_ge_three htu_3
        have hndAu : (a₁' :: a₂ :: a₃ :: restA').Nodup := by rw [← hAu_eq']; exact nodup_nontrivNeighborsEdge G u v
        have hrestA_even : restA'.length % 2 = 0 := by
          have : Au.length = restA'.length + 3 := by rw [hAu_eq']; simp
          dsimp only [Au] at htu_odd this; omega
        have hAu_cs' : ∀ a ∈ a₁' :: a₂ :: a₃ :: restA', G.adj u a ∧ 2 ≤ G.deg a := fun a ha => hAu_cs a (hAu_eq' ▸ ha)
        -- From `u`: `apply_G7_even_tail` on `(u, Au)`
        obtain ⟨SA, SB, cuA, cuB, hrA, hrB, hOutU, hInUA, hInUB, hValUA, hValUB, hMUA, hMUB, hSumU⟩ :=
          apply_G7_even_tail hT ih u hndAu hrestA_even hAu_cs' Su₀ hSu0_u
            (fun a ha x hx => hSu0_Au a (hAu_eq' ▸ ha) x hx)
        have hInUA' : ∀ x, inAnyComp cuA x = inComps G u (nontrivNeighbors G u) x := fun x => by
          rw [hInUA x, ← hAu_eq']; refine Bool.eq_iff_iff.mpr ?_; simp only [inComps_iff]
          exact ⟨fun ⟨a, ha, hxa⟩ => ⟨a, (hiffA a).mpr ha, hxa⟩, fun ⟨a, ha, hxa⟩ => ⟨a, (hiffA a).mp ha, hxa⟩⟩
        have hInUB' : ∀ x, inAnyComp cuB x = inComps G u (nontrivNeighbors G u) x := fun x => by
          rw [hInUB x, ← hAu_eq']; refine Bool.eq_iff_iff.mpr ?_; simp only [inComps_iff]
          exact ⟨fun ⟨a, ha, hxa⟩ => ⟨a, (hiffA a).mpr ha, hxa⟩, fun ⟨a, ha, hxa⟩ => ⟨a, (hiffA a).mp ha, hxa⟩⟩
        have hl_outA : ∀ l ∈ leafNeighbors G u, inComps G u Au l = false := fun l hl => by
          rcases List.mem_cons.mp ((hiffL l).mp hl) with rfl | hlu
          · exact hv_outA
          · exact hlu'_outA l hlu
        have hl_true : ∀ l ∈ leafNeighbors G u, Su₀ l = true := fun l hl => by
          rcases List.mem_cons.mp ((hiffL l).mp hl) with rfl | hlu
          · exact hSu0_v
          · exact hSu0_lu' l hlu
        have hAu1 := vertex_combine_bound hT hrA cuA hValUA hInUA' hMUA
          (by rw [(hOutU u (by rw [← hAu_eq']; exact inComps_r_false G u Au)).1, hSu0_u])
          (fun l hl => by rw [(hOutU l (hAu_eq' ▸ hl_outA l hl)).1]; exact hl_true l hl)
        have hAu2 := vertex_combine_bound hT hrB cuB hValUB hInUB' hMUB
          (by rw [(hOutU u (by rw [← hAu_eq']; exact inComps_r_false G u Au)).2, hSu0_u])
          (fun l hl => by rw [(hOutU l (hAu_eq' ▸ hl_outA l hl)).2]; exact hl_true l hl)
        -- From `v`: `apply_jump_even_tail` on `(v, u; a₁', a₂ :: a₃ :: restA')`
        have htail_even : (a₂ :: a₃ :: restA').length % 2 = 0 := by simp only [List.length_cons]; omega
        obtain ⟨VA, VB, cvA, cvB, hrVA, hrVB, hVAv, hVBv, hVAu, hVBu, hOutV, hInVA, hInVB, hValVA, hValVB, hMVA, hMVB, hSumV⟩ :=
          apply_jump_even_tail hT ih (G.symm huv) hndAu htail_even hAu_cs' Sv₀ hSv0_v hSv0_u
            (fun a ha x hx => hSv0_Au a (hAu_eq' ▸ ha) x hx)
        have hInVA' : ∀ x, inAnyComp cvA x = inComps G u Au x := fun x => by rw [hInVA x, hAu_eq']
        have hInVB' : ∀ x, inAnyComp cvB x = inComps G u Au x := fun x => by rw [hInVB x, hAu_eq']
        have hRunV : ∀ (S : Fin n → Bool) (cA : List (CompData G)),
            Reach G Sv₀ S →
            (∀ x, x ≠ v → x ≠ u → inComps G u Au x = false → S x = Sv₀ x) →
            (∀ x, inAnyComp cA x = inComps G u Au x) →
            CompListValid cA →
            (∀ d ∈ cA, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) →
            S v = true → S u = false →
            (1 + lu'.length) + sumNat (cA.map (fun d => card d.target)) ≤ Fs1 G v := by
          intro S cA hrR hOR hIR hValR hMR hSv hSu
          have hSv_iso : ∀ y, S v = true → G.adj v y → S y = false ∧ inAnyComp ([] ++ cA) y = false := by
            intro y _ hvy
            obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff v).mp hv_deg1
            have hyu : y = u := (huniq y hvy).trans (huniq u (G.symm huv)).symm
            rw [hyu]; refine ⟨hSu, ?_⟩
            rw [inAnyComp_append, hIB_nil, hIR, hBv_nil, inComps_nil, Bool.false_or, inComps_r_false]
          have hle := edge_pegs_combine_bound hT (G.symm huv) hrR [] cA CompListValid.nil hValR
            hIB_nil hIR (fun _ h => by simp at h) hMR hSv_iso
            (fun _ h => Bool.noConfusion (hSu.symm.trans h))
            (v :: lu') hnd_vlu
            (fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hpl
              · exact ⟨by rw [inAnyComp_append, hIB_nil, hIR, hBv_nil, inComps_nil, Bool.false_or]; exact hv_outA, hSv⟩
              · have hp_ne : p ≠ u := (G.ne_of_adj (mem_leafNeighborsEdge.mp hpl).1).symm
                have hp_ne_v : p ≠ v := fun h => hv_not_lu' (h ▸ hpl)
                refine ⟨by rw [inAnyComp_append, hIB_nil, hIR, hBv_nil, inComps_nil, Bool.false_or]; exact hlu'_outA p hpl, ?_⟩
                rw [hOR p hp_ne_v hp_ne (hlu'_outA p hpl), hSv0_lu' p hpl])
          simp only [List.length_cons, List.map_nil, sumNat_nil, Nat.add_zero] at hle
          change _ ≤ Fs1 G v at hle
          omega
        have hAv1 := hRunV VA cvA hrVA (fun x hx1 hx2 hx3 => (hOutV x hx1 hx2 (hAu_eq' ▸ hx3)).1) hInVA' hValVA hMVA hVAv hVAu
        have hAv2 := hRunV VB cvB hrVB (fun x hx1 hx2 hx3 => (hOutV x hx1 hx2 (hAu_eq' ▸ hx3)).2) hInVB' hValVB hMVB hVBv hVBu
        rw [sumNat_map_add_one] at hSumU
        have hSumV' : sumNat (cvA.map (fun d => card d.target)) + sumNat (cvB.map (fun d => card d.target)) ≥
            (alpha (induceGraph G (comp G u a₁')) - 1) +
            (alpha (induceGraph G (comp G u a₂)) + 1) +
            (alpha (induceGraph G (comp G u a₃)) + 1) +
            sumNat (restA'.map (fun a => alpha (induceGraph G (comp G u a)) + 1)) := by
          simpa only [List.map_cons, sumNat_cons, Nat.add_assoc] using hSumV
        rw [sumNat_map_add_one] at hSumV'
        have hAu_sum : sumNat (Au.map (fun a => alpha (induceGraph G (comp G u a)))) =
            alpha (induceGraph G (comp G u a₁')) + alpha (induceGraph G (comp G u a₂)) +
            alpha (induceGraph G (comp G u a₃)) +
            sumNat (restA'.map (fun a => alpha (induceGraph G (comp G u a)))) := by
          rw [hAu_eq']; simp only [List.map_cons, sumNat_cons]; omega
        change _ ≤ Fs1 G u at hAu1 hAu2
        change _ ≤ Fs1 G v at hAv1 hAv2
        dsimp only [lu', Au] at hAu1 hAu2 hAv1 hAv2 hSumU hSumV' hAu_sum hlenL hsumA halpha_u ⊢
        omega
      · -- `t_u = 1` (`Au = [a₁]`): `G1` from `Su₀` + `a₁ → u → v` from `Sv₀` + `(P₂)` on `A₁`
        have htu_1 : Au.length = 1 := by dsimp only [Au] at htu_odd htu_3 ⊢; omega
        have hrestA_nil : restA = [] := by
          have : Au.length = restA.length + 1 := by rw [hAu_eq]; simp
          dsimp only [Au] at htu_1 this; exact List.eq_nil_of_length_eq_zero (by omega)
        have hAu_sing : Au = [a₁] := by rw [hAu_eq, hrestA_nil]
        have hAu_sum : sumNat (Au.map (fun a => alpha (induceGraph G (comp G u a)))) =
            alpha (induceGraph G (comp G u a₁)) := by
          rw [hAu_sing]; simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero]
        have ha1_ne_v : a₁ ≠ v := (mem_nontrivNeighborsEdge.mp (hAu_sing ▸ List.mem_cons_self)).2.2
        let pA := ihPairedComp hT ih ha1_info.1 ha1_info.2
        have hpA'_ne_v : pA.c' ≠ v := fun h => ha1_ne_v
          (comp_unique hT ha1_info.1 huv pA.mem_c' (by rw [h]; exact comp_self huv))
        have hpA'_ne_u : pA.c' ≠ u := comp_ne_r pA.mem_c'
        -- From `Su₀`: G1 `(a₁, pA.c'; v)` leaving `v` hole, `lu'` filled, `A₁` with hole `pA.c'`
        let Su₁ := clearHoles Su₀ [pA.c', v]
        have hr_u1 : Reach G Su₀ Su₁ :=
          gadget_G1 ha1_info.1 pA.adj_cc' huv hSu0_u (hSu0_Au a₁ (hAu_sing ▸ List.mem_cons_self) a₁ (comp_self ha1_info.1))
            (hSu0_Au a₁ (hAu_sing ▸ List.mem_cons_self) pA.c' pA.mem_c') hSu0_v ha1_ne_v.symm hpA'_ne_v.symm
        have hSu1_u : Su₁ u = false := by
          dsimp [Su₁]; rw [clearHoles_not_mem _ (by simp [hpA'_ne_u.symm, huv_ne]), hSu0_u]
        have hSu1_v : Su₁ v = false := by dsimp [Su₁]; exact clearHoles_mem _ (by simp)
        let cA1 := mkCompAt hT ha1_info.1 pA.ac'
        have hcA1_in : ∀ x, inAnyComp [cA1.1] x = inComps G u Au x := fun x => by
          change (cA1.1.emb.inSet x || false) = _; rw [Bool.or_false, cA1.2.1, hAu_sing, inComps_cons, inComps_nil, Bool.or_false]
        have hVA1 : CompListValid [cA1.1] :=
          CompListValid_cons_comp hT ha1_info.1 cA1.2.1 CompListValid.nil (cs := []) (fun _ => rfl) (by simp) (fun _ h => by simp at h)
        have hMA1 : ∀ d ∈ [cA1.1], ∀ a : Fin d.m, Su₁ (d.emb.toFun a) = !(d.hole a) := by
          intro d hd a; rcases List.mem_singleton.mp hd with rfl
          apply cA1.2.2.1 Su₁; intro x hx
          have hxv : x ≠ v := fun h => ha1_ne_v (comp_unique hT ha1_info.1 huv hx (by rw [h]; exact comp_self huv))
          rw [pA.ac'_eq]; by_cases hxp : x = pA.c'
          · subst hxp; simp [clearHoles_mem, Su₁]
          · dsimp [Su₁]; rw [clearHoles_not_mem _ (by simp [hxp, hxv]), hSu0_Au a₁ (hAu_sing ▸ List.mem_cons_self) x hx]; simp [hxp]
        have hle_u := edge_pegs_combine_bound hT huv hr_u1 [cA1.1] [] hVA1 CompListValid.nil
          hcA1_in hIB_nil hMA1 (fun _ h => by simp at h)
          (fun _ h => Bool.noConfusion (hSu1_u.symm.trans h))
          (fun _ h => Bool.noConfusion (hSu1_v.symm.trans h))
          lu' (nodup_leafNeighborsEdge G u v)
          (fun p hp => by
            have hp_pA' : p ≠ pA.c' := fun h => by
              have := hlu'_outA p hp; rw [h, hAu_sing, inComps_cons, pA.mem_c'] at this; simp at this
            have hp_v : p ≠ v := (mem_leafNeighborsEdge.mp hp).2.2
            refine ⟨?_, ?_⟩
            · rw [inAnyComp_append, hcA1_in, hIB_nil, hBv_nil, inComps_nil, Bool.or_false]; exact hlu'_outA p hp
            · dsimp [Su₁]; rw [clearHoles_not_mem _ (by simp [hp_pA', hp_v]), hSu0_lu' p hp])
        simp only [List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at hle_u
        rw [cA1.2.2.2] at hle_u
        -- From `Sv₀`: jump `a₁ → u → v` leaving `v` filled, `u` hole, `lu'` filled, `A₁` with hole `a₁`
        let Sv₁ := moveCfg Sv₀ a₁ u v
        have hr_v1 : Reach G Sv₀ Sv₁ :=
          (Reach.refl Sv₀).move a₁ u v (G.symm ha1_info.1) huv
            (hSv0_Au a₁ (hAu_sing ▸ List.mem_cons_self) a₁ (comp_self ha1_info.1)) hSv0_u hSv0_v
        have hSv1_v : Sv₁ v = true := moveCfg_z Sv₀ ha1_ne_v huv_ne
        have hSv1_u : Sv₁ u = false := moveCfg_y Sv₀ (G.ne_of_adj ha1_info.1).symm
        let cA0 := mkCompAt hT ha1_info.1 pA.ac
        have hcA0_in : ∀ x, inAnyComp [cA0.1] x = inComps G u Au x := fun x => by
          change (cA0.1.emb.inSet x || false) = _; rw [Bool.or_false, cA0.2.1, hAu_sing, inComps_cons, inComps_nil, Bool.or_false]
        have hVA0 : CompListValid [cA0.1] :=
          CompListValid_cons_comp hT ha1_info.1 cA0.2.1 CompListValid.nil (cs := []) (fun _ => rfl) (by simp) (fun _ h => by simp at h)
        have hMA0 : ∀ d ∈ [cA0.1], ∀ a : Fin d.m, Sv₁ (d.emb.toFun a) = !(d.hole a) := by
          intro d hd a; rcases List.mem_singleton.mp hd with rfl
          apply cA0.2.2.1 Sv₁; intro x hx
          have hxu : x ≠ u := comp_ne_r hx
          have hxv : x ≠ v := fun h => ha1_ne_v (comp_unique hT ha1_info.1 huv hx (by rw [h]; exact comp_self huv))
          rw [pA.ac_eq]; by_cases hxa : x = a₁
          · subst hxa; simp [moveCfg_x, Sv₁]
          · dsimp [Sv₁]; rw [moveCfg_other Sv₀ hxa hxu hxv, hSv0_Au a₁ (hAu_sing ▸ List.mem_cons_self) x hx]; simp [hxa]
        have hSv1_iso : ∀ y, Sv₁ v = true → G.adj v y → Sv₁ y = false ∧ inAnyComp ([] ++ [cA0.1]) y = false := by
          intro y _ hvy
          obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff v).mp hv_deg1
          have hyu : y = u := (huniq y hvy).trans (huniq u (G.symm huv)).symm
          rw [hyu]; refine ⟨hSv1_u, ?_⟩
          rw [inAnyComp_append, hIB_nil, hcA0_in, hBv_nil, inComps_nil, Bool.false_or, inComps_r_false]
        have hle_v := edge_pegs_combine_bound hT (G.symm huv) hr_v1 [] [cA0.1] CompListValid.nil hVA0
          hIB_nil hcA0_in (fun _ h => by simp at h) hMA0 hSv1_iso
          (fun _ h => Bool.noConfusion (hSv1_u.symm.trans h))
          (v :: lu') hnd_vlu
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hpl
            · exact ⟨by rw [inAnyComp_append, hIB_nil, hcA0_in, hBv_nil, inComps_nil, Bool.false_or]; exact hv_outA, hSv1_v⟩
            · have hpa : p ≠ a₁ := fun h => by
                have := hlu'_outA p hpl; rw [h, hAu_sing, inComps_cons, comp_self ha1_info.1] at this; simp at this
              have hpu : p ≠ u := (G.ne_of_adj (mem_leafNeighborsEdge.mp hpl).1).symm
              have hpv : p ≠ v := fun h => hv_not_lu' (h ▸ hpl)
              refine ⟨by rw [inAnyComp_append, hIB_nil, hcA0_in, hBv_nil, inComps_nil, Bool.false_or]; exact hlu'_outA p hpl, ?_⟩
              dsimp [Sv₁]; rw [moveCfg_other Sv₀ hpa hpu hpv, hSv0_lu' p hpl])
        simp only [List.length_cons, List.map_nil, sumNat_nil, Nat.add_zero, List.map_cons, sumNat_cons] at hle_v
        rw [cA0.2.2.2] at hle_v
        have hc0_ge : card pA.target0 ≤ Fs1 (induceGraph G (comp G u a₁)) pA.ac :=
          le_Fs1_of_reach_indep pA.reach0 pA.indep0
        have hc1_ge : card pA.target1 ≤ Fs1 (induceGraph G (comp G u a₁)) pA.ac' :=
          le_Fs1_of_reach_indep pA.reach1 pA.indep1
        have hsum_pA := pA.sum_ge
        change _ ≤ Fs1 G u at hle_u
        change _ ≤ Fs1 G v at hle_v
        dsimp only [lu', Au] at hle_u hle_v hc0_ge hc1_ge hsum_pA hAu_sum hlenL hsumA halpha_u ⊢
        omega

/-- Helper for `(P₁)` Case 2 (Double star): when `2 ≤ deg u, 2 ≤ deg v, Au = [], Bv = []`,
    from `Su₀ = initCfg (singleton u)` we reach `lu.length + lv.length - 2` (or `lu.length` if `lv.length = 1`). -/
private theorem double_star_side_bound {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v)
    (hAu : nontrivNeighborsEdge G u v = []) (hBv : nontrivNeighborsEdge G v u = [])
    (hlu_pos : 1 ≤ (leafNeighborsEdge G u v).length)
    (hlv_pos : 1 ≤ (leafNeighborsEdge G v u).length) :
    ((leafNeighborsEdge G v u).length = 1 → (leafNeighborsEdge G u v).length ≤ Fs1 G u) ∧
    (2 ≤ (leafNeighborsEdge G v u).length → (leafNeighborsEdge G u v).length + (leafNeighborsEdge G v u).length - 2 ≤ Fs1 G u) := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  let lu := leafNeighborsEdge G u v
  let lv := leafNeighborsEdge G v u
  have hlu_ne : lu ≠ [] := by intro h; dsimp only [lu] at h hlu_pos; rw [h] at hlu_pos; simp at hlu_pos
  obtain ⟨x₁, lu', hlu_eq⟩ := List.exists_cons_of_ne_nil hlu_ne
  have hx1_mem : x₁ ∈ lu := by rw [hlu_eq]; exact List.mem_cons_self
  have hx1_info := mem_leafNeighborsEdge.mp hx1_mem
  have hx1_not_lu' : x₁ ∉ lu' := (List.nodup_cons.mp (by rw [← hlu_eq]; exact nodup_leafNeighborsEdge G u v)).1
  have hnd_lu' : lu'.Nodup := (List.nodup_cons.mp (by rw [← hlu_eq]; exact nodup_leafNeighborsEdge G u v)).2
  have hlu_disj_lv : ∀ x, x ∈ lu → x ∈ lv → False := fun x hx1 hx2 => by
    have h1 := mem_leafNeighborsEdge.mp hx1; have h2 := mem_leafNeighborsEdge.mp hx2
    exact comp_edge_disjoint hT huv x
      ⟨comp_walkOn_mem (comp_self (G.symm huv)) (.cons (decide_eq_true huv_ne) h1.1 (.nil (decide_eq_true h1.2.2))),
       comp_walkOn_mem (comp_self huv) (.cons (decide_eq_true huv_ne.symm) h2.1 (.nil (decide_eq_true h2.2.2)))⟩
  have hv_not_lu' : v ∉ lu' := fun h => (mem_leafNeighborsEdge.mp (by dsimp only [lu] at hlu_eq; rw [hlu_eq]; exact List.mem_cons_of_mem _ h)).2.2 rfl
  let S₀ := initCfg (singleton u)
  have hS0_u : S₀ u = false := initCfg_eq_false (singleton_self u)
  have hS0_v : S₀ v = true := initCfg_eq_true (singleton_ne huv_ne.symm)
  have hS0_lu : ∀ x ∈ lu, S₀ x = true := fun x hx =>
    initCfg_eq_true (singleton_ne (G.ne_of_adj (mem_leafNeighborsEdge.mp hx).1).symm)
  have hS0_lv : ∀ y ∈ lv, S₀ y = true := fun y hy =>
    initCfg_eq_true (singleton_ne (mem_leafNeighborsEdge.mp hy).2.2)
  have hIA_nil : ∀ x, inAnyComp ([] : List (CompData G)) x = inComps G u (nontrivNeighborsEdge G u v) x := fun x => by
    rw [hAu]; rfl
  have hIB_nil : ∀ x, inAnyComp ([] : List (CompData G)) x = inComps G v (nontrivNeighborsEdge G v u) x := fun x => by
    rw [hBv]; rfl
  constructor
  · intro hlv1
    obtain ⟨y₁, hlv_sing⟩ := exists_eq_singleton_of_len_one hlv1
    have hy1_mem : y₁ ∈ lv := by dsimp only [lv]; rw [hlv_sing]; exact List.mem_cons_self
    have hy1_info := mem_leafNeighborsEdge.mp hy1_mem
    have hx1_ne_y1 : x₁ ≠ y₁ := fun h => hlu_disj_lv x₁ hx1_mem (h ▸ hy1_mem)
    -- `y₁ → v → u`, then `x₁ → u → v`
    let S₁ := moveCfg S₀ y₁ v u
    have hr1 : Reach G S₀ S₁ :=
      (Reach.refl S₀).move y₁ v u (G.symm hy1_info.1) (G.symm huv) (hS0_lv y₁ hy1_mem) hS0_v hS0_u
    have hS1_x1 : S₁ x₁ = true := by
      dsimp [S₁]; rw [moveCfg_other S₀ hx1_ne_y1 hx1_info.2.2 (G.ne_of_adj hx1_info.1).symm, hS0_lu x₁ hx1_mem]
    have hS1_u : S₁ u = true := moveCfg_z S₀ hy1_info.2.2 huv_ne.symm
    have hS1_v : S₁ v = false := moveCfg_y S₀ (G.ne_of_adj hy1_info.1).symm
    let S₂ := moveCfg S₁ x₁ u v
    have hr2 : Reach G S₀ S₂ :=
      hr1.move x₁ u v (G.symm hx1_info.1) huv hS1_x1 hS1_u hS1_v
    have hS2_u : S₂ u = false := moveCfg_y S₁ (G.ne_of_adj hx1_info.1).symm
    have hS2_v : S₂ v = true := moveCfg_z S₁ hx1_info.2.2 huv_ne
    have hS2_y1 : S₂ y₁ = false := by
      dsimp [S₂]; rw [moveCfg_other S₁ hx1_ne_y1.symm hy1_info.2.2 (G.ne_of_adj hy1_info.1).symm]; exact moveCfg_x S₀ _ _ _
    have hSv_iso : ∀ z, S₂ v = true → G.adj v z → S₂ z = false ∧ inAnyComp (([] : List (CompData G)) ++ []) z = false := by
      intro z _ hvz
      have hzu : z ≠ v := (G.ne_of_adj hvz).symm
      obtain ⟨c, hvc, hzc⟩ := comp_cover hT hzu
      by_cases hcu : c = u
      · have hzu' : z = u := comp_unique_neighbor hT (G.symm huv) (hcu ▸ hzc) hvz
        rw [hzu']; exact ⟨hS2_u, rfl⟩
      · by_cases hdc : 2 ≤ G.deg c
        · exfalso; have hm : c ∈ nontrivNeighborsEdge G v u := mem_nontrivNeighborsEdge.mpr ⟨hvc, hdc, hcu⟩
          rw [hBv] at hm; simp at hm
        · have hc_deg1 : G.deg c = 1 := by have := deg_pos_of_adj (G.symm hvc); omega
          have hzc' : z = c := comp_eq_singleton_of_deg_one hvc hc_deg1 z hzc
          have hz_lv : z ∈ lv := hzc' ▸ mem_leafNeighborsEdge.mpr ⟨hvc, hc_deg1, hcu⟩
          dsimp only [lv] at hz_lv; rw [hlv_sing] at hz_lv
          rw [List.mem_singleton.mp hz_lv]; exact ⟨hS2_y1, rfl⟩
    have hle := edge_pegs_combine_bound hT huv hr2 [] [] CompListValid.nil CompListValid.nil
      hIA_nil hIB_nil (fun _ h => by simp at h) (fun _ h => by simp at h)
      (fun _ h => Bool.noConfusion (hS2_u.symm.trans h)) hSv_iso
      (v :: lu') (List.nodup_cons.mpr ⟨hv_not_lu', hnd_lu'⟩)
      (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hpx
        · exact ⟨rfl, hS2_v⟩
        · have hp_lu : p ∈ lu := by rw [hlu_eq]; exact List.mem_cons_of_mem _ hpx
          have hpx1 : p ≠ x₁ := fun h => hx1_not_lu' (h ▸ hpx)
          have hpu : p ≠ u := (G.ne_of_adj (mem_leafNeighborsEdge.mp hp_lu).1).symm
          have hpv : p ≠ v := (mem_leafNeighborsEdge.mp hp_lu).2.2
          have hpy1 : p ≠ y₁ := fun h => hlu_disj_lv p hp_lu (h ▸ hy1_mem)
          refine ⟨rfl, ?_⟩
          dsimp [S₂, S₁]; rw [moveCfg_other _ hpx1 hpu hpv, moveCfg_other _ hpy1 hpv hpu, hS0_lu p hp_lu])
    have hlu_len : lu.length = 1 + lu'.length := by rw [hlu_eq]; simp; omega
    simp only [List.length_cons, List.map_nil, sumNat_nil, Nat.add_zero] at hle
    change _ ≤ Fs1 G u at hle
    dsimp only [lu] at hle hlu_len ⊢; omega
  · intro hlv2
    obtain ⟨y₁, y₂, lv', hlv_eq⟩ := exists_two_of_len_ge_two hlv2
    have hnd_lv : (y₁ :: y₂ :: lv').Nodup := by rw [← hlv_eq]; exact nodup_leafNeighborsEdge G v u
    have hy1_mem : y₁ ∈ lv := by dsimp only [lv]; rw [hlv_eq]; exact List.mem_cons_self
    have hy2_mem : y₂ ∈ lv := by dsimp only [lv]; rw [hlv_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hy1_info := mem_leafNeighborsEdge.mp hy1_mem
    have hy2_info := mem_leafNeighborsEdge.mp hy2_mem
    have hy1_ne_y2 : y₁ ≠ y₂ := fun h => (List.nodup_cons.mp hnd_lv).1 (h ▸ List.mem_cons_self)
    have hy1_not_lv' : y₁ ∉ lv' := fun h => (List.nodup_cons.mp hnd_lv).1 (List.mem_cons_of_mem _ h)
    have hy2_not_lv' : y₂ ∉ lv' := (List.nodup_cons.mp (List.nodup_cons.mp hnd_lv).2).1
    have hnd_lv' : lv'.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_lv).2).2
    have hx1_ne_y1 : x₁ ≠ y₁ := fun h => hlu_disj_lv x₁ hx1_mem (h ▸ hy1_mem)
    have hx1_ne_y2 : x₁ ≠ y₂ := fun h => hlu_disj_lv x₁ hx1_mem (h ▸ hy2_mem)
    -- `y₁ → v → u`, `x₁ → u → v`, `y₂ → v → y₁`
    let S₁ := moveCfg S₀ y₁ v u
    have hr1 : Reach G S₀ S₁ :=
      (Reach.refl S₀).move y₁ v u (G.symm hy1_info.1) (G.symm huv) (hS0_lv y₁ hy1_mem) hS0_v hS0_u
    have hS1_x1 : S₁ x₁ = true := by
      dsimp [S₁]; rw [moveCfg_other S₀ hx1_ne_y1 hx1_info.2.2 (G.ne_of_adj hx1_info.1).symm, hS0_lu x₁ hx1_mem]
    have hS1_u : S₁ u = true := moveCfg_z S₀ hy1_info.2.2 huv_ne.symm
    have hS1_v : S₁ v = false := moveCfg_y S₀ (G.ne_of_adj hy1_info.1).symm
    let S₂ := moveCfg S₁ x₁ u v
    have hr2 : Reach G S₀ S₂ :=
      hr1.move x₁ u v (G.symm hx1_info.1) huv hS1_x1 hS1_u hS1_v
    have hS2_y2 : S₂ y₂ = true := by
      dsimp [S₂, S₁]; rw [moveCfg_other _ hx1_ne_y2.symm hy2_info.2.2 (G.ne_of_adj hy2_info.1).symm,
        moveCfg_other _ hy1_ne_y2.symm (G.ne_of_adj hy2_info.1).symm hy2_info.2.2, hS0_lv y₂ hy2_mem]
    have hS2_v : S₂ v = true := moveCfg_z S₁ hx1_info.2.2 huv_ne
    have hS2_y1 : S₂ y₁ = false := by
      dsimp [S₂]; rw [moveCfg_other S₁ hx1_ne_y1.symm hy1_info.2.2 (G.ne_of_adj hy1_info.1).symm]; exact moveCfg_x S₀ _ _ _
    let S₃ := moveCfg S₂ y₂ v y₁
    have hr3 : Reach G S₀ S₃ :=
      hr2.move y₂ v y₁ (G.symm hy2_info.1) hy1_info.1 hS2_y2 hS2_v hS2_y1
    have hS3_u : S₃ u = false := by
      dsimp [S₃]; rw [moveCfg_other S₂ hy2_info.2.2.symm huv_ne hy1_info.2.2.symm]; exact moveCfg_y S₁ (G.ne_of_adj hx1_info.1).symm
    have hS3_v : S₃ v = false := moveCfg_y S₂ (G.ne_of_adj hy2_info.1).symm
    have hS3_y1 : S₃ y₁ = true := moveCfg_z S₂ hy1_ne_y2.symm (G.ne_of_adj hy1_info.1)
    have hy1_not_lu' : y₁ ∉ lu' := fun h => hlu_disj_lv y₁ (by rw [hlu_eq]; exact List.mem_cons_of_mem _ h) hy1_mem
    have hnd_pegs : (y₁ :: (lu' ++ lv')).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hnd_lu', hnd_lv', fun x hx y hy heq => ?_⟩⟩
      · simp only [List.mem_append]; rintro (h | h); exact hy1_not_lu' h; exact hy1_not_lv' h
      · have hx' : x ∈ lu := by rw [hlu_eq]; exact List.mem_cons_of_mem _ hx
        have hy' : y ∈ lv := by dsimp only [lv]; rw [hlv_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)
        exact hlu_disj_lv x hx' (heq ▸ hy')
    have hle := edge_pegs_combine_bound hT huv hr3 [] [] CompListValid.nil CompListValid.nil
      hIA_nil hIB_nil (fun _ h => by simp at h) (fun _ h => by simp at h)
      (fun _ h => Bool.noConfusion (hS3_u.symm.trans h))
      (fun _ h => Bool.noConfusion (hS3_v.symm.trans h))
      (y₁ :: (lu' ++ lv')) hnd_pegs
      (fun p hp => by
        simp only [List.mem_cons, List.mem_append] at hp
        rcases hp with rfl | hpx | hpy
        · exact ⟨rfl, hS3_y1⟩
        · have hp_lu : p ∈ lu := by rw [hlu_eq]; exact List.mem_cons_of_mem _ hpx
          have hpx1 : p ≠ x₁ := fun h => hx1_not_lu' (h ▸ hpx)
          have hpu : p ≠ u := (G.ne_of_adj (mem_leafNeighborsEdge.mp hp_lu).1).symm
          have hpv : p ≠ v := (mem_leafNeighborsEdge.mp hp_lu).2.2
          have hpy1 : p ≠ y₁ := fun h => hlu_disj_lv p hp_lu (h ▸ hy1_mem)
          have hpy2 : p ≠ y₂ := fun h => hlu_disj_lv p hp_lu (h ▸ hy2_mem)
          refine ⟨rfl, ?_⟩
          dsimp [S₃, S₂, S₁]; rw [moveCfg_other _ hpy2 hpv hpy1, moveCfg_other _ hpx1 hpu hpv,
            moveCfg_other _ hpy1 hpv hpu, hS0_lu p hp_lu]
        · have hp_lv : p ∈ lv := by dsimp only [lv]; rw [hlv_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpy)
          have hpy1 : p ≠ y₁ := fun h => hy1_not_lv' (h ▸ hpy)
          have hpy2 : p ≠ y₂ := fun h => hy2_not_lv' (h ▸ hpy)
          have hpv : p ≠ v := (G.ne_of_adj (mem_leafNeighborsEdge.mp hp_lv).1).symm
          have hpu : p ≠ u := (mem_leafNeighborsEdge.mp hp_lv).2.2
          have hpx1 : p ≠ x₁ := fun h => hlu_disj_lv x₁ hx1_mem (h ▸ hp_lv)
          refine ⟨rfl, ?_⟩
          dsimp [S₃, S₂, S₁]; rw [moveCfg_other _ hpy2 hpv hpy1, moveCfg_other _ hpx1 hpu hpv,
            moveCfg_other _ hpy1 hpv hpu, hS0_lv p hp_lv])
    have hlu_len : lu.length = 1 + lu'.length := by rw [hlu_eq]; simp; omega
    have hlv_len : lv.length = 2 + lv'.length := by dsimp only [lv]; rw [hlv_eq]; simp; omega
    simp only [List.length_cons, List.length_append, List.map_nil, sumNat_nil, Nat.add_zero] at hle
    change _ ≤ Fs1 G u at hle
    dsimp only [lu, lv] at hle hlu_len hlv_len ⊢; omega

/-- Part 4 `(P₁)` Case 2 (Double star): `2 ≤ deg u, 2 ≤ deg v, Au = [], Bv = []`. -/
private theorem prove_P1_double_star {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (huv : G.adj u v) (hu_deg : 2 ≤ G.deg u) (hv_deg : 2 ≤ G.deg v)
    (hAu : nontrivNeighborsEdge G u v = []) (hBv : nontrivNeighborsEdge G v u = []) :
    Fs1 G u + Fs1 G v ≥ alpha G := by
  have hu_pos := leafNeighborsEdge_add_nontriv_pos huv hu_deg
  have hv_pos := leafNeighborsEdge_add_nontriv_pos (G.symm huv) hv_deg
  have hlu_pos : 1 ≤ (leafNeighborsEdge G u v).length := by rw [hAu] at hu_pos; simpa using hu_pos
  have hlv_pos : 1 ≤ (leafNeighborsEdge G v u).length := by rw [hBv] at hv_pos; simpa using hv_pos
  have halpha := alpha_eq_at_edge_of_leaves hT huv hlu_pos hlv_pos
  rw [hAu, hBv] at halpha
  simp only [List.map_nil, sumNat_nil, Nat.add_zero] at halpha
  have hu_side := double_star_side_bound hT huv hAu hBv hlu_pos hlv_pos
  have hv_side := double_star_side_bound hT (G.symm huv) hBv hAu hlv_pos hlu_pos
  by_cases h1 : (leafNeighborsEdge G v u).length = 1
  · have hA := hu_side.1 h1
    by_cases h2 : (leafNeighborsEdge G u v).length = 1
    · have hB := hv_side.1 h2; omega
    · have hB := hv_side.2 (by omega); omega
  · have hA := hu_side.2 (by omega)
    by_cases h2 : (leafNeighborsEdge G u v).length = 1
    · have hB := hv_side.1 h2; omega
    · have hB := hv_side.2 (by omega); omega

/-- Part 4 `(P₁)` Case 3 (`(odd, odd)`): `2 ≤ deg u, 2 ≤ deg v, t_u % 2 = 1, t_v % 2 = 1`
    yields the strengthened bound `Fs1 G u + Fs1 G v ≥ alpha G + 2`. -/
private theorem prove_P1_odd_odd {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    {u v : Fin n} (huv : G.adj u v) (hu_deg : 2 ≤ G.deg u) (hv_deg : 2 ≤ G.deg v)
    (htu_odd : (nontrivNeighborsEdge G u v).length % 2 = 1)
    (htv_odd : (nontrivNeighborsEdge G v u).length % 2 = 1) :
    Fs1 G u + Fs1 G v ≥ alpha G + 2 := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  let lu := leafNeighborsEdge G u v
  let lv := leafNeighborsEdge G v u
  let Au := nontrivNeighborsEdge G u v
  let Bv := nontrivNeighborsEdge G v u
  have hAu_cs : ∀ a ∈ Au, G.adj u a ∧ 2 ≤ G.deg a := fun a ha =>
    ⟨(mem_nontrivNeighborsEdge.mp ha).1, (mem_nontrivNeighborsEdge.mp ha).2.1⟩
  have hBv_cs : ∀ b ∈ Bv, G.adj v b ∧ 2 ≤ G.deg b := fun b hb =>
    ⟨(mem_nontrivNeighborsEdge.mp hb).1, (mem_nontrivNeighborsEdge.mp hb).2.1⟩
  have halpha_edge := alpha_le_at_edge hT huv
  have halpha_sum := alpha_le_sum_comp hT huv
  -- Helper: pairing `(q :: C)` at `p` (`G.adj p q`, `2 ≤ G.deg q`, `C` odd) gives `2 * Fs1 G p ≥ 2*lp + ∑(α(C_i)+1) + α(T_q) + 1`
  have hSide : ∀ (p q : Fin n) (hpq : G.adj p q), 2 ≤ G.deg p → 2 ≤ G.deg q →
      (nontrivNeighborsEdge G p q).length % 2 = 1 →
      2 * Fs1 G p ≥ 2 * (leafNeighborsEdge G p q).length +
        sumNat ((nontrivNeighborsEdge G p q).map (fun c => alpha (induceGraph G (comp G p c)) + 1)) +
        alpha (induceGraph G (comp G p q)) + 1 := by
    intro p q hpq hp_deg hq_deg ht_odd
    let lp := leafNeighborsEdge G p q
    let Cp := nontrivNeighborsEdge G p q
    have hpq_ne : p ≠ q := G.ne_of_adj hpq
    have hCp_cs : ∀ c ∈ Cp, G.adj p c ∧ 2 ≤ G.deg c := fun c hc =>
      ⟨(mem_nontrivNeighborsEdge.mp hc).1, (mem_nontrivNeighborsEdge.mp hc).2.1⟩
    have hq_not_Cp : q ∉ Cp := fun h => (mem_nontrivNeighborsEdge.mp h).2.2 rfl
    have hiffL : ∀ l, l ∈ leafNeighbors G p ↔ l ∈ lp := fun l => by
      simp only [mem_leafNeighbors, mem_leafNeighborsEdge, lp]
      exact ⟨fun ⟨hpl, hdeg⟩ => ⟨hpl, hdeg, fun hlq => by rw [hlq] at hdeg; omega⟩, fun ⟨hpl, hdeg, _⟩ => ⟨hpl, hdeg⟩⟩
    have hiffC : ∀ c, c ∈ nontrivNeighbors G p ↔ c ∈ q :: Cp := fun c => by
      simp only [List.mem_cons, mem_nontrivNeighbors, mem_nontrivNeighborsEdge, Cp]
      constructor
      · rintro ⟨hpc, hdeg⟩
        by_cases hcq : c = q
        · exact Or.inl hcq
        · exact Or.inr ⟨hpc, hdeg, hcq⟩
      · rintro (rfl | ⟨hpc, hdeg, _⟩)
        · exact ⟨hpq, hq_deg⟩
        · exact ⟨hpc, hdeg⟩
    have hnd_qCp : (q :: Cp).Nodup := List.nodup_cons.mpr ⟨hq_not_Cp, nodup_nontrivNeighborsEdge G p q⟩
    have hlen_even : (q :: Cp).length % 2 = 0 := by simp only [List.length_cons]; dsimp only [Cp]; omega
    have hcs_all : ∀ c ∈ q :: Cp, G.adj p c ∧ 2 ≤ G.deg c := fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hcp
      · exact ⟨hpq, hq_deg⟩
      · exact hCp_cs c hcp
    let S₀ := initCfg (singleton p)
    have hS0_p : S₀ p = false := initCfg_eq_false (singleton_self p)
    have hS0_full : ∀ c ∈ q :: Cp, ∀ x, comp G p c x = true → S₀ x = true := fun _ _ _ hx =>
      initCfg_eq_true (singleton_ne (comp_ne_r hx))
    have hS0_lp : ∀ l ∈ lp, S₀ l = true := fun l hl =>
      initCfg_eq_true (singleton_ne (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm)
    obtain ⟨SA, SB, compsA, compsB, hrA, hrB, hOut, hInA, hInB, hValA, hValB, hMA, hMB, hSum⟩ :=
      pairEven_sum_bound hT p (q :: Cp) hnd_qCp hlen_even (fun c hc => (hcs_all c hc).1)
        (ihPairedList hT ih hcs_all) S₀ hS0_p hS0_full
    have hInA' : ∀ x, inAnyComp compsA x = inComps G p (nontrivNeighbors G p) x := fun x => by
      rw [hInA x]; refine Bool.eq_iff_iff.mpr ?_; simp only [inComps_iff]
      exact ⟨fun ⟨c, hc, hxc⟩ => ⟨c, (hiffC c).mpr hc, hxc⟩, fun ⟨c, hc, hxc⟩ => ⟨c, (hiffC c).mp hc, hxc⟩⟩
    have hInB' : ∀ x, inAnyComp compsB x = inComps G p (nontrivNeighbors G p) x := fun x => by
      rw [hInB x]; refine Bool.eq_iff_iff.mpr ?_; simp only [inComps_iff]
      exact ⟨fun ⟨c, hc, hxc⟩ => ⟨c, (hiffC c).mpr hc, hxc⟩, fun ⟨c, hc, hxc⟩ => ⟨c, (hiffC c).mp hc, hxc⟩⟩
    have hl_out : ∀ l ∈ leafNeighbors G p, inComps G p (q :: Cp) l = false := fun l hl => by
      have hl' := (hiffL l).mp hl
      have hl_info := mem_leafNeighborsEdge.mp hl'
      rw [inComps_cons, Bool.or_eq_false_iff]
      constructor
      · rw [Bool.eq_false_iff]; intro hin
        exact comp_edge_disjoint hT hpq l ⟨comp_walkOn_mem (comp_self (G.symm hpq)) (.cons (decide_eq_true hpq_ne) hl_info.1 (.nil (decide_eq_true hl_info.2.2))), hin⟩
      · rw [Bool.eq_false_iff]; intro hin
        obtain ⟨c, hc, hlc⟩ := (inComps_iff G p Cp l).mp hin
        have hle := comp_unique_neighbor hT (hCp_cs c hc).1 hlc hl_info.1
        subst hle; have := (hCp_cs l hc).2; have := hl_info.2.1; omega
    have hA := vertex_combine_bound hT hrA compsA hValA hInA' hMA
      (by rw [(hOut p (inComps_r_false G p (q :: Cp))).1, hS0_p])
      (fun l hl => by rw [(hOut l (hl_out l hl)).1]; exact hS0_lp l ((hiffL l).mp hl))
    have hB := vertex_combine_bound hT hrB compsB hValB hInB' hMB
      (by rw [(hOut p (inComps_r_false G p (q :: Cp))).2, hS0_p])
      (fun l hl => by rw [(hOut l (hl_out l hl)).2]; exact hS0_lp l ((hiffL l).mp hl))
    have hlen_lp : (leafNeighbors G p).length = lp.length :=
      nodup_length_eq_of_iff (nodup_leafNeighbors G p) (nodup_leafNeighborsEdge G p q) hiffL
    simp only [List.map_cons, sumNat_cons] at hSum
    change _ ≤ Fs1 G p at hA hB
    rw [hlen_lp] at hA hB
    dsimp only [lp, Cp] at hA hB hSum ⊢
    omega
  have hSu := hSide u v huv hu_deg hv_deg htu_odd
  have hSv := hSide v u (G.symm huv) hv_deg hu_deg htv_odd
  rw [sumNat_map_add_one] at hSu hSv
  have h1_tu : 1 ≤ Au.length := by dsimp only [Au] at htu_odd ⊢; omega
  have h1_tv : 1 ≤ Bv.length := by dsimp only [Bv] at htv_odd ⊢; omega
  dsimp only [lu, lv, Au, Bv] at hSu hSv h1_tu h1_tv halpha_edge halpha_sum ⊢
  by_cases h0 : (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0 <;>
    simp only [h0, ↓reduceIte] at halpha_edge <;> omega

/-- Part 4 `(P₁)` Case 4 (`(even, even)`): `2 ≤ deg u, 2 ≤ deg v, t_u % 2 = 0, t_v % 2 = 0, 2 ≤ t_u + t_v`
    yields `Fs1 G u + Fs1 G v ≥ alpha G + 1`. -/
private theorem prove_P1_even_even {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    {u v : Fin n} (huv : G.adj u v) (hu_deg : 2 ≤ G.deg u) (_hv_deg : 2 ≤ G.deg v)
    (htu_even : (nontrivNeighborsEdge G u v).length % 2 = 0)
    (htv_even : (nontrivNeighborsEdge G v u).length % 2 = 0)
    (htv2 : 2 ≤ (nontrivNeighborsEdge G v u).length) :
    Fs1 G u + Fs1 G v ≥ alpha G + 1 := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  let lu := leafNeighborsEdge G u v
  let lv := leafNeighborsEdge G v u
  let Au := nontrivNeighborsEdge G u v
  let Bv := nontrivNeighborsEdge G v u
  have hAu_cs : ∀ a ∈ Au, G.adj u a ∧ 2 ≤ G.deg a := fun a ha =>
    ⟨(mem_nontrivNeighborsEdge.mp ha).1, (mem_nontrivNeighborsEdge.mp ha).2.1⟩
  have hBv_cs : ∀ b ∈ Bv, G.adj v b ∧ 2 ≤ G.deg b := fun b hb =>
    ⟨(mem_nontrivNeighborsEdge.mp hb).1, (mem_nontrivNeighborsEdge.mp hb).2.1⟩
  have halpha_edge := alpha_le_at_edge hT huv
  obtain ⟨b₁, b₂, restB, hBv_eq⟩ := exists_two_of_len_ge_two htv2
  have hndBv : (b₁ :: b₂ :: restB).Nodup := by rw [← hBv_eq]; exact nodup_nontrivNeighborsEdge G v u
  have hrestB_even : restB.length % 2 = 0 := by
    have : Bv.length = restB.length + 2 := by dsimp only [Bv]; rw [hBv_eq]; simp
    dsimp only [Bv] at htv_even this; omega
  have hBv_cs' : ∀ b ∈ b₁ :: b₂ :: restB, G.adj v b ∧ 2 ≤ G.deg b := fun b hb =>
    hBv_cs b (by dsimp only [Bv]; rw [hBv_eq]; exact hb)
  have hu_outB : inComps G v Bv u = false := by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨b, hb, hub⟩ := (inComps_iff G v Bv u).mp hin
    exact (mem_nontrivNeighborsEdge.mp hb).2.2 (comp_unique hT (hBv_cs b hb).1 (G.symm huv) hub (comp_self (G.symm huv)))
  have hv_outA : inComps G u Au v = false := by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨a, ha, hva⟩ := (inComps_iff G u Au v).mp hin
    exact (mem_nontrivNeighborsEdge.mp ha).2.2 (comp_unique hT (hAu_cs a ha).1 huv hva (comp_self huv))
  have hlu_outB : ∀ l ∈ lu, inComps G v Bv l = false := fun l hl => by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨b, hb, hlb⟩ := (inComps_iff G v Bv l).mp hin
    have hl_info := mem_leafNeighborsEdge.mp hl
    exact comp_edge_disjoint hT huv l ⟨comp_walkOn_mem (comp_self (G.symm huv)) (.cons (decide_eq_true huv_ne) hl_info.1 (.nil (decide_eq_true hl_info.2.2))),
      comp_sub_edge hT (G.symm huv) (hBv_cs b hb).1 (mem_nontrivNeighborsEdge.mp hb).2.2 hlb⟩
  have hlv_outB : ∀ l ∈ lv, inComps G v Bv l = false := fun l hl => by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨b, hb, hlb⟩ := (inComps_iff G v Bv l).mp hin
    have hl_info := mem_leafNeighborsEdge.mp hl
    have hle := comp_unique_neighbor hT (hBv_cs b hb).1 hlb hl_info.1
    subst hle; have := (hBv_cs l hb).2; have := hl_info.2.1; omega
  have hlu_outA : ∀ l ∈ lu, inComps G u Au l = false := fun l hl => by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨a, ha, hla⟩ := (inComps_iff G u Au l).mp hin
    have hl_info := mem_leafNeighborsEdge.mp hl
    have hle := comp_unique_neighbor hT (hAu_cs a ha).1 hla hl_info.1
    subst hle; have := (hAu_cs l ha).2; have := hl_info.2.1; omega
  have hlv_outA : ∀ l ∈ lv, inComps G u Au l = false := fun l hl => by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨a, ha, hla⟩ := (inComps_iff G u Au l).mp hin
    have hl_info := mem_leafNeighborsEdge.mp hl
    exact comp_edge_disjoint hT huv l ⟨comp_sub_edge hT huv (hAu_cs a ha).1 (mem_nontrivNeighborsEdge.mp ha).2.2 hla,
      comp_walkOn_mem (comp_self huv) (.cons (decide_eq_true huv_ne.symm) hl_info.1 (.nil (decide_eq_true hl_info.2.2)))⟩
  have hAu_outB : ∀ a ∈ Au, ∀ x, comp G u a x = true → inComps G v Bv x = false := fun a ha x hx => by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨b, hb, hxb⟩ := (inComps_iff G v Bv x).mp hin
    exact comp_edge_disjoint hT huv x
      ⟨comp_sub_edge hT huv (hAu_cs a ha).1 (mem_nontrivNeighborsEdge.mp ha).2.2 hx,
       comp_sub_edge hT (G.symm huv) (hBv_cs b hb).1 (mem_nontrivNeighborsEdge.mp hb).2.2 hxb⟩
  have hBv_outA : ∀ b ∈ Bv, ∀ x, comp G v b x = true → inComps G u Au x = false := fun b hb x hx => by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨a, ha, hxa⟩ := (inComps_iff G u Au x).mp hin
    exact comp_edge_disjoint hT huv x
      ⟨comp_sub_edge hT huv (hAu_cs a ha).1 (mem_nontrivNeighborsEdge.mp ha).2.2 hxa,
       comp_sub_edge hT (G.symm huv) (hBv_cs b hb).1 (mem_nontrivNeighborsEdge.mp hb).2.2 hx⟩
  -- From `Su₀`: G2 on `(u, v; Bv)` followed by `pairEven_two_runs` on `(u, Au)`
  let Su₀ := initCfg (singleton u)
  have hSu0_u : Su₀ u = false := initCfg_eq_false (singleton_self u)
  have hSu0_v : Su₀ v = true := initCfg_eq_true (singleton_ne huv_ne.symm)
  have hSu0_lu : ∀ l ∈ lu, Su₀ l = true := fun l hl =>
    initCfg_eq_true (singleton_ne (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm)
  have hSu0_lv : ∀ l ∈ lv, Su₀ l = true := fun l hl =>
    initCfg_eq_true (singleton_ne (mem_leafNeighborsEdge.mp hl).2.2)
  have hSu0_Au : ∀ a ∈ Au, ∀ x, comp G u a x = true → Su₀ x = true := fun _ _ _ hx =>
    initCfg_eq_true (singleton_ne (comp_ne_r hx))
  have hSu0_Bv : ∀ b ∈ Bv, ∀ x, comp G v b x = true → Su₀ x = true := fun b hb x hx =>
    initCfg_eq_true (singleton_ne (fun h => (mem_nontrivNeighborsEdge.mp hb).2.2
      (comp_unique hT (hBv_cs b hb).1 (G.symm huv) hx (by rw [h]; exact comp_self (G.symm huv)))))
  obtain ⟨SA0, SB0, cvA, cvB, hrA0, hrB0, hSA0v, hSB0v, hOut0, hInVA, hInVB, hValVA, hValVB, hMVA, hMVB, hSumV0⟩ :=
    apply_G2_even_tail hT ih huv hndBv hrestB_even hBv_cs' Su₀ hSu0_u hSu0_v
      (fun b hb x hx => hSu0_Bv b (by dsimp only [Bv]; rw [hBv_eq]; exact hb) x hx)
  have hSA0u : SA0 u = false := by rw [(hOut0 u huv_ne (hBv_eq ▸ hu_outB)).1, hSu0_u]
  have hSB0u : SB0 u = false := by rw [(hOut0 u huv_ne (hBv_eq ▸ hu_outB)).2, hSu0_u]
  have hSA0_Au : ∀ a ∈ Au, ∀ x, comp G u a x = true → SA0 x = true := fun a ha x hx => by
    have hxv : x ≠ v := fun h => (mem_nontrivNeighborsEdge.mp ha).2.2
      (comp_unique hT (hAu_cs a ha).1 huv hx (by rw [h]; exact comp_self huv))
    rw [(hOut0 x hxv (hBv_eq ▸ hAu_outB a ha x hx)).1]; exact hSu0_Au a ha x hx
  have hSB0_Au : ∀ a ∈ Au, ∀ x, comp G u a x = true → SB0 x = true := fun a ha x hx => by
    have hxv : x ≠ v := fun h => (mem_nontrivNeighborsEdge.mp ha).2.2
      (comp_unique hT (hAu_cs a ha).1 huv hx (by rw [h]; exact comp_self huv))
    rw [(hOut0 x hxv (hBv_eq ▸ hAu_outB a ha x hx)).2]; exact hSu0_Au a ha x hx
  obtain ⟨SA, SB, cuA, cuB, hrA1, hrB1, hOut1, hInUA, hInUB, hValUA, hValUB, hMUA, hMUB, hSumU1⟩ :=
    pairEven_two_runs hT u Au (nodup_nontrivNeighborsEdge G u v) htu_even
      (fun a ha => (hAu_cs a ha).1) (ihPairedList hT ih hAu_cs) SA0 SB0 hSA0u hSB0u hSA0_Au hSB0_Au
  have hInVA' : ∀ x, inAnyComp cvA x = inComps G v Bv x := fun x => by dsimp only [Bv]; rw [hInVA x, hBv_eq]
  have hInVB' : ∀ x, inAnyComp cvB x = inComps G v Bv x := fun x => by dsimp only [Bv]; rw [hInVB x, hBv_eq]
  have hMVA1 : ∀ d ∈ cvA, ∀ a : Fin d.m, SA (d.emb.toFun a) = !(d.hole a) := fun d hd a => by
    have hmem_in : inComps G u Au (d.emb.toFun a) = false := by
      have h1 : inAnyComp cvA (d.emb.toFun a) = true := by
        simp only [inAnyComp, List.any_eq_true]; exact ⟨d, hd, d.emb.inSet_toFun a⟩
      rw [hInVA'] at h1
      obtain ⟨b, hb, hdb⟩ := (inComps_iff G v Bv _).mp h1
      exact hBv_outA b hb _ hdb
    rw [(hOut1 _ hmem_in).1]; exact hMVA d hd a
  have hMVB1 : ∀ d ∈ cvB, ∀ a : Fin d.m, SB (d.emb.toFun a) = !(d.hole a) := fun d hd a => by
    have hmem_in : inComps G u Au (d.emb.toFun a) = false := by
      have h1 : inAnyComp cvB (d.emb.toFun a) = true := by
        simp only [inAnyComp, List.any_eq_true]; exact ⟨d, hd, d.emb.inSet_toFun a⟩
      rw [hInVB'] at h1
      obtain ⟨b, hb, hdb⟩ := (inComps_iff G v Bv _).mp h1
      exact hBv_outA b hb _ hdb
    rw [(hOut1 _ hmem_in).2]; exact hMVB d hd a
  have hAu1 := edge_combine_bound hT huv (hrA0.trans hrA1) cuA cvA hValUA hValVA hInUA hInVA' hMUA hMVA1
    (by rw [(hOut1 u (inComps_r_false G u Au)).1, hSA0u])
    (by rw [(hOut1 v hv_outA).1, hSA0v])
    (fun l hl => by rw [(hOut1 l (hlu_outA l hl)).1, (hOut0 l (mem_leafNeighborsEdge.mp hl).2.2 (hBv_eq ▸ hlu_outB l hl)).1, hSu0_lu l hl])
    (fun l hl => by rw [(hOut1 l (hlv_outA l hl)).1, (hOut0 l (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm (hBv_eq ▸ hlv_outB l hl)).1, hSu0_lv l hl])
  have hAu2 := edge_combine_bound hT huv (hrB0.trans hrB1) cuB cvB hValUB hValVB hInUB hInVB' hMUB hMVB1
    (by rw [(hOut1 u (inComps_r_false G u Au)).2, hSB0u])
    (by rw [(hOut1 v hv_outA).2, hSB0v])
    (fun l hl => by rw [(hOut1 l (hlu_outA l hl)).2, (hOut0 l (mem_leafNeighborsEdge.mp hl).2.2 (hBv_eq ▸ hlu_outB l hl)).2, hSu0_lu l hl])
    (fun l hl => by rw [(hOut1 l (hlv_outA l hl)).2, (hOut0 l (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm (hBv_eq ▸ hlv_outB l hl)).2, hSu0_lv l hl])
  rw [sumNat_map_add_one] at hSumU1 hSumV0
  have h2Fsu : 2 * Fs1 G u ≥ 2 * lu.length + 2 * lv.length +
      sumNat (Au.map (fun a => alpha (induceGraph G (comp G u a)))) + Au.length +
      sumNat (Bv.map (fun b => alpha (induceGraph G (comp G v b)))) + Bv.length := by
    have hBv_eq' : Bv = b₁ :: b₂ :: restB := hBv_eq
    have hBv_sum0 : sumNat (Bv.map (fun b => alpha (induceGraph G (comp G v b)))) =
        sumNat ((b₁ :: b₂ :: restB).map (fun b => alpha (induceGraph G (comp G v b)))) := by rw [hBv_eq']
    have hBv_len : Bv.length = (b₁ :: b₂ :: restB).length := by rw [hBv_eq']
    change _ ≤ Fs1 G u at hAu1 hAu2
    dsimp only [lu, lv, Au, Bv] at hAu1 hAu2 hSumU1 hSumV0 hBv_sum0 hBv_len ⊢
    omega
  -- Now bound `2 * Fs1 G v` depending on whether `Au = []` or `2 ≤ Au.length`
  let Sv₀ := initCfg (singleton v)
  have hSv0_v : Sv₀ v = false := initCfg_eq_false (singleton_self v)
  have hSv0_u : Sv₀ u = true := initCfg_eq_true (singleton_ne huv_ne)
  have hSv0_lu : ∀ l ∈ lu, Sv₀ l = true := fun l hl =>
    initCfg_eq_true (singleton_ne (mem_leafNeighborsEdge.mp hl).2.2)
  have hSv0_lv : ∀ l ∈ lv, Sv₀ l = true := fun l hl =>
    initCfg_eq_true (singleton_ne (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm)
  have hSv0_Au : ∀ a ∈ Au, ∀ x, comp G u a x = true → Sv₀ x = true := fun a ha x hx =>
    initCfg_eq_true (singleton_ne (fun h => (mem_nontrivNeighborsEdge.mp ha).2.2
      (comp_unique hT (hAu_cs a ha).1 huv hx (by rw [h]; exact comp_self huv))))
  have hSv0_Bv : ∀ b ∈ Bv, ∀ x, comp G v b x = true → Sv₀ x = true := fun _ _ _ hx =>
    initCfg_eq_true (singleton_ne (comp_ne_r hx))
  by_cases htu_zero : Au.length = 0
  · -- `t_u = 0` -> `1 ≤ lu.length`, use `apply_G3_even_tail` on `(u, v, x₁; Bv)`
    have hAu_nil : Au = [] := List.eq_nil_of_length_eq_zero htu_zero
    have hu_pos := leafNeighborsEdge_add_nontriv_pos huv hu_deg
    have hlu_pos : 1 ≤ lu.length := by dsimp only [lu, Au] at hu_pos htu_zero ⊢; omega
    have hlu_ne : lu ≠ [] := by intro h; rw [h] at hlu_pos; simp at hlu_pos
    obtain ⟨x₁, _, hlx⟩ := List.exists_cons_of_ne_nil hlu_ne
    have hx1_info := mem_leafNeighborsEdge.mp (by dsimp only [lu] at hlx; rw [hlx]; exact List.mem_cons_self)
    have hbv_ne_u : ∀ b ∈ b₁ :: b₂ :: restB, b ≠ u := fun b hb =>
      (mem_nontrivNeighborsEdge.mp (hBv_eq ▸ hb)).2.2
    obtain ⟨SA, SB, cvA, cvB, hrA, hrB, hSAu, hSBu, hSAv, hSBv, hOut, hInA, hInB, hValA, hValB, hMA, hMB, hSumV⟩ :=
      apply_G3_even_tail hT ih huv hx1_info.1 hx1_info.2.2 hndBv hrestB_even hBv_cs' hbv_ne_u
        Sv₀ hSv0_v hSv0_u (hSv0_lu x₁ (by rw [hlx]; exact List.mem_cons_self))
        (fun b hb x hx => hSv0_Bv b (by dsimp only [Bv]; rw [hBv_eq]; exact hb) x hx)
    have hIA_nil : ∀ x, inAnyComp ([] : List (CompData G)) x = inComps G u Au x := fun x => by
      rw [hAu_nil]; rfl
    have hInA' : ∀ x, inAnyComp cvA x = inComps G v Bv x := fun x => by dsimp only [Bv]; rw [hInA x, hBv_eq]
    have hInB' : ∀ x, inAnyComp cvB x = inComps G v Bv x := fun x => by dsimp only [Bv]; rw [hInB x, hBv_eq]
    have hAv1 := edge_combine_bound hT huv hrA [] cvA CompListValid.nil hValA hIA_nil hInA'
      (fun _ h => by simp at h) hMA hSAu hSAv
      (fun l hl => by rw [(hOut l (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm (mem_leafNeighborsEdge.mp hl).2.2 (hBv_eq ▸ hlu_outB l hl)).1, hSv0_lu l hl])
      (fun l hl => by rw [(hOut l (mem_leafNeighborsEdge.mp hl).2.2 (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm (hBv_eq ▸ hlv_outB l hl)).1, hSv0_lv l hl])
    have hAv2 := edge_combine_bound hT huv hrB [] cvB CompListValid.nil hValB hIA_nil hInB'
      (fun _ h => by simp at h) hMB hSBu hSBv
      (fun l hl => by rw [(hOut l (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm (mem_leafNeighborsEdge.mp hl).2.2 (hBv_eq ▸ hlu_outB l hl)).2, hSv0_lu l hl])
      (fun l hl => by rw [(hOut l (mem_leafNeighborsEdge.mp hl).2.2 (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm (hBv_eq ▸ hlv_outB l hl)).2, hSv0_lv l hl])
    rw [sumNat_map_add_one] at hSumV
    have hBv_sum0 : sumNat (Bv.map (fun b => alpha (induceGraph G (comp G v b)))) =
        alpha (induceGraph G (comp G v b₁)) + alpha (induceGraph G (comp G v b₂)) +
        sumNat (restB.map (fun b => alpha (induceGraph G (comp G v b)))) := by
      dsimp only [Bv]; rw [hBv_eq]; simp only [List.map_cons, sumNat_cons]; omega
    have hBv_len : Bv.length = restB.length + 2 := by dsimp only [Bv]; rw [hBv_eq]; simp
    simp only [List.map_nil, sumNat_nil, Nat.add_zero] at hAv1 hAv2
    change _ ≤ Fs1 G v at hAv1 hAv2
    dsimp only [lu, lv, Au, Bv] at h2Fsu hAv1 hAv2 hSumV hBv_sum0 hBv_len hAu_nil hlu_pos htv2 halpha_edge ⊢
    rw [hAu_nil] at h2Fsu halpha_edge
    simp only [List.length_nil, List.map_nil, sumNat_nil, Nat.add_zero] at h2Fsu halpha_edge
    by_cases h0 : (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0 <;>
      simp only [h0, ↓reduceIte] at halpha_edge <;> omega
  · -- `2 ≤ t_u` even -> symmetric G2 on `(v, u; Au)` then `pairEven_two_runs` on `(v, Bv)`
    have htu_2 : 2 ≤ Au.length := by dsimp only [Au] at htu_zero htu_even ⊢; omega
    obtain ⟨a₁, a₂, restA, hAu_eq⟩ := exists_two_of_len_ge_two htu_2
    have hndAu : (a₁ :: a₂ :: restA).Nodup := by rw [← hAu_eq]; exact nodup_nontrivNeighborsEdge G u v
    have hrestA_even : restA.length % 2 = 0 := by
      have : Au.length = restA.length + 2 := by rw [hAu_eq]; simp
      dsimp only [Au] at htu_even this; omega
    have hAu_cs' : ∀ a ∈ a₁ :: a₂ :: restA, G.adj u a ∧ 2 ≤ G.deg a := fun a ha => hAu_cs a (hAu_eq ▸ ha)
    obtain ⟨SA0, SB0, cuA, cuB, hrA0, hrB0, hSA0u, hSB0u, hOut0, hInUA, hInUB, hValUA, hValUB, hMUA, hMUB, hSumU0⟩ :=
      apply_G2_even_tail hT ih (G.symm huv) hndAu hrestA_even hAu_cs' Sv₀ hSv0_v hSv0_u
        (fun a ha x hx => hSv0_Au a (hAu_eq ▸ ha) x hx)
    have hSA0v : SA0 v = false := by rw [(hOut0 v huv_ne.symm (hAu_eq ▸ hv_outA)).1, hSv0_v]
    have hSB0v : SB0 v = false := by rw [(hOut0 v huv_ne.symm (hAu_eq ▸ hv_outA)).2, hSv0_v]
    have hSA0_Bv : ∀ b ∈ Bv, ∀ x, comp G v b x = true → SA0 x = true := fun b hb x hx => by
      have hxu : x ≠ u := fun h => (mem_nontrivNeighborsEdge.mp hb).2.2
        (comp_unique hT (hBv_cs b hb).1 (G.symm huv) hx (by rw [h]; exact comp_self (G.symm huv)))
      rw [(hOut0 x hxu (hAu_eq ▸ hBv_outA b hb x hx)).1]; exact hSv0_Bv b hb x hx
    have hSB0_Bv : ∀ b ∈ Bv, ∀ x, comp G v b x = true → SB0 x = true := fun b hb x hx => by
      have hxu : x ≠ u := fun h => (mem_nontrivNeighborsEdge.mp hb).2.2
        (comp_unique hT (hBv_cs b hb).1 (G.symm huv) hx (by rw [h]; exact comp_self (G.symm huv)))
      rw [(hOut0 x hxu (hAu_eq ▸ hBv_outA b hb x hx)).2]; exact hSv0_Bv b hb x hx
    obtain ⟨SA, SB, cvA, cvB, hrA1, hrB1, hOut1, hInVA, hInVB, hValVA, hValVB, hMVA, hMVB, hSumV1⟩ :=
      pairEven_two_runs hT v Bv (nodup_nontrivNeighborsEdge G v u) htv_even
        (fun b hb => (hBv_cs b hb).1) (ihPairedList hT ih hBv_cs) SA0 SB0 hSA0v hSB0v hSA0_Bv hSB0_Bv
    have hInUA' : ∀ x, inAnyComp cuA x = inComps G u Au x := fun x => by rw [hInUA x, hAu_eq]
    have hInUB' : ∀ x, inAnyComp cuB x = inComps G u Au x := fun x => by rw [hInUB x, hAu_eq]
    have hMUA1 : ∀ d ∈ cuA, ∀ a : Fin d.m, SA (d.emb.toFun a) = !(d.hole a) := fun d hd a => by
      have hmem_in : inComps G v Bv (d.emb.toFun a) = false := by
        have h1 : inAnyComp cuA (d.emb.toFun a) = true := by
          simp only [inAnyComp, List.any_eq_true]; exact ⟨d, hd, d.emb.inSet_toFun a⟩
        rw [hInUA'] at h1
        obtain ⟨x, hx, hdx⟩ := (inComps_iff G u Au _).mp h1
        exact hAu_outB x hx _ hdx
      rw [(hOut1 _ hmem_in).1]; exact hMUA d hd a
    have hMUB1 : ∀ d ∈ cuB, ∀ a : Fin d.m, SB (d.emb.toFun a) = !(d.hole a) := fun d hd a => by
      have hmem_in : inComps G v Bv (d.emb.toFun a) = false := by
        have h1 : inAnyComp cuB (d.emb.toFun a) = true := by
          simp only [inAnyComp, List.any_eq_true]; exact ⟨d, hd, d.emb.inSet_toFun a⟩
        rw [hInUB'] at h1
        obtain ⟨x, hx, hdx⟩ := (inComps_iff G u Au _).mp h1
        exact hAu_outB x hx _ hdx
      rw [(hOut1 _ hmem_in).2]; exact hMUB d hd a
    have hAv1 := edge_combine_bound hT huv (hrA0.trans hrA1) cuA cvA hValUA hValVA hInUA' hInVA hMUA1 hMVA
      (by rw [(hOut1 u hu_outB).1, hSA0u])
      (by rw [(hOut1 v (inComps_r_false G v Bv)).1, hSA0v])
      (fun l hl => by rw [(hOut1 l (hlu_outB l hl)).1, (hOut0 l (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm (hAu_eq ▸ hlu_outA l hl)).1, hSv0_lu l hl])
      (fun l hl => by rw [(hOut1 l (hlv_outB l hl)).1, (hOut0 l (mem_leafNeighborsEdge.mp hl).2.2 (hAu_eq ▸ hlv_outA l hl)).1, hSv0_lv l hl])
    have hAv2 := edge_combine_bound hT huv (hrB0.trans hrB1) cuB cvB hValUB hValVB hInUB' hInVB hMUB1 hMVB
      (by rw [(hOut1 u hu_outB).2, hSB0u])
      (by rw [(hOut1 v (inComps_r_false G v Bv)).2, hSB0v])
      (fun l hl => by rw [(hOut1 l (hlu_outB l hl)).2, (hOut0 l (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm (hAu_eq ▸ hlu_outA l hl)).2, hSv0_lu l hl])
      (fun l hl => by rw [(hOut1 l (hlv_outB l hl)).2, (hOut0 l (mem_leafNeighborsEdge.mp hl).2.2 (hAu_eq ▸ hlv_outA l hl)).2, hSv0_lv l hl])
    rw [sumNat_map_add_one] at hSumU0 hSumV1
    have hAu_sum0 : sumNat (Au.map (fun a => alpha (induceGraph G (comp G u a)))) =
        sumNat ((a₁ :: a₂ :: restA).map (fun a => alpha (induceGraph G (comp G u a)))) := by
      rw [hAu_eq]
    have hAu_len : Au.length = (a₁ :: a₂ :: restA).length := by rw [hAu_eq]
    change _ ≤ Fs1 G v at hAv1 hAv2
    dsimp only [lu, lv, Au, Bv] at h2Fsu hAv1 hAv2 hSumU0 hSumV1 hAu_sum0 hAu_len htu_2 htv2 halpha_edge ⊢
    by_cases h0 : (leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0 <;>
      simp only [h0, ↓reduceIte] at halpha_edge <;> omega

/-- Part 4 `(P₁)` Case 5 (`(even, odd)`): `2 ≤ deg u, 2 ≤ deg v, t_u % 2 = 0, t_v % 2 = 1`
    yields `Fs1 G u + Fs1 G v ≥ alpha G`, and `Fs1 G u + Fs1 G v ≥ alpha G + 1` whenever
    `1 ≤ t_u ∨ 1 ≤ s_v ∨ 3 ≤ t_v`. -/
private theorem prove_P1_even_odd {n : Nat} (hn : 4 ≤ n) {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H)
    {u v : Fin n} (huv : G.adj u v) (hu_deg : 2 ≤ G.deg u) (_hv_deg : 2 ≤ G.deg v)
    (htu_even : (nontrivNeighborsEdge G u v).length % 2 = 0)
    (htv_odd : (nontrivNeighborsEdge G v u).length % 2 = 1) :
    Fs1 G u + Fs1 G v ≥ alpha G ∧
    ((1 ≤ (nontrivNeighborsEdge G u v).length ∨ 1 ≤ (leafNeighborsEdge G v u).length ∨
      3 ≤ (nontrivNeighborsEdge G v u).length) → Fs1 G u + Fs1 G v ≥ alpha G + 1) := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  let lu := leafNeighborsEdge G u v
  let lv := leafNeighborsEdge G v u
  let Au := nontrivNeighborsEdge G u v
  let Bv := nontrivNeighborsEdge G v u
  have hAu_cs : ∀ a ∈ Au, G.adj u a ∧ 2 ≤ G.deg a := fun a ha =>
    ⟨(mem_nontrivNeighborsEdge.mp ha).1, (mem_nontrivNeighborsEdge.mp ha).2.1⟩
  have hBv_cs : ∀ b ∈ Bv, G.adj v b ∧ 2 ≤ G.deg b := fun b hb =>
    ⟨(mem_nontrivNeighborsEdge.mp hb).1, (mem_nontrivNeighborsEdge.mp hb).2.1⟩
  have halpha_edge := alpha_le_at_edge hT huv
  have halpha_sum := alpha_le_sum_comp hT huv
  have halpha_Tv := alpha_Tu_le hT (G.symm huv)
  -- Bound on `2 * Fs1 G v`: G1 pairing on `(u :: Bv)` at hole `v`
  have h2Fsv : 2 * Fs1 G v ≥ 2 * lv.length +
      sumNat (Bv.map (fun b => alpha (induceGraph G (comp G v b)))) + Bv.length +
      alpha (induceGraph G (comp G v u)) + 1 := by
    have hiffL : ∀ l, l ∈ leafNeighbors G v ↔ l ∈ lv := fun l => by
      simp only [mem_leafNeighbors, mem_leafNeighborsEdge, lv]
      exact ⟨fun ⟨hvl, hdeg⟩ => ⟨hvl, hdeg, fun hlu => by rw [hlu] at hdeg; omega⟩, fun ⟨hvl, hdeg, _⟩ => ⟨hvl, hdeg⟩⟩
    have hiffB : ∀ b, b ∈ nontrivNeighbors G v ↔ b ∈ u :: Bv := fun b => by
      simp only [List.mem_cons, mem_nontrivNeighbors, mem_nontrivNeighborsEdge, Bv]
      constructor
      · rintro ⟨hvb, hdeg⟩
        by_cases hbu : b = u
        · exact Or.inl hbu
        · exact Or.inr ⟨hvb, hdeg, hbu⟩
      · rintro (rfl | ⟨hvb, hdeg, _⟩)
        · exact ⟨G.symm huv, hu_deg⟩
        · exact ⟨hvb, hdeg⟩
    have hu_not_Bv : u ∉ Bv := fun h => (mem_nontrivNeighborsEdge.mp h).2.2 rfl
    have hnd_uBv : (u :: Bv).Nodup := List.nodup_cons.mpr ⟨hu_not_Bv, nodup_nontrivNeighborsEdge G v u⟩
    have huBv_even : (u :: Bv).length % 2 = 0 := by simp only [List.length_cons]; dsimp only [Bv]; omega
    have huBv_cs : ∀ b ∈ u :: Bv, G.adj v b ∧ 2 ≤ G.deg b := fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hbv
      · exact ⟨G.symm huv, hu_deg⟩
      · exact hBv_cs b hbv
    let Sv₀ := initCfg (singleton v)
    have hSv0_v : Sv₀ v = false := initCfg_eq_false (singleton_self v)
    have hSv0_lv : ∀ l ∈ lv, Sv₀ l = true := fun l hl =>
      initCfg_eq_true (singleton_ne (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm)
    have hSv0_uBv : ∀ b ∈ u :: Bv, ∀ x, comp G v b x = true → Sv₀ x = true := fun _ _ _ hx =>
      initCfg_eq_true (singleton_ne (comp_ne_r hx))
    obtain ⟨SA, SB, compsA, compsB, hrA, hrB, hOut, hInA, hInB, hValA, hValB, hMA, hMB, hSum⟩ :=
      pairEven_sum_bound hT v (u :: Bv) hnd_uBv huBv_even (fun b hb => (huBv_cs b hb).1)
        (ihPairedList hT ih huBv_cs) Sv₀ hSv0_v hSv0_uBv
    have hInA' : ∀ x, inAnyComp compsA x = inComps G v (nontrivNeighbors G v) x := fun x => by
      rw [hInA x]; refine Bool.eq_iff_iff.mpr ?_; simp only [inComps_iff]
      exact ⟨fun ⟨b, hb, hxb⟩ => ⟨b, (hiffB b).mpr hb, hxb⟩, fun ⟨b, hb, hxb⟩ => ⟨b, (hiffB b).mp hb, hxb⟩⟩
    have hInB' : ∀ x, inAnyComp compsB x = inComps G v (nontrivNeighbors G v) x := fun x => by
      rw [hInB x]; refine Bool.eq_iff_iff.mpr ?_; simp only [inComps_iff]
      exact ⟨fun ⟨b, hb, hxb⟩ => ⟨b, (hiffB b).mpr hb, hxb⟩, fun ⟨b, hb, hxb⟩ => ⟨b, (hiffB b).mp hb, hxb⟩⟩
    have hl_out : ∀ l ∈ leafNeighbors G v, inComps G v (u :: Bv) l = false := fun l hl => by
      have hl' := (hiffL l).mp hl
      have hl_info := mem_leafNeighborsEdge.mp hl'
      rw [inComps_cons, Bool.or_eq_false_iff]
      constructor
      · rw [Bool.eq_false_iff]; intro hin
        exact comp_edge_disjoint hT huv l ⟨hin, comp_walkOn_mem (comp_self huv) (.cons (decide_eq_true huv_ne.symm) hl_info.1 (.nil (decide_eq_true hl_info.2.2)))⟩
      · rw [Bool.eq_false_iff]; intro hin
        obtain ⟨b, hb, hlb⟩ := (inComps_iff G v Bv l).mp hin
        have hle := comp_unique_neighbor hT (hBv_cs b hb).1 hlb hl_info.1
        subst hle; have := (hBv_cs l hb).2; have := hl_info.2.1; omega
    have hA := vertex_combine_bound hT hrA compsA hValA hInA' hMA
      (by rw [(hOut v (inComps_r_false G v (u :: Bv))).1, hSv0_v])
      (fun l hl => by rw [(hOut l (hl_out l hl)).1]; exact hSv0_lv l ((hiffL l).mp hl))
    have hB := vertex_combine_bound hT hrB compsB hValB hInB' hMB
      (by rw [(hOut v (inComps_r_false G v (u :: Bv))).2, hSv0_v])
      (fun l hl => by rw [(hOut l (hl_out l hl)).2]; exact hSv0_lv l ((hiffL l).mp hl))
    have hlen_lv : (leafNeighbors G v).length = lv.length :=
      nodup_length_eq_of_iff (nodup_leafNeighbors G v) (nodup_leafNeighborsEdge G v u) hiffL
    simp only [List.map_cons, sumNat_cons] at hSum
    rw [sumNat_map_add_one] at hSum
    change _ ≤ Fs1 G v at hA hB
    rw [hlen_lv] at hA hB
    omega
  -- Shared setup from `Su₀ = initCfg (singleton u)`
  let Su₀ := initCfg (singleton u)
  have hSu0_u : Su₀ u = false := initCfg_eq_false (singleton_self u)
  have hSu0_v : Su₀ v = true := initCfg_eq_true (singleton_ne huv_ne.symm)
  have hSu0_lu : ∀ l ∈ lu, Su₀ l = true := fun l hl =>
    initCfg_eq_true (singleton_ne (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm)
  have hSu0_lv : ∀ l ∈ lv, Su₀ l = true := fun l hl =>
    initCfg_eq_true (singleton_ne (mem_leafNeighborsEdge.mp hl).2.2)
  have hSu0_Au : ∀ a ∈ Au, ∀ x, comp G u a x = true → Su₀ x = true := fun _ _ _ hx =>
    initCfg_eq_true (singleton_ne (comp_ne_r hx))
  have hSu0_Bv : ∀ b ∈ Bv, ∀ x, comp G v b x = true → Su₀ x = true := fun b hb x hx =>
    initCfg_eq_true (singleton_ne (fun h => (mem_nontrivNeighborsEdge.mp hb).2.2
      (comp_unique hT (hBv_cs b hb).1 (G.symm huv) hx (h.symm ▸ comp_self (G.symm huv)))))
  have hlu_outA : ∀ l ∈ lu, inComps G u Au l = false := fun l hl => by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨a, ha, hla⟩ := (inComps_iff G u Au l).mp hin
    have hle := comp_unique_neighbor hT (hAu_cs a ha).1 hla (mem_leafNeighborsEdge.mp hl).1
    subst hle; have := (hAu_cs l ha).2; have := (mem_leafNeighborsEdge.mp hl).2.1; omega
  have hlv_outA : ∀ l ∈ lv, inComps G u Au l = false := fun l hl => by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨a, ha, hla⟩ := (inComps_iff G u Au l).mp hin
    have hl_info := mem_leafNeighborsEdge.mp hl
    exact comp_edge_disjoint hT huv l ⟨comp_sub_edge hT huv (hAu_cs a ha).1 (mem_nontrivNeighborsEdge.mp ha).2.2 hla,
      comp_walkOn_mem (comp_self huv) (.cons (decide_eq_true huv_ne.symm) hl_info.1 (.nil (decide_eq_true hl_info.2.2)))⟩
  have hlu_outB : ∀ l ∈ lu, inComps G v Bv l = false := fun l hl => by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨b, hb, hlb⟩ := (inComps_iff G v Bv l).mp hin
    have hl_info := mem_leafNeighborsEdge.mp hl
    exact comp_edge_disjoint hT huv l ⟨comp_walkOn_mem (comp_self (G.symm huv)) (.cons (decide_eq_true huv_ne) hl_info.1 (.nil (decide_eq_true hl_info.2.2))),
      comp_sub_edge hT (G.symm huv) (hBv_cs b hb).1 (mem_nontrivNeighborsEdge.mp hb).2.2 hlb⟩
  have hlv_outB : ∀ l ∈ lv, inComps G v Bv l = false := fun l hl => by
    rw [Bool.eq_false_iff]; intro hin
    obtain ⟨b, hb, hlb⟩ := (inComps_iff G v Bv l).mp hin
    have hle := comp_unique_neighbor hT (hBv_cs b hb).1 hlb (mem_leafNeighborsEdge.mp hl).1
    subst hle; have := (hBv_cs l hb).2; have := (mem_leafNeighborsEdge.mp hl).2.1; omega
  have hBv_ne : Bv ≠ [] := by intro h; dsimp only [Bv] at h; rw [h] at htv_odd; simp at htv_odd
  obtain ⟨b₁, restB, hBv_eq⟩ := List.exists_cons_of_ne_nil hBv_ne
  have hndB : (b₁ :: restB).Nodup := by rw [← hBv_eq]; exact nodup_nontrivNeighborsEdge G v u
  have hb1_not_restB : b₁ ∉ restB := (List.nodup_cons.mp hndB).1
  have hevenB : restB.length % 2 = 0 := by
    have : Bv.length = restB.length + 1 := by rw [hBv_eq]; simp
    dsimp only [Bv] at htv_odd this; omega
  have hBv_cs' : ∀ b ∈ b₁ :: restB, G.adj v b ∧ 2 ≤ G.deg b := fun b hb => hBv_cs b (hBv_eq ▸ hb)
  have hb1_info := hBv_cs' b₁ List.mem_cons_self
  by_cases htu_zero : Au.length = 0
  · -- Subcases 5b (`1 ≤ lv.length`) & 5c (`lv = []`)
    have hAu_nil : Au = [] := List.eq_nil_of_length_eq_zero htu_zero
    have hu_pos := leafNeighborsEdge_add_nontriv_pos huv hu_deg
    have hlu_pos : 1 ≤ lu.length := by dsimp only [lu, Au] at hu_pos htu_zero ⊢; omega
    have hTu_eq : alpha (induceGraph G (comp G v u)) ≤ lu.length := by
      have h1 := alpha_Tu_le hT huv
      dsimp only [lu, Au] at h1 hAu_nil hlu_pos ⊢
      rw [hAu_nil] at h1; simp only [List.map_nil, sumNat_nil, Nat.add_zero] at h1
      have h0 : (leafNeighborsEdge G u v).length ≠ 0 := by omega
      simp only [h0, ↓reduceIte, Nat.add_zero] at h1; exact h1
    have hlu_le_Tu : lu.length ≤ alpha (induceGraph G (comp G v u)) := by
      let eTu := induceEmb G (comp G v u)
      let Ilu : Fin (vertsOf (comp G v u)).length → Bool := fun a => decide (eTu.toFun a ∈ lu)
      have hIlu : IsIndep (induceGraph G (comp G v u)) Ilu := fun x y hxy ⟨hx, hy⟩ => by
        simp only [Ilu, decide_eq_true_eq] at hx hy
        have hgad : G.adj (eTu.toFun x) (eTu.toFun y) := eTu.map_adj.mp hxy
        have hx_info := mem_leafNeighborsEdge.mp hx
        have hy_info := mem_leafNeighborsEdge.mp hy
        obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff (eTu.toFun x)).mp hx_info.2.1
        have hyu : eTu.toFun y = u := (huniq _ hgad).trans (huniq u (G.symm hx_info.1)).symm
        exact (G.ne_of_adj hy_info.1).symm hyu
      have hIlu_card : card Ilu = lu.length := by
        have hmem : ∀ l ∈ lu, comp G v u l = true := fun l hl =>
          comp_walkOn_mem (comp_self (G.symm huv)) (.cons (decide_eq_true huv_ne) (mem_leafNeighborsEdge.mp hl).1 (.nil (decide_eq_true (mem_leafNeighborsEdge.mp hl).2.2)))
        have heq : card Ilu = (List.finRange n).countP (fun z => decide (z ∈ lu)) := by
          have h1 := eTu.card_pull_eq (fun z => decide (z ∈ lu))
          have hpull_eq : eTu.pull (fun z => decide (z ∈ lu)) = Ilu := rfl
          rw [hpull_eq] at h1
          have h2 : (List.finRange n).countP (fun z => eTu.inSet z && decide (z ∈ lu)) =
              (List.finRange n).countP (fun z => decide (z ∈ lu)) := countP_congr (fun z _ => by
            by_cases hz : z ∈ lu
            · simp [eTu, induceEmb_inSet, hz, hmem z hz]
            · simp [hz])
          exact h1.trans h2
        rw [← countP_leafList_eq_aux lu (nodup_leafNeighborsEdge G u v)]; exact heq
      rw [← hIlu_card]; exact le_alpha_of_indep hIlu
    by_cases hlv_zero : lv.length = 0
    · -- Subcase 5c: `t_u = 0, s_u ≥ 1, s_v = 0, t_v ≥ 1` odd
      have hP3_u := prove_P3 hn hT ih u
      have h1_tv : 1 ≤ Bv.length := by dsimp only [Bv] at htv_odd ⊢; omega
      dsimp only [lu, lv, Au, Bv] at h2Fsv hTu_eq hlu_le_Tu hP3_u halpha_edge h1_tv hlu_pos hlv_zero hAu_nil ⊢
      rw [hAu_nil, hlv_zero] at halpha_edge
      simp only [List.map_nil, sumNat_nil, Nat.add_zero, or_true, ↓reduceIte] at halpha_edge
      rw [hlv_zero] at h2Fsv
      simp only [Nat.mul_zero, Nat.zero_add] at h2Fsv
      constructor
      · omega
      · intro hcond
        rw [hAu_nil, hlv_zero] at hcond
        simp only [List.length_nil] at hcond
        have h3_tv : 3 ≤ (nontrivNeighborsEdge G v u).length := by omega
        omega
    · -- Subcase 5b: `t_u = 0, s_u ≥ 1, s_v ≥ 1, t_v ≥ 1` odd -> `Fs1 G u + Fs1 G v ≥ alpha G + 1`
      have hlv_pos : 1 ≤ lv.length := by omega
      have hlv_ne : lv ≠ [] := by intro h; rw [h] at hlv_pos; simp at hlv_pos
      obtain ⟨y₁, lv', hlv_eq⟩ := List.exists_cons_of_ne_nil hlv_ne
      have hy1_mem : y₁ ∈ lv := hlv_eq ▸ List.mem_cons_self
      have hy1_info := mem_leafNeighborsEdge.mp hy1_mem
      have hy1_not_lv' : y₁ ∉ lv' := (List.nodup_cons.mp (by rw [← hlv_eq]; exact nodup_leafNeighborsEdge G v u)).1
      have hnd_lv' : lv'.Nodup := (List.nodup_cons.mp (by rw [← hlv_eq]; exact nodup_leafNeighborsEdge G v u)).2
      let pB := ihPairedComp hT ih hb1_info.1 hb1_info.2
      have hy1_ne_b1 : y₁ ≠ b₁ := fun h => by
        have := hlv_outB y₁ hy1_mem; rw [h, hBv_eq, inComps_cons, comp_self hb1_info.1] at this; simp at this
      have hy1_ne_pB' : y₁ ≠ pB.c' := fun h => by
        have := hlv_outB y₁ hy1_mem; rw [h, hBv_eq, inComps_cons, pB.mem_c'] at this; simp at this
      have hpB'_ne_v : pB.c' ≠ v := comp_ne_r pB.mem_c'
      have hpB'_ne_u : pB.c' ≠ u := fun h => (mem_nontrivNeighborsEdge.mp (hBv_eq ▸ List.mem_cons_self)).2.2
        (comp_unique hT hb1_info.1 (G.symm huv) pB.mem_c' (h.symm ▸ comp_self (G.symm huv)))
      -- Apply G5 `(y₁; b₁, pB.c')` from `Su₀`
      let Su₁ := clearHoles Su₀ [v, y₁, pB.c']
      have hr_u1 : Reach G Su₀ Su₁ :=
        gadget_G5 huv hy1_info.1 hb1_info.1 pB.adj_cc' hSu0_u hSu0_v (hSu0_lv y₁ hy1_mem)
          (hSu0_Bv b₁ (hBv_eq ▸ List.mem_cons_self) b₁ (comp_self hb1_info.1))
          (hSu0_Bv b₁ (hBv_eq ▸ List.mem_cons_self) pB.c' pB.mem_c') hy1_ne_b1 hy1_ne_pB' hpB'_ne_v
      have hSu1_v : Su₁ v = false := by dsimp [Su₁]; exact clearHoles_mem _ (by simp)
      have hSu1_u : Su₁ u = false := by
        dsimp [Su₁]; rw [clearHoles_not_mem _ (by simp [huv_ne, hy1_info.2.2.symm, hpB'_ne_u.symm]), hSu0_u]
      have hSu1_restB : ∀ b ∈ restB, ∀ x, comp G v b x = true → Su₁ x = true := fun b hb x hx => by
        have hxv : x ≠ v := comp_ne_r hx
        have hxy1 : x ≠ y₁ := fun h => by
          have hin : inComps G v Bv y₁ = true := by
            rw [← h, hBv_eq, inComps_cons, Bool.or_eq_true]
            exact Or.inr ((inComps_iff G v restB x).mpr ⟨b, hb, hx⟩)
          rw [hlv_outB y₁ hy1_mem] at hin
          exact Bool.noConfusion hin
        have hxpB' : x ≠ pB.c' := fun h => by
          have hb_ne_b1 : b ≠ b₁ := fun heq => hb1_not_restB (heq ▸ hb)
          exact hb_ne_b1 (comp_unique hT (hBv_cs' b (List.mem_cons_of_mem _ hb)).1 hb1_info.1 hx (h.symm ▸ pB.mem_c'))
        dsimp [Su₁]; rw [clearHoles_not_mem _ (by simp [hxv, hxy1, hxpB'])]
        exact hSu0_Bv b (hBv_eq ▸ List.mem_cons_of_mem _ hb) x hx
      -- Pair `restB` (even, possibly empty) at `v` from `Su₁`
      have hnd_restB : restB.Nodup := (List.nodup_cons.mp hndB).2
      have hrestB_cs : ∀ b ∈ restB, G.adj v b ∧ 2 ≤ G.deg b := fun b hb => hBv_cs' b (List.mem_cons_of_mem _ hb)
      obtain ⟨SA, SB, cRA, cRB, hrA, hrB, hOutR, hInRA, hInRB, hValRA, hValRB, hMRA, hMRB, hSumR⟩ :=
        pairEven_sum_bound hT v restB hnd_restB hevenB (fun b hb => (hrestB_cs b hb).1)
          (ihPairedList hT ih hrestB_cs) Su₁ hSu1_v hSu1_restB
      let cB1 := mkCompAt hT hb1_info.1 pB.ac'
      have hIA_nil : ∀ x, inAnyComp ([] : List (CompData G)) x = inComps G u Au x := fun x => by
        rw [hAu_nil]; rfl
      have hRunU : ∀ (S : Fin n → Bool) (cR : List (CompData G)),
          Reach G Su₁ S →
          (∀ x, inComps G v restB x = false → S x = Su₁ x) →
          (∀ x, inAnyComp cR x = inComps G v restB x) →
          CompListValid cR →
          (∀ d ∈ cR, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a)) →
          lu.length + lv'.length + (card cB1.1.target + sumNat (cR.map (fun d => card d.target))) ≤ Fs1 G u := by
        intro S cR hrR hOR hIR hValR hMR
        have hIn_all : ∀ x, inAnyComp (cB1.1 :: cR) x = inComps G v Bv x := fun x => by
          change (cB1.1.emb.inSet x || inAnyComp cR x) = _
          rw [cB1.2.1, hIR, hBv_eq, inComps_cons]
        have hVal_all : CompListValid (cB1.1 :: cR) :=
          CompListValid_cons_comp hT hb1_info.1 cB1.2.1 hValR hIR hb1_not_restB (fun b hb => (hrestB_cs b hb).1)
        have hB1_out_rest : ∀ x, comp G v b₁ x = true → inComps G v restB x = false := fun x hx => by
          rw [Bool.eq_false_iff]; intro hin
          obtain ⟨b, hb, hxb⟩ := (inComps_iff G v restB x).mp hin
          exact hb1_not_restB ((comp_unique hT hb1_info.1 (hrestB_cs b hb).1 hx hxb).symm ▸ hb)
        have hM_all : ∀ d ∈ cB1.1 :: cR, ∀ a : Fin d.m, S (d.emb.toFun a) = !(d.hole a) := fun d hd a => by
          rcases List.mem_cons.mp hd with rfl | hdR
          · apply cB1.2.2.1 S; intro x hx
            rw [hOR x (hB1_out_rest x hx), pB.ac'_eq]
            have hxv : x ≠ v := comp_ne_r hx
            have hxy1 : x ≠ y₁ := fun h => by
              have := hlv_outB y₁ hy1_mem; rw [← h, hBv_eq, inComps_cons, hx] at this; simp at this
            by_cases hxp : x = pB.c'
            · subst hxp; simp [clearHoles_mem, Su₁]
            · dsimp [Su₁]; rw [clearHoles_not_mem _ (by simp [hxv, hxy1, hxp]), hSu0_Bv b₁ (hBv_eq ▸ List.mem_cons_self) x hx]; simp [hxp]
          · exact hMR d hdR a
        have hu_out_rest : inComps G v restB u = false := by
          rw [Bool.eq_false_iff]; intro hin
          obtain ⟨b, hb, hub⟩ := (inComps_iff G v restB u).mp hin
          exact (mem_nontrivNeighborsEdge.mp (hBv_eq ▸ List.mem_cons_of_mem _ hb)).2.2
            (comp_unique hT (hrestB_cs b hb).1 (G.symm huv) hub (comp_self (G.symm huv)))
        have hlu_disj_lv : ∀ x, x ∈ lu → x ∈ lv → False := fun x hx1 hx2 => by
          have h1 := mem_leafNeighborsEdge.mp hx1; have h2 := mem_leafNeighborsEdge.mp hx2
          exact comp_edge_disjoint hT huv x
            ⟨comp_walkOn_mem (comp_self (G.symm huv)) (.cons (decide_eq_true huv_ne) h1.1 (.nil (decide_eq_true h1.2.2))),
             comp_walkOn_mem (comp_self huv) (.cons (decide_eq_true huv_ne.symm) h2.1 (.nil (decide_eq_true h2.2.2)))⟩
        have hlu_disj_lv' : ∀ x, x ∈ lu → x ∈ lv' → False := fun x hx1 hx2 =>
          hlu_disj_lv x hx1 (hlv_eq ▸ List.mem_cons_of_mem _ hx2)
        have hSu : S u = false := (hOR u hu_out_rest).trans hSu1_u
        have hSv : S v = false := (hOR v (inComps_r_false G v restB)).trans hSu1_v
        have hle := edge_pegs_combine_bound hT huv (hr_u1.trans hrR) [] (cB1.1 :: cR)
          CompListValid.nil hVal_all hIA_nil hIn_all (fun _ h => by simp at h) hM_all
          (fun _ h => Bool.noConfusion (hSu.symm.trans h))
          (fun _ h => Bool.noConfusion (hSv.symm.trans h))
          (lu ++ lv') (List.nodup_append.mpr ⟨nodup_leafNeighborsEdge G u v, hnd_lv', fun x hx y hy heq => hlu_disj_lv' x hx (heq ▸ hy)⟩)
          (fun p hp => by
            simp only [List.mem_append] at hp
            rcases hp with hpl | hpl
            · have hp_outB := hlu_outB p hpl
              have hp_out_rest : inComps G v restB p = false := by
                rw [Bool.eq_false_iff]; intro hin
                have := hp_outB; rw [hBv_eq, inComps_cons, hin, Bool.or_true] at this; simp at this
              have hp_v : p ≠ v := (mem_leafNeighborsEdge.mp hpl).2.2
              have hp_y1 : p ≠ y₁ := fun h => hlu_disj_lv p hpl (h ▸ hy1_mem)
              have hp_pB' : p ≠ pB.c' := fun h => by
                have := hp_outB; rw [h, hBv_eq, inComps_cons, pB.mem_c'] at this; simp at this
              refine ⟨by rw [inAnyComp_append, hIA_nil, hIn_all, hAu_nil, inComps_nil, Bool.false_or]; exact hp_outB, ?_⟩
              rw [hOR p hp_out_rest]; dsimp [Su₁]; rw [clearHoles_not_mem _ (by simp [hp_v, hp_y1, hp_pB']), hSu0_lu p hpl]
            · have hp_lv : p ∈ lv := hlv_eq ▸ List.mem_cons_of_mem _ hpl
              have hp_outB := hlv_outB p hp_lv
              have hp_out_rest : inComps G v restB p = false := by
                rw [Bool.eq_false_iff]; intro hin
                have := hp_outB; rw [hBv_eq, inComps_cons, hin, Bool.or_true] at this; simp at this
              have hp_v : p ≠ v := (G.ne_of_adj (mem_leafNeighborsEdge.mp hp_lv).1).symm
              have hp_y1 : p ≠ y₁ := fun h => hy1_not_lv' (h ▸ hpl)
              have hp_pB' : p ≠ pB.c' := fun h => by
                have := hp_outB; rw [h, hBv_eq, inComps_cons, pB.mem_c'] at this; simp at this
              refine ⟨by rw [inAnyComp_append, hIA_nil, hIn_all, hAu_nil, inComps_nil, Bool.false_or]; exact hp_outB, ?_⟩
              rw [hOR p hp_out_rest]; dsimp [Su₁]; rw [clearHoles_not_mem _ (by simp [hp_v, hp_y1, hp_pB']), hSu0_lv p hp_lv])
        simp only [List.length_append, List.map_nil, sumNat_nil, Nat.add_zero, List.map_cons, sumNat_cons] at hle
        exact hle
      have hAu1 := hRunU SA cRA hrA (fun x hx => (hOutR x hx).1) hInRA hValRA hMRA
      have hAu2 := hRunU SB cRB hrB (fun x hx => (hOutR x hx).2) hInRB hValRB hMRB
      rw [cB1.2.2.2] at hAu1 hAu2
      have hP3_B1 := (ihClaimsComp hT ih hb1_info.1 hb1_info.2).P3 pB.ac'
      rw [sumNat_map_add_one] at hSumR
      have hBv_sum : sumNat (Bv.map (fun b => alpha (induceGraph G (comp G v b)))) =
          alpha (induceGraph G (comp G v b₁)) + sumNat (restB.map (fun b => alpha (induceGraph G (comp G v b)))) := by
        rw [hBv_eq]; simp only [List.map_cons, sumNat_cons]
      have hBv_len : Bv.length = 1 + restB.length := by rw [hBv_eq]; simp; omega
      have hlv_len : lv.length = 1 + lv'.length := by rw [hlv_eq]; simp; omega
      change _ ≤ Fs1 G u at hAu1 hAu2
      dsimp only [lu, lv, Au, Bv] at h2Fsv hlu_le_Tu hAu1 hAu2 hP3_B1 hSumR hBv_sum hBv_len hlv_len halpha_edge hlu_pos hlv_pos hAu_nil ⊢
      rw [hAu_nil] at halpha_edge
      simp only [List.map_nil, sumNat_nil, Nat.add_zero] at halpha_edge
      have h0 : ¬ ((leafNeighborsEdge G u v).length = 0 ∨ (leafNeighborsEdge G v u).length = 0) := by omega
      simp only [h0, ↓reduceIte, Nat.add_zero] at halpha_edge
      exact ⟨by omega, fun _ => by omega⟩
  · -- Subcase 5a: `2 ≤ t_u` even (`Au = a₁ :: a₂ :: restA`, `Bv = b₁ :: restB`)
    have htu_2 : 2 ≤ Au.length := by dsimp only [Au] at htu_zero htu_even ⊢; omega
    obtain ⟨a₁, a₂, restA, hAu_eq⟩ := exists_two_of_len_ge_two htu_2
    have hndA : (a₁ :: a₂ :: restA).Nodup := by rw [← hAu_eq]; exact nodup_nontrivNeighborsEdge G u v
    have hevenA : restA.length % 2 = 0 := by
      have : Au.length = restA.length + 2 := by rw [hAu_eq]; simp
      dsimp only [Au] at htu_even this; omega
    have hAu_cs' : ∀ a ∈ a₁ :: a₂ :: restA, G.adj u a ∧ 2 ≤ G.deg a := fun a ha => hAu_cs a (hAu_eq ▸ ha)
    have ha_ne_v : ∀ a ∈ a₁ :: a₂ :: restA, a ≠ v := fun a ha => (mem_nontrivNeighborsEdge.mp (hAu_eq ▸ ha)).2.2
    have hb_ne_u : ∀ b ∈ b₁ :: restB, b ≠ u := fun b hb => (mem_nontrivNeighborsEdge.mp (hBv_eq ▸ hb)).2.2
    obtain ⟨SA, SB, cuA, cuB, cvA, cvB, hrA, hrB, hSAu, hSBu, hSAv, hSBv, hOut,
      hInUA, hInUB, hInVA, hInVB, hValUA, hValUB, hValVA, hValVB, hMUA, hMUB, hMVA, hMVB, hSum⟩ :=
      apply_G4_even_odd hT ih huv hndA hndB hevenA hevenB hAu_cs' hBv_cs' ha_ne_v hb_ne_u Su₀ hSu0_u hSu0_v
        (fun a ha x hx => hSu0_Au a (hAu_eq ▸ ha) x hx) (fun b hb x hx => hSu0_Bv b (hBv_eq ▸ hb) x hx)
    have hInUA' : ∀ x, inAnyComp cuA x = inComps G u Au x := fun x => by rw [hInUA x, hAu_eq]
    have hInUB' : ∀ x, inAnyComp cuB x = inComps G u Au x := fun x => by rw [hInUB x, hAu_eq]
    have hInVA' : ∀ x, inAnyComp cvA x = inComps G v Bv x := fun x => by rw [hInVA x, hBv_eq]
    have hInVB' : ∀ x, inAnyComp cvB x = inComps G v Bv x := fun x => by rw [hInVB x, hBv_eq]
    have hAu1 := edge_combine_bound hT huv hrA cuA cvA hValUA hValVA hInUA' hInVA' hMUA hMVA hSAu hSAv
      (fun l hl => by rw [(hOut l (mem_leafNeighborsEdge.mp hl).2.2 (hAu_eq ▸ hlu_outA l hl) (hBv_eq ▸ hlu_outB l hl)).1, hSu0_lu l hl])
      (fun l hl => by rw [(hOut l (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm (hAu_eq ▸ hlv_outA l hl) (hBv_eq ▸ hlv_outB l hl)).1, hSu0_lv l hl])
    have hAu2 := edge_combine_bound hT huv hrB cuB cvB hValUB hValVB hInUB' hInVB' hMUB hMVB hSBu hSBv
      (fun l hl => by rw [(hOut l (mem_leafNeighborsEdge.mp hl).2.2 (hAu_eq ▸ hlu_outA l hl) (hBv_eq ▸ hlu_outB l hl)).2, hSu0_lu l hl])
      (fun l hl => by rw [(hOut l (G.ne_of_adj (mem_leafNeighborsEdge.mp hl).1).symm (hAu_eq ▸ hlv_outA l hl) (hBv_eq ▸ hlv_outB l hl)).2, hSu0_lv l hl])
    have hSum' : sumNat (cuA.map (fun d => card d.target)) + sumNat (cuB.map (fun d => card d.target)) +
        sumNat (cvA.map (fun d => card d.target)) + sumNat (cvB.map (fun d => card d.target)) ≥
        sumNat (Au.map (fun a => alpha (induceGraph G (comp G u a)))) + Au.length +
        (alpha (induceGraph G (comp G v b₁)) - 1) +
        (sumNat (restB.map (fun b => alpha (induceGraph G (comp G v b)))) + restB.length) := by
      have h1 : sumNat ((a₁ :: a₂ :: restA).map (fun a => alpha (induceGraph G (comp G u a)) + 1)) =
          sumNat (Au.map (fun a => alpha (induceGraph G (comp G u a)))) + Au.length := by
        rw [hAu_eq, sumNat_map_add_one]
      have h2 : sumNat (restB.map (fun b => alpha (induceGraph G (comp G v b)) + 1)) =
          sumNat (restB.map (fun b => alpha (induceGraph G (comp G v b)))) + restB.length :=
        sumNat_map_add_one restB _
      rw [h1, h2] at hSum
      exact hSum
    have hBv_sum : sumNat (Bv.map (fun b => alpha (induceGraph G (comp G v b)))) =
        alpha (induceGraph G (comp G v b₁)) + sumNat (restB.map (fun b => alpha (induceGraph G (comp G v b)))) := by
      rw [hBv_eq]; simp only [List.map_cons, sumNat_cons]
    have hBv_len : Bv.length = 1 + restB.length := by rw [hBv_eq]; simp; omega
    have halpha_Tv' : alpha (induceGraph G (comp G u v)) ≤ lv.length + (if lv.length = 0 then 1 else 0) +
        sumNat (Bv.map (fun b => alpha (induceGraph G (comp G v b)))) := halpha_Tv
    change _ ≤ Fs1 G u at hAu1 hAu2
    dsimp only [lu, lv, Au, Bv] at h2Fsv hAu1 hAu2 hSum' hBv_sum hBv_len halpha_Tv' halpha_sum halpha_edge htu_2 ⊢
    by_cases h0v : (leafNeighborsEdge G v u).length = 0
    · simp only [h0v, ↓reduceIte, or_true] at halpha_Tv' halpha_edge
      exact ⟨by omega, fun _ => by omega⟩
    · simp only [h0v, ↓reduceIte, Nat.add_zero] at halpha_Tv'
      by_cases h0u : (leafNeighborsEdge G u v).length = 0 <;>
        simp only [h0u, h0v, or_self, true_or, ↓reduceIte] at halpha_edge <;>
        exact ⟨by omega, fun _ => by omega⟩

/-- Part 4 `(P₁)`: for `n ≥ 4`, every edge `uv` satisfies `Fs1 G u + Fs1 G v ≥ alpha G`. -/
private theorem prove_P1 {n : Nat} (hn : 4 ≤ n) {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H) :
    ∀ u v : Fin n, G.adj u v → Fs1 G u + Fs1 G v ≥ alpha G := by
  intro u v huv
  by_cases hdu1 : G.deg u = 1
  · have h := prove_P1_leaf_edge hn hT ih (G.symm huv) hdu1; omega
  · have hdu2 : 2 ≤ G.deg u := by have := deg_pos_of_adj huv; omega
    by_cases hdv1 : G.deg v = 1
    · have h := prove_P1_leaf_edge hn hT ih huv hdv1; omega
    · have hdv2 : 2 ≤ G.deg v := by have := deg_pos_of_adj (G.symm huv); omega
      by_cases htu_even : (nontrivNeighborsEdge G u v).length % 2 = 0
      · by_cases htv_even : (nontrivNeighborsEdge G v u).length % 2 = 0
        · by_cases hboth0 : (nontrivNeighborsEdge G u v).length = 0 ∧ (nontrivNeighborsEdge G v u).length = 0
          · exact prove_P1_double_star hT huv hdu2 hdv2
              (List.eq_nil_of_length_eq_zero hboth0.1) (List.eq_nil_of_length_eq_zero hboth0.2)
          · by_cases htv2 : 2 ≤ (nontrivNeighborsEdge G v u).length
            · have h := prove_P1_even_even hT ih huv hdu2 hdv2 htu_even htv_even htv2; omega
            · have htu2 : 2 ≤ (nontrivNeighborsEdge G u v).length := by omega
              have h := prove_P1_even_even hT ih (G.symm huv) hdv2 hdu2 htv_even htu_even htu2; omega
        · have htv_odd : (nontrivNeighborsEdge G v u).length % 2 = 1 := by omega
          exact (prove_P1_even_odd hn hT ih huv hdu2 hdv2 htu_even htv_odd).1
      · have htu_odd : (nontrivNeighborsEdge G u v).length % 2 = 1 := by omega
        by_cases htv_even : (nontrivNeighborsEdge G v u).length % 2 = 0
        · have h := (prove_P1_even_odd hn hT ih (G.symm huv) hdv2 hdu2 htv_even htu_odd).1; omega
        · have htv_odd : (nontrivNeighborsEdge G v u).length % 2 = 1 := by omega
          have h := prove_P1_odd_odd hT ih huv hdu2 hdv2 htu_odd htv_odd; omega

/-- Special caterpillar hub case for `(P₂)` at `r`: `leafNeighbors G r = []`,
    `nontrivNeighbors G r = [w₁, w₂]`, and `nontrivNeighborsEdge G w₁ r = []`,
    `nontrivNeighborsEdge G w₂ r = []` (`T = K_{1, s₁} - r - K_{1, s₂}`). -/
private theorem prove_P2_double_star_hub {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {r w₁ w₂ : Fin n} (hLs : leafNeighbors G r = []) (hCr : nontrivNeighbors G r = [w₁, w₂])
    (hW1 : nontrivNeighborsEdge G w₁ r = []) (hW2 : nontrivNeighborsEdge G w₂ r = []) :
    Fs1 G r + Fs1 G w₁ ≥ alpha G + 1 := by
  have hrw1 : G.adj r w₁ := (mem_nontrivNeighbors.mp (hCr ▸ List.mem_cons_self)).1
  have hw1_deg : 2 ≤ G.deg w₁ := (mem_nontrivNeighbors.mp (hCr ▸ List.mem_cons_self)).2
  have hrw2 : G.adj r w₂ := (mem_nontrivNeighbors.mp (hCr ▸ List.mem_cons_of_mem _ List.mem_cons_self)).1
  have hw2_deg : 2 ≤ G.deg w₂ := (mem_nontrivNeighbors.mp (hCr ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
  have hw1_ne_w2 : w₁ ≠ w₂ := fun h => by
    have hnd := nodup_nontrivNeighbors G r; rw [hCr, h] at hnd
    exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
  have hr_ne_w1 : r ≠ w₁ := G.ne_of_adj hrw1
  have hr_ne_w2 : r ≠ w₂ := G.ne_of_adj hrw2
  let L1 := leafNeighborsEdge G w₁ r
  let L2 := leafNeighborsEdge G w₂ r
  have h1_pos := leafNeighborsEdge_add_nontriv_pos (G.symm hrw1) hw1_deg
  have h2_pos := leafNeighborsEdge_add_nontriv_pos (G.symm hrw2) hw2_deg
  have hs1_pos : 1 ≤ L1.length := by dsimp only [L1]; rw [hW1] at h1_pos; simpa using h1_pos
  have hs2_pos : 1 ≤ L2.length := by dsimp only [L2]; rw [hW2] at h2_pos; simpa using h2_pos
  have hL1_ne : L1 ≠ [] := by intro h; rw [h] at hs1_pos; simp at hs1_pos
  obtain ⟨y₁, L1', hL1_eq⟩ := List.exists_cons_of_ne_nil hL1_ne
  have hy1_mem : y₁ ∈ L1 := hL1_eq ▸ List.mem_cons_self
  have hy1_info := mem_leafNeighborsEdge.mp hy1_mem
  have hy1_not_L1' : y₁ ∉ L1' := (List.nodup_cons.mp (by rw [← hL1_eq]; exact nodup_leafNeighborsEdge G w₁ r)).1
  have hnd_L1' : L1'.Nodup := (List.nodup_cons.mp (by rw [← hL1_eq]; exact nodup_leafNeighborsEdge G w₁ r)).2
  have hL1_comp : ∀ z ∈ L1, comp G r w₁ z = true := fun z hz => by
    have h1 := mem_leafNeighborsEdge.mp hz
    exact comp_walkOn_mem (comp_self hrw1) (.cons (decide_eq_true hr_ne_w1.symm) h1.1 (.nil (decide_eq_true h1.2.2)))
  have hL2_comp : ∀ z ∈ L2, comp G r w₂ z = true := fun z hz => by
    have h2 := mem_leafNeighborsEdge.mp hz
    exact comp_walkOn_mem (comp_self hrw2) (.cons (decide_eq_true hr_ne_w2.symm) h2.1 (.nil (decide_eq_true h2.2.2)))
  have hL1_disj_L2 : ∀ a, a ∈ L1 → a ∈ L2 → False := fun a ha1 ha2 =>
    hw1_ne_w2 (comp_unique hT hrw1 hrw2 (hL1_comp a ha1) (hL2_comp a ha2))
  have hL1_ne_w2 : ∀ a ∈ L1, a ≠ w₂ := fun a ha h =>
    hw1_ne_w2.symm (comp_unique hT hrw2 hrw1 (comp_self hrw2) (h ▸ hL1_comp a ha))
  have hL2_ne_w1 : ∀ a ∈ L2, a ≠ w₁ := fun a ha h =>
    hw1_ne_w2 (comp_unique hT hrw1 hrw2 (comp_self hrw1) (h ▸ hL2_comp a ha))
  have hr_not_L1' : r ∉ L1' := fun h => (mem_leafNeighborsEdge.mp (hL1_eq ▸ List.mem_cons_of_mem _ h)).2.2 rfl
  have hr_not_L2 : r ∉ L2 := fun h => (mem_leafNeighborsEdge.mp h).2.2 rfl
  -- Upper bound on `alpha G`: `alpha G ≤ 1 + s₁ + s₂`
  have halpha_le : alpha G ≤ 1 + L1.length + L2.length := by
    have h0 := alpha_le_at_vertex hT r
    have ha1 := alpha_Tu_le hT (G.symm hrw1)
    have ha2 := alpha_Tu_le hT (G.symm hrw2)
    rw [hLs, hCr] at h0
    simp only [List.length_nil, ↓reduceIte, List.map_cons, List.map_nil, sumNat_cons, sumNat_nil, Nat.add_zero] at h0
    dsimp only [L1, L2] at ha1 ha2 hs1_pos hs2_pos ⊢
    rw [hW1] at ha1; rw [hW2] at ha2
    simp only [List.map_nil, sumNat_nil, Nat.add_zero] at ha1 ha2
    have h01 : (leafNeighborsEdge G w₁ r).length ≠ 0 := by omega
    have h02 : (leafNeighborsEdge G w₂ r).length ≠ 0 := by omega
    simp only [h01, h02, ↓reduceIte, Nat.add_zero] at ha1 ha2
    omega
  have hall_verts : ∀ z : Fin n, z = r ∨ z = w₁ ∨ z = w₂ ∨ z ∈ L1 ∨ z ∈ L2 := by
    intro z
    by_cases hzr : z = r
    · exact Or.inl hzr
    · obtain ⟨c, hrc, hzc⟩ := comp_cover hT hzr
      by_cases hc_deg1 : G.deg c = 1
      · exfalso; have hm : c ∈ leafNeighbors G r := mem_leafNeighbors.mpr ⟨hrc, hc_deg1⟩
        rw [hLs] at hm; simp at hm
      · have hcm : c ∈ nontrivNeighbors G r := mem_nontrivNeighbors.mpr ⟨hrc, by have := deg_pos_of_adj (G.symm hrc); omega⟩
        rw [hCr] at hcm
        rcases List.mem_cons.mp hcm with hcw1 | hcm2
        · rw [hcw1] at hrc hzc
          by_cases hzw : z = w₁
          · exact Or.inr (Or.inl hzw)
          · obtain ⟨d, hw1d, hzd⟩ := comp_cover hT hzw
            have hdr : d ≠ r := fun h =>
              comp_edge_disjoint hT hrw1 z ⟨h ▸ hzd, hzc⟩
            by_cases hd2 : 2 ≤ G.deg d
            · exfalso; have hm : d ∈ nontrivNeighborsEdge G w₁ r := mem_nontrivNeighborsEdge.mpr ⟨hw1d, hd2, hdr⟩
              rw [hW1] at hm; simp at hm
            · have hd1 : G.deg d = 1 := by have := deg_pos_of_adj (G.symm hw1d); omega
              have hzd' : z = d := comp_eq_singleton_of_deg_one hw1d hd1 z hzd
              exact Or.inr (Or.inr (Or.inr (Or.inl (hzd' ▸ mem_leafNeighborsEdge.mpr ⟨hw1d, hd1, hdr⟩))))
        · have hcw2 : c = w₂ := List.mem_singleton.mp hcm2
          rw [hcw2] at hrc hzc
          by_cases hzw : z = w₂
          · exact Or.inr (Or.inr (Or.inl hzw))
          · obtain ⟨d, hw2d, hzd⟩ := comp_cover hT hzw
            have hdr : d ≠ r := fun h =>
              comp_edge_disjoint hT hrw2 z ⟨h ▸ hzd, hzc⟩
            by_cases hd2 : 2 ≤ G.deg d
            · exfalso; have hm : d ∈ nontrivNeighborsEdge G w₂ r := mem_nontrivNeighborsEdge.mpr ⟨hw2d, hd2, hdr⟩
              rw [hW2] at hm; simp at hm
            · have hd1 : G.deg d = 1 := by have := deg_pos_of_adj (G.symm hw2d); omega
              have hzd' : z = d := comp_eq_singleton_of_deg_one hw2d hd1 z hzd
              exact Or.inr (Or.inr (Or.inr (Or.inr (hzd' ▸ mem_leafNeighborsEdge.mpr ⟨hw2d, hd1, hdr⟩))))
  have hpegs_indep : ∀ (S : Fin n → Bool),
      ((S w₁ = false ∧ S w₂ = false) ∨ (S w₁ = false ∧ S r = false ∧ ∀ b ∈ L2, S b = false)) →
      (∀ z ∈ L1, S z = true → S w₁ = false) →
      (∀ z ∈ L2, S z = true → S w₂ = false) →
      IsIndep G S := by
    intro S hholes hL1_ok hL2_ok a b hab ⟨ha, hb⟩
    rcases hall_verts a with har | haw1 | haw2 | ha1 | ha2
    · -- `a = r`: neighbor `b` must be `w₁` or `w₂`
      rw [har] at hab
      obtain ⟨c, hrc, hbc⟩ := comp_cover hT (G.ne_of_adj hab).symm
      by_cases hc1 : G.deg c = 1
      · have hm : c ∈ leafNeighbors G r := mem_leafNeighbors.mpr ⟨hrc, hc1⟩; rw [hLs] at hm; simp at hm
      · have hm : c ∈ nontrivNeighbors G r := mem_nontrivNeighbors.mpr ⟨hrc, by have := deg_pos_of_adj (G.symm hrc); omega⟩
        rw [hCr] at hm
        rcases List.mem_cons.mp hm with hcw1 | hm2
        · have hbw1 : b = w₁ := comp_unique_neighbor hT hrw1 (hcw1 ▸ hbc) hab
          rw [hbw1] at hb
          rcases hholes with ⟨hw1, _⟩ | ⟨hw1, _⟩ <;> exact Bool.noConfusion (hw1.symm.trans hb)
        · have hcw2 : c = w₂ := List.mem_singleton.mp hm2
          have hbw2 : b = w₂ := comp_unique_neighbor hT hrw2 (hcw2 ▸ hbc) hab
          rw [hbw2] at hb; rw [har] at ha
          rcases hholes with ⟨_, hw2⟩ | ⟨_, hr, _⟩
          · exact Bool.noConfusion (hw2.symm.trans hb)
          · exact Bool.noConfusion (hr.symm.trans ha)
    · rw [haw1] at ha
      rcases hholes with ⟨hw1, _⟩ | ⟨hw1, _⟩ <;> exact Bool.noConfusion (hw1.symm.trans ha)
    · rw [haw2] at ha hab
      rcases hholes with ⟨_, hw2⟩ | ⟨hw1, hr_false, hL2f⟩
      · exact Bool.noConfusion (hw2.symm.trans ha)
      · rcases hall_verts b with hbr | hbw1 | hbw2 | hb1 | hb2
        · rw [hbr] at hb; exact Bool.noConfusion (hr_false.symm.trans hb)
        · rw [hbw1] at hb; exact Bool.noConfusion (hw1.symm.trans hb)
        · rw [hbw2] at hab; exact G.loopless _ hab
        · have hb_info := mem_leafNeighborsEdge.mp hb1
          obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff b).mp hb_info.2.1
          exact hw1_ne_w2 ((huniq w₁ (G.symm hb_info.1)).trans (huniq w₂ (G.symm hab)).symm)
        · exact Bool.noConfusion ((hL2f b hb2).symm.trans hb)
    · have ha_info := mem_leafNeighborsEdge.mp ha1
      obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff a).mp ha_info.2.1
      have hbw1 : b = w₁ := (huniq b hab).trans (huniq w₁ (G.symm ha_info.1)).symm
      rw [hbw1] at hb; exact Bool.noConfusion ((hL1_ok a ha1 ha).symm.trans hb)
    · have ha_info := mem_leafNeighborsEdge.mp ha2
      obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff a).mp ha_info.2.1
      have hbw2 : b = w₂ := (huniq b hab).trans (huniq w₂ (G.symm ha_info.1)).symm
      rw [hbw2] at hb; exact Bool.noConfusion ((hL2_ok a ha2 ha).symm.trans hb)
  have card_pegs : ∀ (S : Fin n → Bool) (pegs : List (Fin n)), pegs.Nodup → (∀ p ∈ pegs, S p = true) →
      pegs.length ≤ card S := fun S pegs hnd hp => by
    calc pegs.length ≤ (List.finRange n).countP S := countP_ge_length_of_subset S pegs hnd hp
      _ = card S := rfl
  -- From `w₁`: `w₂ → r → w₁` then `y₁ → w₁ → r` leaves `L2 ++ [r] ++ L1'`
  let Sw₀ := initCfg (singleton w₁)
  have hSw0_w1 : Sw₀ w₁ = false := initCfg_eq_false (singleton_self w₁)
  have hSw0_r : Sw₀ r = true := initCfg_eq_true (singleton_ne hr_ne_w1)
  have hSw0_w2 : Sw₀ w₂ = true := initCfg_eq_true (singleton_ne hw1_ne_w2.symm)
  have hSw0_L1 : ∀ z ∈ L1, Sw₀ z = true := fun z hz =>
    initCfg_eq_true (singleton_ne (G.ne_of_adj (mem_leafNeighborsEdge.mp hz).1).symm)
  have hSw0_L2 : ∀ z ∈ L2, Sw₀ z = true := fun z hz =>
    initCfg_eq_true (singleton_ne (hL2_ne_w1 z hz))
  have hy1_ne_w2 : y₁ ≠ w₂ := hL1_ne_w2 y₁ hy1_mem
  let Sw₁ := moveCfg Sw₀ w₂ r w₁
  have hr_w1 : Reach G Sw₀ Sw₁ :=
    (Reach.refl Sw₀).move w₂ r w₁ (G.symm hrw2) hrw1 hSw0_w2 hSw0_r hSw0_w1
  have hSw1_y1 : Sw₁ y₁ = true := by
    dsimp [Sw₁]; rw [moveCfg_other Sw₀ hy1_ne_w2 hy1_info.2.2 (G.ne_of_adj hy1_info.1).symm, hSw0_L1 y₁ hy1_mem]
  have hSw1_w1 : Sw₁ w₁ = true := moveCfg_z Sw₀ hw1_ne_w2.symm hr_ne_w1
  have hSw1_r : Sw₁ r = false := moveCfg_y Sw₀ hr_ne_w2.symm
  let Sw₂ := moveCfg Sw₁ y₁ w₁ r
  have hr_w2 : Reach G Sw₀ Sw₂ :=
    hr_w1.move y₁ w₁ r (G.symm hy1_info.1) (G.symm hrw1) hSw1_y1 hSw1_w1 hSw1_r
  have hSw2_w1 : Sw₂ w₁ = false := moveCfg_y Sw₁ (G.ne_of_adj hy1_info.1).symm
  have hSw2_w2 : Sw₂ w₂ = false := by
    dsimp [Sw₂]; rw [moveCfg_other Sw₁ hy1_ne_w2.symm hw1_ne_w2.symm hr_ne_w2.symm]; exact moveCfg_x Sw₀ _ _ _
  have hSw2_r : Sw₂ r = true := moveCfg_z Sw₁ hy1_info.2.2 hr_ne_w1.symm
  have hSw2_indep : IsIndep G Sw₂ :=
    hpegs_indep Sw₂ (Or.inl ⟨hSw2_w1, hSw2_w2⟩) (fun _ _ _ => hSw2_w1) (fun _ _ _ => hSw2_w2)
  have hnd_w : (r :: (L1' ++ L2)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hnd_L1', nodup_leafNeighborsEdge G w₂ r,
      fun a ha b hb heq => hL1_disj_L2 a (by rw [hL1_eq]; exact List.mem_cons_of_mem _ ha) (heq ▸ hb)⟩⟩
    simp only [List.mem_append]; rintro (h | h); exact hr_not_L1' h; exact hr_not_L2 h
  have hFw1_ge : 1 + L1'.length + L2.length ≤ Fs1 G w₁ := by
    have hc := card_pegs Sw₂ (r :: (L1' ++ L2)) hnd_w (fun p hp => by
      simp only [List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | hp1 | hp2
      · exact hSw2_r
      · have hp_L1 : p ∈ L1 := by rw [hL1_eq]; exact List.mem_cons_of_mem _ hp1
        have hpy1 : p ≠ y₁ := fun h => hy1_not_L1' (h ▸ hp1)
        have hpw1 : p ≠ w₁ := (G.ne_of_adj (mem_leafNeighborsEdge.mp hp_L1).1).symm
        have hpr : p ≠ r := (mem_leafNeighborsEdge.mp hp_L1).2.2
        have hpw2 : p ≠ w₂ := hL1_ne_w2 p hp_L1
        dsimp [Sw₂, Sw₁]; rw [moveCfg_other _ hpy1 hpw1 hpr, moveCfg_other _ hpw2 hpr hpw1, hSw0_L1 p hp_L1]
      · have hp_info := mem_leafNeighborsEdge.mp hp2
        have hpy1 : p ≠ y₁ := fun h => hL1_disj_L2 y₁ hy1_mem (h ▸ hp2)
        have hpw1 : p ≠ w₁ := hL2_ne_w1 p hp2
        have hpr : p ≠ r := hp_info.2.2
        have hpw2 : p ≠ w₂ := (G.ne_of_adj hp_info.1).symm
        dsimp [Sw₂, Sw₁]; rw [moveCfg_other _ hpy1 hpw1 hpr, moveCfg_other _ hpw2 hpr hpw1, hSw0_L2 p hp2])
    have hle := le_Fs1_of_reach_indep hr_w2 hSw2_indep
    simp only [List.length_cons, List.length_append] at hc
    change _ ≤ Fs1 G w₁ at hle; omega
  have hL1_len : L1.length = 1 + L1'.length := by rw [hL1_eq]; simp; omega
  -- From `r`: split `s₂ = 1` (`L2 = [x₁]`) vs `2 ≤ s₂` (`L2 = x₁ :: x₂ :: L2'`)
  let Sr₀ := initCfg (singleton r)
  have hSr0_r : Sr₀ r = false := initCfg_eq_false (singleton_self r)
  have hSr0_w1 : Sr₀ w₁ = true := initCfg_eq_true (singleton_ne hr_ne_w1.symm)
  have hSr0_w2 : Sr₀ w₂ = true := initCfg_eq_true (singleton_ne hr_ne_w2.symm)
  have hSr0_L1 : ∀ z ∈ L1, Sr₀ z = true := fun z hz =>
    initCfg_eq_true (singleton_ne (mem_leafNeighborsEdge.mp hz).2.2)
  have hSr0_L2 : ∀ z ∈ L2, Sr₀ z = true := fun z hz =>
    initCfg_eq_true (singleton_ne (mem_leafNeighborsEdge.mp hz).2.2)
  have hL2_ne : L2 ≠ [] := by intro h; rw [h] at hs2_pos; simp at hs2_pos
  obtain ⟨x₁, L2_tail, hL2_eq⟩ := List.exists_cons_of_ne_nil hL2_ne
  have hx1_mem : x₁ ∈ L2 := by rw [hL2_eq]; exact List.mem_cons_self
  have hx1_info := mem_leafNeighborsEdge.mp hx1_mem
  have hx1_ne_w1 : x₁ ≠ w₁ := hL2_ne_w1 x₁ hx1_mem
  let Sr₁ := moveCfg Sr₀ x₁ w₂ r
  have hr_r1 : Reach G Sr₀ Sr₁ :=
    (Reach.refl Sr₀).move x₁ w₂ r (G.symm hx1_info.1) (G.symm hrw2) (hSr0_L2 x₁ hx1_mem) hSr0_w2 hSr0_r
  have hSr1_w1 : Sr₁ w₁ = true := by
    dsimp [Sr₁]; rw [moveCfg_other Sr₀ hx1_ne_w1.symm hw1_ne_w2 hr_ne_w1.symm, hSr0_w1]
  have hSr1_r : Sr₁ r = true := moveCfg_z Sr₀ hx1_info.2.2 hr_ne_w2.symm
  have hSr1_w2 : Sr₁ w₂ = false := moveCfg_y Sr₀ (G.ne_of_adj hx1_info.1).symm
  let Sr₂ := moveCfg Sr₁ w₁ r w₂
  have hr_r2 : Reach G Sr₀ Sr₂ :=
    hr_r1.move w₁ r w₂ (G.symm hrw1) hrw2 hSr1_w1 hSr1_r hSr1_w2
  have hSr2_w1 : Sr₂ w₁ = false := moveCfg_x Sr₁ _ _ _
  have hSr2_r : Sr₂ r = false := moveCfg_y Sr₁ hr_ne_w1.symm
  have hSr2_w2 : Sr₂ w₂ = true := moveCfg_z Sr₁ hw1_ne_w2 hr_ne_w2
  have hSr2_L1 : ∀ z ∈ L1, Sr₂ z = true := fun z hz => by
    have hz_info := mem_leafNeighborsEdge.mp hz
    have hzx1 : z ≠ x₁ := fun h => hL1_disj_L2 z hz (h ▸ hx1_mem)
    have hzw2 : z ≠ w₂ := hL1_ne_w2 z hz
    dsimp [Sr₂, Sr₁]; rw [moveCfg_other _ (G.ne_of_adj hz_info.1).symm hz_info.2.2 hzw2,
      moveCfg_other _ hzx1 hzw2 hz_info.2.2, hSr0_L1 z hz]
  by_cases hs2_1 : L2.length = 1
  · have hL2_tail_nil : L2_tail = [] := by
      have : L2.length = 1 + L2_tail.length := by rw [hL2_eq]; simp; omega
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hL2_sing : L2 = [x₁] := by rw [hL2_eq, hL2_tail_nil]
    have hSr2_x1 : Sr₂ x₁ = false := by
      dsimp [Sr₂]; rw [moveCfg_other Sr₁ hx1_ne_w1 hx1_info.2.2 (G.ne_of_adj hx1_info.1).symm]; exact moveCfg_x Sr₀ _ _ _
    have hSr2_indep : IsIndep G Sr₂ :=
      hpegs_indep Sr₂ (Or.inr ⟨hSr2_w1, hSr2_r, fun b hb => by rw [hL2_sing] at hb; rw [List.mem_singleton.mp hb]; exact hSr2_x1⟩)
        (fun _ _ _ => hSr2_w1) (fun b hb hbt => by rw [hL2_sing] at hb; rw [List.mem_singleton.mp hb, hSr2_x1] at hbt; exact Bool.noConfusion hbt)
    have hw2_not_L1 : w₂ ∉ L1 := fun h => hL1_ne_w2 w₂ h rfl
    have hc := card_pegs Sr₂ (w₂ :: L1) (List.nodup_cons.mpr ⟨hw2_not_L1, nodup_leafNeighborsEdge G w₁ r⟩) (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp1
      · exact hSr2_w2
      · exact hSr2_L1 p hp1)
    have hle := le_Fs1_of_reach_indep hr_r2 hSr2_indep
    simp only [List.length_cons] at hc
    change _ ≤ Fs1 G r at hle
    dsimp only [L1, L2] at hFw1_ge hL1_len hle halpha_le hs2_1 hc ⊢
    omega
  · have hs2_2 : 2 ≤ L2.length := by omega
    obtain ⟨x₁', x₂, L2', hL2_eq'⟩ := exists_two_of_len_ge_two hs2_2
    have hx1'_mem : x₁' ∈ L2 := by rw [hL2_eq']; exact List.mem_cons_self
    have hx2_mem : x₂ ∈ L2 := by rw [hL2_eq']; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hx1'_info := mem_leafNeighborsEdge.mp hx1'_mem
    have hx2_info := mem_leafNeighborsEdge.mp hx2_mem
    have hx1'_ne_w1 : x₁' ≠ w₁ := hL2_ne_w1 x₁' hx1'_mem
    have hx2_ne_w1 : x₂ ≠ w₁ := hL2_ne_w1 x₂ hx2_mem
    have hnd_L2' : (x₁' :: x₂ :: L2').Nodup := by rw [← hL2_eq']; exact nodup_leafNeighborsEdge G w₂ r
    have hx1'_ne_x2 : x₁' ≠ x₂ := fun h => (List.nodup_cons.mp hnd_L2').1 (h ▸ List.mem_cons_self)
    have hx1'_not_L2'' : x₁' ∉ L2' := fun h => (List.nodup_cons.mp hnd_L2').1 (List.mem_cons_of_mem _ h)
    have hx2_not_L2'' : x₂ ∉ L2' := (List.nodup_cons.mp (List.nodup_cons.mp hnd_L2').2).1
    have hnd_L2'' : L2'.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_L2').2).2
    let Sa₁ := moveCfg Sr₀ x₁' w₂ r
    have hra1 : Reach G Sr₀ Sa₁ :=
      (Reach.refl Sr₀).move x₁' w₂ r (G.symm hx1'_info.1) (G.symm hrw2) (hSr0_L2 x₁' hx1'_mem) hSr0_w2 hSr0_r
    have hSa1_w1 : Sa₁ w₁ = true := by
      dsimp [Sa₁]; rw [moveCfg_other Sr₀ hx1'_ne_w1.symm hw1_ne_w2 hr_ne_w1.symm, hSr0_w1]
    have hSa1_r : Sa₁ r = true := moveCfg_z Sr₀ hx1'_info.2.2 hr_ne_w2.symm
    have hSa1_w2 : Sa₁ w₂ = false := moveCfg_y Sr₀ (G.ne_of_adj hx1'_info.1).symm
    let Sa₂ := moveCfg Sa₁ w₁ r w₂
    have hra2 : Reach G Sr₀ Sa₂ :=
      hra1.move w₁ r w₂ (G.symm hrw1) hrw2 hSa1_w1 hSa1_r hSa1_w2
    have hSa2_x2 : Sa₂ x₂ = true := by
      dsimp [Sa₂, Sa₁]; rw [moveCfg_other _ hx2_ne_w1 hx2_info.2.2 (G.ne_of_adj hx2_info.1).symm,
        moveCfg_other _ hx1'_ne_x2.symm (G.ne_of_adj hx2_info.1).symm hx2_info.2.2, hSr0_L2 x₂ hx2_mem]
    have hSa2_w2 : Sa₂ w₂ = true := moveCfg_z Sa₁ hw1_ne_w2 hr_ne_w2
    have hSa2_r : Sa₂ r = false := moveCfg_y Sa₁ hr_ne_w1.symm
    let Sa₃ := moveCfg Sa₂ x₂ w₂ r
    have hra3 : Reach G Sr₀ Sa₃ :=
      hra2.move x₂ w₂ r (G.symm hx2_info.1) (G.symm hrw2) hSa2_x2 hSa2_w2 hSa2_r
    have hSa3_w1 : Sa₃ w₁ = false := by
      dsimp [Sa₃]; rw [moveCfg_other Sa₂ hx2_ne_w1.symm hw1_ne_w2 hr_ne_w1.symm]; exact moveCfg_x Sa₁ _ _ _
    have hSa3_w2 : Sa₃ w₂ = false := moveCfg_y Sa₂ (G.ne_of_adj hx2_info.1).symm
    have hSa3_r : Sa₃ r = true := moveCfg_z Sa₂ hx2_info.2.2 hr_ne_w2.symm
    have hSa3_indep : IsIndep G Sa₃ :=
      hpegs_indep Sa₃ (Or.inl ⟨hSa3_w1, hSa3_w2⟩) (fun _ _ _ => hSa3_w1) (fun _ _ _ => hSa3_w2)
    have hr_not_L1 : r ∉ L1 := fun h => (mem_leafNeighborsEdge.mp h).2.2 rfl
    have hnd_r : (r :: (L1 ++ L2')).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨nodup_leafNeighborsEdge G w₁ r, hnd_L2'', fun a ha b hb heq => ?_⟩⟩
      · simp only [List.mem_append]; rintro (h | h); exact hr_not_L1 h; exact hr_not_L2 (by rw [hL2_eq']; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      · exact hL1_disj_L2 a ha (by rw [hL2_eq']; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (heq ▸ hb)))
    have hc := card_pegs Sa₃ (r :: (L1 ++ L2')) hnd_r (fun p hp => by
      simp only [List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | hp1 | hp2
      · exact hSa3_r
      · have hp_info := mem_leafNeighborsEdge.mp hp1
        have hpx2 : p ≠ x₂ := fun h => hL1_disj_L2 p hp1 (h ▸ hx2_mem)
        have hpx1' : p ≠ x₁' := fun h => hL1_disj_L2 p hp1 (h ▸ hx1'_mem)
        have hpw2 : p ≠ w₂ := hL1_ne_w2 p hp1
        dsimp [Sa₃, Sa₂, Sa₁]
        rw [moveCfg_other _ hpx2 hpw2 hp_info.2.2,
          moveCfg_other _ (G.ne_of_adj hp_info.1).symm hp_info.2.2 hpw2,
          moveCfg_other _ hpx1' hpw2 hp_info.2.2, hSr0_L1 p hp1]
      · have hp_L2 : p ∈ L2 := by rw [hL2_eq']; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp2)
        have hp_info := mem_leafNeighborsEdge.mp hp_L2
        have hpx2 : p ≠ x₂ := fun h => hx2_not_L2'' (h ▸ hp2)
        have hpx1' : p ≠ x₁' := fun h => hx1'_not_L2'' (h ▸ hp2)
        have hpw2 : p ≠ w₂ := (G.ne_of_adj hp_info.1).symm
        have hpw1 : p ≠ w₁ := hL2_ne_w1 p hp_L2
        dsimp [Sa₃, Sa₂, Sa₁]
        rw [moveCfg_other _ hpx2 hpw2 hp_info.2.2,
          moveCfg_other _ hpw1 hp_info.2.2 hpw2,
          moveCfg_other _ hpx1' hpw2 hp_info.2.2, hSr0_L2 p hp_L2])
    have hL2_len : L2.length = 2 + L2'.length := by rw [hL2_eq']; simp; omega
    have hle := le_Fs1_of_reach_indep hra3 hSa3_indep
    simp only [List.length_cons, List.length_append] at hc
    change _ ≤ Fs1 G r at hle
    dsimp only [L1, L2] at hFw1_ge hL1_len hL2_len hle halpha_le hs2_2 hc ⊢
    omega

/-- Part 4 `(P₂)`: for `n ≥ 4`, every vertex `r` has a neighbor `w` with `Fs1 G r + Fs1 G w ≥ alpha G + 1`. -/
private theorem prove_P2 {n : Nat} (hn : 4 ≤ n) {G : SimpleGraph n} (hT : IsTree G)
    (ih : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H) :
    ∀ r : Fin n, ∃ w : Fin n, G.adj r w ∧ Fs1 G r + Fs1 G w ≥ alpha G + 1 := by
  intro r
  by_cases hls0 : (leafNeighbors G r).length = 0
  · have hls_nil : leafNeighbors G r = [] := List.eq_nil_of_length_eq_zero hls0
    by_cases hdeg_r1 : G.deg r = 1
    · obtain ⟨w, hrw, _⟩ := (G.deg_eq_one_iff r).mp hdeg_r1
      have h := prove_P1_leaf_edge hn hT ih (G.symm hrw) hdeg_r1
      exact ⟨w, hrw, by omega⟩
    · have hdeg_r2 : 2 ≤ G.deg r := by have := deg_pos_of_connected hT.connected (by omega) r; omega
      have hCr2 : 2 ≤ (nontrivNeighbors G r).length := by
        have hpart := length_neighbors_eq_leaf_add_nontriv (G := G) r
        omega
      by_cases hCr_odd : (nontrivNeighbors G r).length % 2 = 1
      · -- `t_r ≥ 3` odd: any `w ∈ Cr` has `t_r' = t_r - 1 ≥ 2` even, `s_r' = 0`
        have hCr_ne : nontrivNeighbors G r ≠ [] := by intro h; rw [h] at hCr2; simp at hCr2
        obtain ⟨w, _, hw_eq⟩ := List.exists_cons_of_ne_nil hCr_ne
        have hw_mem : w ∈ nontrivNeighbors G r := hw_eq ▸ List.mem_cons_self
        have hw_info := mem_nontrivNeighbors.mp hw_mem
        have htr' : (nontrivNeighborsEdge G r w).length + 1 = (nontrivNeighbors G r).length := by
          have hiff : ∀ c, c ∈ nontrivNeighbors G r ↔ c ∈ w :: nontrivNeighborsEdge G r w := fun c => by
            simp only [List.mem_cons, mem_nontrivNeighbors, mem_nontrivNeighborsEdge]
            exact ⟨fun hc => if h : c = w then Or.inl h else Or.inr ⟨hc.1, hc.2, h⟩,
              fun hc => by rcases hc with rfl | ⟨h1, h2, _⟩; exact hw_info; exact ⟨h1, h2⟩⟩
          have hw_not : w ∉ nontrivNeighborsEdge G r w := fun h => (mem_nontrivNeighborsEdge.mp h).2.2 rfl
          have h1 := nodup_length_eq_of_iff (nodup_nontrivNeighbors G r)
            (List.nodup_cons.mpr ⟨hw_not, nodup_nontrivNeighborsEdge G r w⟩) hiff
          simp only [List.length_cons] at h1; omega
        have htr'_even : (nontrivNeighborsEdge G r w).length % 2 = 0 := by omega
        have htr'_2 : 2 ≤ (nontrivNeighborsEdge G r w).length := by omega
        by_cases htw_even : (nontrivNeighborsEdge G w r).length % 2 = 0
        · have h := prove_P1_even_even hT ih (G.symm hw_info.1) hw_info.2 hdeg_r2 htw_even htr'_even htr'_2
          exact ⟨w, hw_info.1, by omega⟩
        · have htw_odd : (nontrivNeighborsEdge G w r).length % 2 = 1 := by omega
          have h := (prove_P1_even_odd hn hT ih hw_info.1 hdeg_r2 hw_info.2 htr'_even htw_odd).2 (Or.inl (by omega))
          exact ⟨w, hw_info.1, h⟩
      · -- `t_r ≥ 2` even: `t_r' = t_r - 1` odd, `s_r' = 0`
        have hCr_even : (nontrivNeighbors G r).length % 2 = 0 := by omega
        obtain ⟨w₁, w₂, restR, hCr_eq⟩ := exists_two_of_len_ge_two hCr2
        have hw1_mem : w₁ ∈ nontrivNeighbors G r := hCr_eq ▸ List.mem_cons_self
        have hw2_mem : w₂ ∈ nontrivNeighbors G r := hCr_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self
        have hw1_info := mem_nontrivNeighbors.mp hw1_mem
        have hw2_info := mem_nontrivNeighbors.mp hw2_mem
        have htr'_eq : ∀ w ∈ nontrivNeighbors G r,
            (nontrivNeighborsEdge G r w).length + 1 = (nontrivNeighbors G r).length := fun w hw => by
          have hw_info := mem_nontrivNeighbors.mp hw
          have hiff : ∀ c, c ∈ nontrivNeighbors G r ↔ c ∈ w :: nontrivNeighborsEdge G r w := fun c => by
            simp only [List.mem_cons, mem_nontrivNeighbors, mem_nontrivNeighborsEdge]
            exact ⟨fun hc => if h : c = w then Or.inl h else Or.inr ⟨hc.1, hc.2, h⟩,
              fun hc => by rcases hc with rfl | ⟨h1, h2, _⟩; exact hw_info; exact ⟨h1, h2⟩⟩
          have hw_not : w ∉ nontrivNeighborsEdge G r w := fun h => (mem_nontrivNeighborsEdge.mp h).2.2 rfl
          have h1 := nodup_length_eq_of_iff (nodup_nontrivNeighbors G r)
            (List.nodup_cons.mpr ⟨hw_not, nodup_nontrivNeighborsEdge G r w⟩) hiff
          simp only [List.length_cons] at h1; omega
        have htr1 := htr'_eq w₁ hw1_mem
        have htr2 := htr'_eq w₂ hw2_mem
        by_cases hCr4 : 4 ≤ (nontrivNeighbors G r).length
        · by_cases htw1_odd : (nontrivNeighborsEdge G w₁ r).length % 2 = 1
          · have h := prove_P1_odd_odd hT ih hw1_info.1 hdeg_r2 hw1_info.2 (by omega) htw1_odd
            exact ⟨w₁, hw1_info.1, by omega⟩
          · have htw1_even : (nontrivNeighborsEdge G w₁ r).length % 2 = 0 := by omega
            have h := (prove_P1_even_odd hn hT ih (G.symm hw1_info.1) hw1_info.2 hdeg_r2 htw1_even (by omega)).2
              (Or.inr (Or.inr (by omega)))
            exact ⟨w₁, hw1_info.1, by omega⟩
        · -- `t_r = 2` (`Cr = [w₁, w₂]`)
          have hCr_len2 : (nontrivNeighbors G r).length = 2 := by omega
          have hrestR_nil : restR = [] := by
            have : (nontrivNeighbors G r).length = restR.length + 2 := by rw [hCr_eq]; simp
            exact List.eq_nil_of_length_eq_zero (by omega)
          have hCr_pair : nontrivNeighbors G r = [w₁, w₂] := by rw [hCr_eq, hrestR_nil]
          by_cases htw1_odd : (nontrivNeighborsEdge G w₁ r).length % 2 = 1
          · have h := prove_P1_odd_odd hT ih hw1_info.1 hdeg_r2 hw1_info.2 (by omega) htw1_odd
            exact ⟨w₁, hw1_info.1, by omega⟩
          · by_cases htw1_pos : 1 ≤ (nontrivNeighborsEdge G w₁ r).length
            · have htw1_even : (nontrivNeighborsEdge G w₁ r).length % 2 = 0 := by omega
              have h := (prove_P1_even_odd hn hT ih (G.symm hw1_info.1) hw1_info.2 hdeg_r2 htw1_even (by omega)).2 (Or.inl htw1_pos)
              exact ⟨w₁, hw1_info.1, by omega⟩
            · have hW1_nil : nontrivNeighborsEdge G w₁ r = [] := List.eq_nil_of_length_eq_zero (by omega)
              by_cases htw2_odd : (nontrivNeighborsEdge G w₂ r).length % 2 = 1
              · have h := prove_P1_odd_odd hT ih hw2_info.1 hdeg_r2 hw2_info.2 (by omega) htw2_odd
                exact ⟨w₂, hw2_info.1, by omega⟩
              · by_cases htw2_pos : 1 ≤ (nontrivNeighborsEdge G w₂ r).length
                · have htw2_even : (nontrivNeighborsEdge G w₂ r).length % 2 = 0 := by omega
                  have h := (prove_P1_even_odd hn hT ih (G.symm hw2_info.1) hw2_info.2 hdeg_r2 htw2_even (by omega)).2 (Or.inl htw2_pos)
                  exact ⟨w₂, hw2_info.1, by omega⟩
                · have hW2_nil : nontrivNeighborsEdge G w₂ r = [] := List.eq_nil_of_length_eq_zero (by omega)
                  exact ⟨w₁, hw1_info.1, prove_P2_double_star_hub hT hls_nil hCr_pair hW1_nil hW2_nil⟩
  · -- `1 ≤ (leafNeighbors G r).length`: pick a leaf neighbor `w`
    have hls_pos : 1 ≤ (leafNeighbors G r).length := by omega
    have hls_ne : leafNeighbors G r ≠ [] := by intro h; rw [h] at hls_pos; simp at hls_pos
    obtain ⟨w, _, hw_eq⟩ := List.exists_cons_of_ne_nil hls_ne
    have hw_info := mem_leafNeighbors.mp (hw_eq ▸ List.mem_cons_self)
    have h := prove_P1_leaf_edge hn hT ih hw_info.1 hw_info.2
    exact ⟨w, hw_info.1, h⟩

/-! ## Simultaneous Strong Induction & Public Theorems (`Trees.*`) -/

private theorem strong_induction_trees :
    ∀ n (G : SimpleGraph n), 2 ≤ n → IsTree G → AllFiveClaims G := by
  intro n
  refine Nat.strongRecOn n (fun n ih G hn hT => ?_)
  by_cases hn2 : n = 2
  · subst hn2; exact base_n2 G hT
  · by_cases hn3 : n = 3
    · subst hn3; exact base_n3 G hT
    · have hn4 : 4 ≤ n := by omega
      have ih' : ∀ m, 2 ≤ m → m < n → ∀ H : SimpleGraph m, IsTree H → AllFiveClaims H :=
        fun m hm1 hm2 H hHT => ih m hm2 H hm1 hHT
      exact
        { P1 := prove_P1 hn4 hT ih'
          P2 := prove_P2 hn4 hT ih'
          P3 := prove_P3 hn4 hT ih'
          D2 := prove_D2 hn4 hT ih'
          D3 := prove_D3 hn4 hT ih' }

namespace Trees

/-- Bundle of the five simultaneous inductive claims on trees. -/
def AllFive {n : Nat} (G : SimpleGraph n) : Prop :=
  AllFiveClaims G

/-- Main theorem: all five claims hold simultaneously for every tree on `n ≥ 2` vertices. -/
theorem main_induction :
    ∀ n (G : SimpleGraph n), 2 ≤ n → IsTree G → AllFiveClaims G :=
  strong_induction_trees

/-- Edge-sum conjecture `(P₁)`: for every tree on `n ≥ 2` vertices and edge `uv`,
    `Fs(T, u) + Fs(T, v) ≥ α(T)`. -/
theorem edge_sum_conj {n : Nat} (G : SimpleGraph n) (hn : 2 ≤ n) (hT : IsTree G)
    (u v : Fin n) (huv : G.adj u v) : Fs1 G u + Fs1 G v ≥ alpha G :=
  (main_induction n G hn hT).P1 u v huv

/-- Strengthened neighbor property `(P₂)`: every vertex `r` has a neighbor `w`
    with `Fs(T, r) + Fs(T, w) ≥ α(T) + 1`. -/
theorem neighbor_strengthened {n : Nat} (G : SimpleGraph n) (hn : 2 ≤ n) (hT : IsTree G)
    (r : Fin n) : ∃ w, G.adj r w ∧ Fs1 G r + Fs1 G w ≥ alpha G + 1 :=
  (main_induction n G hn hT).P2 r

/-- Strict global maximum bound: for every tree on `n ≥ 2` vertices,
    `2 * FsMax G ≥ α(T) + 1`. -/
theorem all_trees_strict_bound {n : Nat} (G : SimpleGraph n) (hn : 2 ≤ n) (hT : IsTree G) :
    2 * FsMax G ≥ alpha G + 1 := by
  let r0 : Fin n := ⟨0, by omega⟩
  obtain ⟨w, _, hw⟩ := neighbor_strengthened G hn hT r0
  have hr_le : Fs1 G r0 ≤ FsMax G := Fs1_le_FsMax G r0
  have hw_le : Fs1 G w ≤ FsMax G := Fs1_le_FsMax G w
  omega

/-- Corollary `(L1)`: if `α(T) = α(T - r) + 1`, then `2 * Fs(T, r) ≥ α(T)`. -/
theorem corollary_L1 {n : Nat} (G : SimpleGraph n) (hn : 2 ≤ n) (hT : IsTree G)
    (r : Fin n) (halpha : alpha G = alpha (induceGraph G (fun v => decide (v ≠ r))) + 1) :
    2 * Fs1 G r ≥ alpha G := by
  have hsr0 : (leafNeighbors G r).length = 0 := by
    cases hl : leafNeighbors G r with
    | nil => rfl
    | cons l _ =>
      exfalso
      have hl_info := mem_leafNeighbors.mp (hl ▸ List.mem_cons_self)
      have hrl : G.adj r l := hl_info.1
      have hl_deg1 : G.deg l = 1 := hl_info.2
      have hrl_ne : r ≠ l := G.ne_of_adj hrl
      obtain ⟨I, hI, hI_card⟩ := exists_indep_of_alpha G
      let e := induceEmb G (fun v => decide (v ≠ r))
      have hpull_le : ∀ S : Fin n → Bool, IsIndep G S → S r = false → card S ≤ alpha (induceGraph G (fun v => decide (v ≠ r))) := by
        intro S hS hSr
        have hS_sub : ∀ x, S x = true → e.inSet x = true := fun x hx => by
          rw [induceEmb_inSet]; exact decide_eq_true (fun h => by rw [h, hSr] at hx; exact Bool.noConfusion hx)
        have hcard_pull : card (e.pull S) = card S := by
          rw [e.card_pull_eq]; apply countP_congr; intro x _
          cases hSx : S x
          · simp
          · simp [hS_sub x hSx]
        rw [← hcard_pull]; exact le_alpha_of_indep (e.isIndep_pull hS)
      have hIr : I r = true := by
        cases hr : I r
        · exfalso; have := hpull_le I hI hr; omega
        · rfl
      have hIl : I l = false := by
        cases h : I l
        · rfl
        · exfalso; exact hI r l hrl ⟨hIr, h⟩
      let I' : Fin n → Bool := fun x => if x = r then false else if x = l then true else I x
      have hI'_indep : IsIndep G I' := by
        intro x y hxy ⟨hx, hy⟩
        by_cases hxr : x = r
        · simp [I', hxr] at hx
        · by_cases hyr : y = r
          · simp [I', hyr] at hy
          · by_cases hxl : x = l
            · rw [hxl] at hxy
              obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff l).mp hl_deg1
              exact hyr ((huniq y hxy).trans (huniq r (G.symm hrl)).symm)
            · by_cases hyl : y = l
              · rw [hyl] at hxy
                obtain ⟨_, _, huniq⟩ := (G.deg_eq_one_iff l).mp hl_deg1
                exact hxr ((huniq x (G.symm hxy)).trans (huniq r (G.symm hrl)).symm)
              · simp [I', hxr, hxl] at hx; simp [I', hyr, hyl] at hy
                exact hI x y hxy ⟨hx, hy⟩
      have hI'_card : card I' = card I := by
        have hsp1I := card_split (fun x => decide (x = r)) I
        have hsp1I' := card_split (fun x => decide (x = r)) I'
        have hsp2I := countP_split (fun x => decide (x = l)) (fun x => !decide (x = r) && I x) (List.finRange n)
        have hsp2I' := countP_split (fun x => decide (x = l)) (fun x => !decide (x = r) && I' x) (List.finRange n)
        have hrI : (List.finRange n).countP (fun x => decide (x = r) && I x) = 1 := by
          rw [← countP_singleton_eq_one r]; exact countP_congr (fun x _ => by by_cases h : x = r <;> simp [h, hIr])
        have hrI' : (List.finRange n).countP (fun x => decide (x = r) && I' x) = 0 := by
          rw [countP_eq_zero_iff]; intro x _; by_cases h : x = r <;> simp [I', h]
        have hlI : (List.finRange n).countP (fun x => decide (x = l) && (!decide (x = r) && I x)) = 0 := by
          rw [countP_eq_zero_iff]; intro x _; by_cases h : x = l <;> simp [h, hIl]
        have hlI' : (List.finRange n).countP (fun x => decide (x = l) && (!decide (x = r) && I' x)) = 1 := by
          rw [← countP_singleton_eq_one l]; exact countP_congr (fun x _ => by
            by_cases h : x = l
            · subst h; simp [I', hrl_ne.symm]
            · simp [h])
        have hrest : (List.finRange n).countP (fun x => !decide (x = l) && (!decide (x = r) && I' x)) =
            (List.finRange n).countP (fun x => !decide (x = l) && (!decide (x = r) && I x)) := by
          apply countP_congr; intro x _
          by_cases hxl : x = l <;> by_cases hxr : x = r <;> simp [I', hxl, hxr]
        omega
      have hI'r : I' r = false := by simp [I']
      have := hpull_le I' hI'_indep hI'r
      omega
  by_cases hn2 : n = 2
  · subst hn2
    have hdeg := deg_pos_of_connected hT.connected (by omega) r
    obtain ⟨w, hrw⟩ := G.exists_adj_of_deg_pos hdeg
    have hw_ne : w ≠ r := (G.ne_of_adj hrw).symm
    have hw_deg1 : G.deg w = 1 := (G.deg_eq_one_iff w).mpr ⟨r, G.symm hrw, fun y hwy => by
      have hyw : y ≠ w := (G.ne_of_adj hwy).symm
      omega⟩
    have hm : w ∈ leafNeighbors G r := mem_leafNeighbors.mpr ⟨hrw, hw_deg1⟩
    have : (leafNeighbors G r).length ≥ 1 := List.length_pos_of_mem hm
    omega
  · by_cases hn3 : n = 3
    · subst hn3
      have hP3 := (main_induction 3 G (by omega) hT).P3 r
      have halpha2 : alpha G = 2 := by
        obtain ⟨a, ha_deg⟩ := hT.exists_leaf (by omega)
        obtain ⟨b, hab, ha_uniq⟩ := (G.deg_eq_one_iff a).mp ha_deg
        have hab_ne : a ≠ b := G.ne_of_adj hab
        have hex_c : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
          by_cases h0 : (0 : Fin 3) ≠ a ∧ (0 : Fin 3) ≠ b
          · exact ⟨0, h0⟩
          · by_cases h1 : (1 : Fin 3) ≠ a ∧ (1 : Fin 3) ≠ b
            · exact ⟨1, h1⟩
            · refine ⟨2, ?_, ?_⟩ <;> omega
        obtain ⟨c, hca, hcb⟩ := hex_c
        have hnac : ¬ G.adj a c := fun h => hcb (ha_uniq c h)
        have hge2 : 2 ≤ alpha G := by
          let I2 : Fin 3 → Bool := pair a c
          have hI2 : IsIndep G I2 := fun x y hxy ⟨hx, hy⟩ => by
            simp only [I2, pair, decide_eq_true_eq] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact G.loopless _ hxy
            · exact hnac hxy
            · exact hnac (G.symm hxy)
            · exact G.loopless _ hxy
          have hc2 : card I2 = 2 := by
            have hsp := card_split (fun x => decide (x = a)) I2
            have h1 : (List.finRange 3).countP (fun x => decide (x = a) && I2 x) = 1 := by
              rw [← countP_singleton_eq_one a]; exact countP_congr (fun x _ => by by_cases h : x = a <;> simp [I2, pair, h])
            have h2 : (List.finRange 3).countP (fun x => !decide (x = a) && I2 x) = 1 := by
              rw [← countP_singleton_eq_one c]; exact countP_congr (fun x _ => by by_cases h : x = c <;> simp [I2, pair, h, hca])
            omega
          rw [← hc2]; exact le_alpha_of_indep hI2
        have hle2 : alpha G ≤ 2 := by
          refine alpha_le_of_forall (fun I hI => ?_)
          have hsp := card_split (fun x => decide (x = a)) I
          have hsp2 := countP_split (fun x => decide (x = b)) (fun x => !decide (x = a) && I x) (List.finRange 3)
          have h1 : (List.finRange 3).countP (fun x => decide (x = a) && I x) ≤ if I a then 1 else 0 := by
            by_cases ha : I a = true
            · simp only [ha, ↓reduceIte]; rw [← countP_singleton_eq_one a]
              exact countP_mono (fun x _ hx => by simp only [Bool.and_eq_true, decide_eq_true_eq] at hx; simp [hx.1])
            · simp only [ha, Bool.false_eq_true, ↓reduceIte]
              exact Nat.le_of_eq (countP_eq_zero_iff.mpr (fun x _ => by by_cases h : x = a <;> simp [h, ha]))
          have h2 : (List.finRange 3).countP (fun x => decide (x = b) && (!decide (x = a) && I x)) ≤ if I b then 1 else 0 := by
            by_cases hb : I b = true
            · simp only [hb, ↓reduceIte]; rw [← countP_singleton_eq_one b]
              exact countP_mono (fun x _ hx => by simp only [Bool.and_eq_true, decide_eq_true_eq] at hx; simp [hx.1])
            · simp only [hb, Bool.false_eq_true, ↓reduceIte]
              exact Nat.le_of_eq (countP_eq_zero_iff.mpr (fun x _ => by by_cases h : x = b <;> simp [h, hb]))
          have h3 : (List.finRange 3).countP (fun x => !decide (x = b) && (!decide (x = a) && I x)) ≤ 1 := by
            rw [← countP_singleton_eq_one c]
            exact countP_mono (fun x _ hx => by
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hx
              have : x = c := Fin.ext (by omega)
              simp [this])
          by_cases ha : I a = true <;> by_cases hb : I b = true
          · exfalso; exact hI a b hab ⟨ha, hb⟩
          · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at h1 h2; omega
          · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at h1 h2; omega
          · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at h1 h2; omega
        omega
      omega
    · have hn4 : 4 ≤ n := by omega
      exact prove_P3_no_leaf hn4 hT (fun m hm1 hm2 H hHT => main_induction m H hm1 hHT) hsr0

end Trees

#print axioms Trees.main_induction
#print axioms Trees.all_trees_strict_bound
#print axioms Trees.corollary_L1

end Problem13
