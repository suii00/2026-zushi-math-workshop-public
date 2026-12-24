/-
Graph.lean: Standalone Lean 4.36 formalization of finite simple graphs,
Fool's Solitaire, independence number `alpha`, Fool's Solitaire numbers `Fs`,
walks/connectivity, induced subgraph embeddings, and disjoint-component union.
Zero sorry, zero native_decide, standard axioms only.
-/

namespace Problem13

/-- A finite simple graph on `Fin n` with decidable adjacency. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ {u v : Fin n}, adj u v → adj v u
  loopless : ∀ v : Fin n, ¬ adj v v
  decAdj : DecidableRel adj

instance {n : Nat} (G : SimpleGraph n) : DecidableRel G.adj := G.decAdj

namespace SimpleGraph

theorem adj_comm {n : Nat} (G : SimpleGraph n) {u v : Fin n} :
    G.adj u v ↔ G.adj v u :=
  ⟨G.symm, G.symm⟩

theorem ne_of_adj {n : Nat} (G : SimpleGraph n) {u v : Fin n} (h : G.adj u v) :
    u ≠ v := by
  intro heq
  subst heq
  exact G.loopless u h

/-- Degree of vertex `v` in `G`. -/
def deg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  (List.finRange n).countP (fun w => decide (G.adj v w))

/-- List of neighbors of `v` in `G`. -/
def neighbors {n : Nat} (G : SimpleGraph n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun w => decide (G.adj v w))

theorem mem_neighbors {n : Nat} (G : SimpleGraph n) {v w : Fin n} :
    w ∈ G.neighbors v ↔ G.adj v w := by
  simp [neighbors, List.mem_filter, List.mem_finRange]

theorem nodup_neighbors {n : Nat} (G : SimpleGraph n) (v : Fin n) :
    (G.neighbors v).Nodup :=
  (List.nodup_finRange n).filter _

theorem deg_eq_neighbors_length {n : Nat} (G : SimpleGraph n) (v : Fin n) :
    G.deg v = (G.neighbors v).length := by
  simp [deg, neighbors, List.countP_eq_length_filter]

theorem exists_adj_of_deg_pos {n : Nat} {G : SimpleGraph n} {v : Fin n}
    (h : 0 < G.deg v) : ∃ w, G.adj v w := by
  rw [deg_eq_neighbors_length] at h
  cases hnb : G.neighbors v with
  | nil => rw [hnb] at h; exact absurd h (Nat.lt_irrefl 0)
  | cons w _ =>
    refine ⟨w, (G.mem_neighbors).mp ?_⟩
    rw [hnb]
    exact List.mem_cons_self

theorem exists_adj_ne_of_two_le_deg {n : Nat} {G : SimpleGraph n} {v r : Fin n}
    (h : 2 ≤ G.deg v) : ∃ w, G.adj v w ∧ w ≠ r := by
  rw [deg_eq_neighbors_length] at h
  have hnd : (G.neighbors v).Nodup := G.nodup_neighbors v
  cases hnb : G.neighbors v with
  | nil => rw [hnb] at h; simp at h
  | cons w₁ rest =>
    cases rest with
    | nil => rw [hnb] at h; simp at h
    | cons w₂ _ =>
      rw [hnb] at hnd
      have hne12 : w₁ ≠ w₂ := by
        intro heq
        subst heq
        exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
      have hm1 : G.adj v w₁ := (G.mem_neighbors).mp (by rw [hnb]; exact List.mem_cons_self)
      have hm2 : G.adj v w₂ := (G.mem_neighbors).mp (by rw [hnb]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      by_cases h1 : w₁ = r
      · exact ⟨w₂, hm2, fun h2 => hne12 (h1.trans h2.symm)⟩
      · exact ⟨w₁, hm1, h1⟩

theorem deg_eq_one_iff {n : Nat} (G : SimpleGraph n) (v : Fin n) :
    G.deg v = 1 ↔ ∃ w, G.adj v w ∧ ∀ y, G.adj v y → y = w := by
  rw [deg_eq_neighbors_length]
  have hnd := G.nodup_neighbors v
  constructor
  · intro hlen
    cases hnb : G.neighbors v with
    | nil => rw [hnb] at hlen; simp at hlen
    | cons w rest =>
      cases rest with
      | nil =>
        refine ⟨w, (G.mem_neighbors).mp (by rw [hnb]; exact List.mem_cons_self), ?_⟩
        intro y hy
        have hym := (G.mem_neighbors).mpr hy
        rw [hnb] at hym
        exact (List.mem_singleton.mp hym)
      | cons _ _ => rw [hnb] at hlen; simp at hlen
  · rintro ⟨w, hw, huniq⟩
    have hmem : w ∈ G.neighbors v := (G.mem_neighbors).mpr hw
    have hsub : ∀ y ∈ G.neighbors v, y = w := fun y hy => huniq y ((G.mem_neighbors).mp hy)
    cases hnb : G.neighbors v with
    | nil => rw [hnb] at hmem; simp at hmem
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons b _ =>
        rw [hnb] at hnd hsub
        have ha : a = w := hsub a List.mem_cons_self
        have hb : b = w := hsub b (List.mem_cons_of_mem _ List.mem_cons_self)
        have hne : a ≠ b := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self)
        exact absurd (ha.trans hb.symm) hne

end SimpleGraph

/-! ## Configurations and Cardinality -/

/-- Number of `true` entries (pegs) in a Boolean configuration on `Fin n`. -/
def card {n : Nat} (S : Fin n → Bool) : Nat :=
  (List.finRange n).countP S

theorem card_eq_filter_length {n : Nat} (S : Fin n → Bool) :
    card S = ((List.finRange n).filter S).length := by
  simp [card, List.countP_eq_length_filter]

theorem countP_le_length {α : Type} (p : α → Bool) (l : List α) :
    l.countP p ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem card_le {n : Nat} (S : Fin n → Bool) : card S ≤ n := by
  have h := countP_le_length S (List.finRange n)
  rw [List.length_finRange] at h
  exact h

theorem countP_congr {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons]
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [ha, ht]

theorem card_congr {n : Nat} {S₁ S₂ : Fin n → Bool} (h : ∀ v, S₁ v = S₂ v) :
    card S₁ = card S₂ :=
  countP_congr (fun v _ => h v)

theorem countP_mono {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hpa : p a
    · simp; omega
    · have hqa : q a = true := h a List.mem_cons_self hpa
      rw [hqa]; simp; omega

theorem card_mono {n : Nat} {S₁ S₂ : Fin n → Bool}
    (h : ∀ v, S₁ v = true → S₂ v = true) : card S₁ ≤ card S₂ :=
  countP_mono (fun v _ => h v)

theorem countP_eq_zero_iff {α : Type} {p : α → Bool} {l : List α} :
    l.countP p = 0 ↔ ∀ x ∈ l, p x = false := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.mem_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro ht x hx
        rcases hx with rfl | hxt
        · exact hpa
        · exact ih.mp ht x hxt
      · intro hall
        exact ih.mpr (fun x hxt => hall x (Or.inr hxt))
    · simp only [↓reduceIte]
      constructor
      · intro h0
        omega
      · intro hall
        have := hall a (Or.inl rfl)
        rw [hpa] at this
        exact Bool.noConfusion this

theorem card_eq_zero_iff {n : Nat} {S : Fin n → Bool} :
    card S = 0 ↔ ∀ v, S v = false := by
  simp [card, List.mem_finRange]

theorem countP_split {α : Type} (p q : α → Bool) (l : List α) :
    l.countP q = l.countP (fun x => p x && q x) + l.countP (fun x => !p x && q x) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem card_split {n : Nat} (P S : Fin n → Bool) :
    card S = (List.finRange n).countP (fun v => P v && S v) +
             (List.finRange n).countP (fun v => !P v && S v) :=
  countP_split P S (List.finRange n)

theorem card_lt_of_exists_false {n : Nat} {S : Fin n → Bool}
    (h : ∃ v, S v = false) : card S < n := by
  obtain ⟨v, hv⟩ := h
  have hsum := card_split (fun w => decide (w = v)) S
  have h1 : (List.finRange n).countP (fun w => decide (w = v) && S w) = 0 := by
    rw [countP_eq_zero_iff]
    intro w _
    by_cases hw : w = v
    · subst hw; simp [hv]
    · simp [hw]
  have h2 : (List.finRange n).countP (fun w => !decide (w = v) && S w) ≤
            (List.finRange n).countP (fun w => !decide (w = v)) :=
    countP_mono (fun w _ hw => by cases hq : decide (w = v) <;> simp_all)
  have h3 : (List.finRange n).countP (fun w => decide (w = v)) +
            (List.finRange n).countP (fun w => !decide (w = v)) = n := by
    have := countP_split (fun w => decide (w = v)) (fun _ => true) (List.finRange n)
    have hall : (List.finRange n).countP (fun _ => true) = n := by
      simp [List.countP_true]
    rw [hall] at this
    simp only [Bool.and_true] at this
    exact this.symm
  have hpos : 1 ≤ (List.finRange n).countP (fun w => decide (w = v)) := by
    have hle : ¬ ((List.finRange n).countP (fun w => decide (w = v)) = 0) := by
      rw [countP_eq_zero_iff]
      intro hall
      have := hall v (List.mem_finRange v)
      simp at this
    omega
  omega

theorem card_eq_n_iff {n : Nat} {S : Fin n → Bool} :
    card S = n ↔ ∀ v, S v = true := by
  constructor
  · intro h v
    cases hv : S v
    · exfalso
      have hlt := card_lt_of_exists_false ⟨v, hv⟩
      omega
    · rfl
  · intro h
    have : card S = (List.finRange n).countP (fun _ => true) := card_congr h
    rw [this, List.countP_true, List.length_finRange]

/-- Sum of a list of natural numbers. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

@[simp] theorem sumNat_nil : sumNat [] = 0 := rfl
@[simp] theorem sumNat_cons (x : Nat) (xs : List Nat) :
    sumNat (x :: xs) = x + sumNat xs := rfl

theorem sumNat_append (xs ys : List Nat) :
    sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

/-! ## Independent Sets and Fool's Solitaire Moves -/

/-- `S` is an independent set of `G` if no two adjacent vertices are both `true`. -/
def IsIndep {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) : Prop :=
  ∀ u v : Fin n, G.adj u v → ¬ (S u = true ∧ S v = true)

theorem isIndep_false {n : Nat} (G : SimpleGraph n) :
    IsIndep G (fun _ => false) := by
  intro u _ _ ⟨hu, _⟩
  exact Bool.noConfusion hu

theorem IsIndep.mono {n : Nat} {G : SimpleGraph n} {S₁ S₂ : Fin n → Bool}
    (hsub : ∀ v, S₁ v = true → S₂ v = true) (h2 : IsIndep G S₂) : IsIndep G S₁ := by
  intro u v hadj ⟨hu, hv⟩
  exact h2 u v hadj ⟨hsub u hu, hsub v hv⟩

theorem isIndep_congr {n : Nat} {G : SimpleGraph n} {S₁ S₂ : Fin n → Bool}
    (h : ∀ v, S₁ v = S₂ v) : IsIndep G S₁ ↔ IsIndep G S₂ :=
  ⟨IsIndep.mono (fun v hv => by rw [h v]; exact hv),
   IsIndep.mono (fun v hv => by rw [← h v]; exact hv)⟩

/-- Resulting configuration after jumping a peg `x → y → z`. -/
def moveCfg {n : Nat} (S : Fin n → Bool) (x y z : Fin n) : Fin n → Bool :=
  fun w => if w = x then false else if w = y then false else if w = z then true else S w

theorem moveCfg_x {n : Nat} (S : Fin n → Bool) (x y z : Fin n) :
    moveCfg S x y z x = false := by
  simp [moveCfg]

theorem moveCfg_y {n : Nat} (S : Fin n → Bool) {x y z : Fin n} (hxy : x ≠ y) :
    moveCfg S x y z y = false := by
  simp [moveCfg, hxy.symm]

theorem moveCfg_z {n : Nat} (S : Fin n → Bool) {x y z : Fin n} (hxz : x ≠ z) (hyz : y ≠ z) :
    moveCfg S x y z z = true := by
  simp [moveCfg, hxz.symm, hyz.symm]

theorem moveCfg_other {n : Nat} (S : Fin n → Bool) {x y z w : Fin n}
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) :
    moveCfg S x y z w = S w := by
  simp [moveCfg, hwx, hwy, hwz]

/-- Single Fool's Solitaire move `x → y → z`. -/
def Step {n : Nat} (G : SimpleGraph n) (S S' : Fin n → Bool) : Prop :=
  ∃ x y z : Fin n, G.adj x y ∧ G.adj y z ∧
    S x = true ∧ S y = true ∧ S z = false ∧ S' = moveCfg S x y z

theorem Step.card_eq {n : Nat} {G : SimpleGraph n} {S S' : Fin n → Bool}
    (h : Step G S S') : card S' + 1 = card S := by
  obtain ⟨x, y, z, hxy, hyz, hx, hy, hz, hS'⟩ := h
  have hne_xy : x ≠ y := G.ne_of_adj hxy
  have hne_yz : y ≠ z := G.ne_of_adj hyz
  have hne_xz : x ≠ z := fun heq => by rw [heq, hz] at hx; exact Bool.noConfusion hx
  subst hS'
  let P : Fin n → Bool := fun w => decide (w = x ∨ w = y ∨ w = z)
  have hS := card_split P S
  have hS' := card_split P (moveCfg S x y z)
  have hout : (List.finRange n).countP (fun w => !P w && moveCfg S x y z w) =
              (List.finRange n).countP (fun w => !P w && S w) := by
    apply countP_congr
    intro w _
    by_cases hw : P w = true
    · simp [hw]
    · simp only [P, decide_eq_true_eq, not_or] at hw
      simp [P, moveCfg_other S hw.1 hw.2.1 hw.2.2]
  have hP_count (f : Fin n → Bool) :
      (List.finRange n).countP (fun w => P w && f w) =
      (if f x then 1 else 0) + (if f y then 1 else 0) + (if f z then 1 else 0) := by
    have hsplit1 := countP_split (fun w => decide (w = x)) (fun w => P w && f w) (List.finRange n)
    have hsplit2 := countP_split (fun w => decide (w = y))
      (fun w => !decide (w = x) && (P w && f w)) (List.finRange n)
    have hcx : (List.finRange n).countP (fun w => decide (w = x) && (P w && f w)) =
        if f x then 1 else 0 := by
      have heq : (List.finRange n).countP (fun w => decide (w = x) && (P w && f w)) =
          (List.finRange n).countP (fun w => decide (w = x) && f x) := by
        apply countP_congr
        intro w _
        by_cases hwx : w = x
        · subst hwx; simp [P]
        · simp [hwx]
      rw [heq]
      cases hfx : f x
      · simp
      · have h1 : (List.finRange n).countP (fun w => decide (w = x)) = 1 := by
          rw [List.countP_eq_length_filter]
          have hnd := (List.nodup_finRange n).filter (fun w => decide (w = x))
          have hmem : x ∈ (List.finRange n).filter (fun w => decide (w = x)) := by
            simp [List.mem_filter, List.mem_finRange]
          cases hf : (List.finRange n).filter (fun w => decide (w = x)) with
          | nil => rw [hf] at hmem; simp at hmem
          | cons a rest =>
            cases rest with
            | nil => rfl
            | cons b _ =>
              rw [hf] at hnd
              have ha : a = x := by
                have := List.mem_filter.mp (hf ▸ List.mem_cons_self)
                simpa using this.2
              have hb : b = x := by
                have := List.mem_filter.mp (hf ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                simpa using this.2
              exact absurd (ha.trans hb.symm)
                (fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self))
        simpa using h1
    have hcy : (List.finRange n).countP
        (fun w => decide (w = y) && (!decide (w = x) && (P w && f w))) =
        if f y then 1 else 0 := by
      have heq : (List.finRange n).countP
          (fun w => decide (w = y) && (!decide (w = x) && (P w && f w))) =
          (List.finRange n).countP (fun w => decide (w = y) && f y) := by
        apply countP_congr
        intro w _
        by_cases hwy : w = y
        · subst hwy; simp [P, hne_xy.symm]
        · simp [hwy]
      rw [heq]
      cases hfy : f y
      · simp
      · have h1 : (List.finRange n).countP (fun w => decide (w = y)) = 1 := by
          rw [List.countP_eq_length_filter]
          have hnd := (List.nodup_finRange n).filter (fun w => decide (w = y))
          have hmem : y ∈ (List.finRange n).filter (fun w => decide (w = y)) := by
            simp [List.mem_filter, List.mem_finRange]
          cases hf : (List.finRange n).filter (fun w => decide (w = y)) with
          | nil => rw [hf] at hmem; simp at hmem
          | cons a rest =>
            cases rest with
            | nil => rfl
            | cons b _ =>
              rw [hf] at hnd
              have ha : a = y := by
                have := List.mem_filter.mp (hf ▸ List.mem_cons_self)
                simpa using this.2
              have hb : b = y := by
                have := List.mem_filter.mp (hf ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                simpa using this.2
              exact absurd (ha.trans hb.symm)
                (fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self))
        simpa using h1
    have hcz : (List.finRange n).countP
        (fun w => !decide (w = y) && (!decide (w = x) && (P w && f w))) =
        if f z then 1 else 0 := by
      have heq : (List.finRange n).countP
          (fun w => !decide (w = y) && (!decide (w = x) && (P w && f w))) =
          (List.finRange n).countP (fun w => decide (w = z) && f z) := by
        apply countP_congr
        intro w _
        by_cases hwz : w = z
        · subst hwz; simp [P, hne_xz.symm, hne_yz.symm]
        · by_cases hwx : w = x
          · subst hwx; simp [hwz]
          · by_cases hwy : w = y
            · subst hwy; simp [hwz]
            · simp [P, hwx, hwy, hwz]
      rw [heq]
      cases hfz : f z
      · simp
      · have h1 : (List.finRange n).countP (fun w => decide (w = z)) = 1 := by
          rw [List.countP_eq_length_filter]
          have hnd := (List.nodup_finRange n).filter (fun w => decide (w = z))
          have hmem : z ∈ (List.finRange n).filter (fun w => decide (w = z)) := by
            simp [List.mem_filter, List.mem_finRange]
          cases hf : (List.finRange n).filter (fun w => decide (w = z)) with
          | nil => rw [hf] at hmem; simp at hmem
          | cons a rest =>
            cases rest with
            | nil => rfl
            | cons b _ =>
              rw [hf] at hnd
              have ha : a = z := by
                have := List.mem_filter.mp (hf ▸ List.mem_cons_self)
                simpa using this.2
              have hb : b = z := by
                have := List.mem_filter.mp (hf ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                simpa using this.2
              exact absurd (ha.trans hb.symm)
                (fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self))
        simpa using h1
    rw [hsplit1, hsplit2, hcx, hcy, hcz]
    omega
  have h1 := hP_count S
  have h2 := hP_count (moveCfg S x y z)
  rw [hx, hy, hz] at h1
  rw [moveCfg_x, moveCfg_y S hne_xy, moveCfg_z S hne_xz hne_yz] at h2
  simp at h1 h2
  omega

theorem Step.exists_false {n : Nat} {G : SimpleGraph n} {S S' : Fin n → Bool}
    (h : Step G S S') : ∃ z, S' z = false := by
  obtain ⟨x, _, _, _, _, _, _, _, hS'⟩ := h
  exact ⟨x, by rw [hS', moveCfg_x]⟩

/-- Reflexive-transitive closure of `Step G`. -/
inductive Reach {n : Nat} (G : SimpleGraph n) : (Fin n → Bool) → (Fin n → Bool) → Prop where
  | refl (S : Fin n → Bool) : Reach G S S
  | tail {S₁ S₂ S₃ : Fin n → Bool} : Reach G S₁ S₂ → Step G S₂ S₃ → Reach G S₁ S₃

theorem Reach.single {n : Nat} {G : SimpleGraph n} {S₁ S₂ : Fin n → Bool}
    (h : Step G S₁ S₂) : Reach G S₁ S₂ :=
  Reach.tail (Reach.refl S₁) h

theorem Reach.trans {n : Nat} {G : SimpleGraph n} {S₁ S₂ S₃ : Fin n → Bool}
    (h1 : Reach G S₁ S₂) (h2 : Reach G S₂ S₃) : Reach G S₁ S₃ := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact Reach.tail ih hstep

theorem Reach.head {n : Nat} {G : SimpleGraph n} {S₁ S₂ S₃ : Fin n → Bool}
    (hstep : Step G S₁ S₂) (hreach : Reach G S₂ S₃) : Reach G S₁ S₃ :=
  (Reach.single hstep).trans hreach

theorem Reach.card_le {n : Nat} {G : SimpleGraph n} {S₁ S₂ : Fin n → Bool}
    (h : Reach G S₁ S₂) : card S₂ ≤ card S₁ := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hstep ih => have hc := hstep.card_eq; omega

theorem Reach.exists_false {n : Nat} {G : SimpleGraph n} {S₁ S₂ : Fin n → Bool}
    (hf : ∃ z, S₁ z = false) (h : Reach G S₁ S₂) : ∃ z, S₂ z = false := by
  induction h with
  | refl => exact hf
  | tail _ hstep _ => exact hstep.exists_false

/-- Single move restricted to vertices inside `U`. -/
def StepOn {n : Nat} (G : SimpleGraph n) (U : Fin n → Bool) (S S' : Fin n → Bool) : Prop :=
  ∃ x y z : Fin n, U x = true ∧ U y = true ∧ U z = true ∧
    G.adj x y ∧ G.adj y z ∧ S x = true ∧ S y = true ∧ S z = false ∧
    S' = moveCfg S x y z

theorem StepOn.toStep {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool} {S S' : Fin n → Bool}
    (h : StepOn G U S S') : Step G S S' := by
  obtain ⟨x, y, z, _, _, _, hxy, hyz, hx, hy, hz, hS'⟩ := h
  exact ⟨x, y, z, hxy, hyz, hx, hy, hz, hS'⟩

theorem StepOn.preserves_outside {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool}
    {S S' : Fin n → Bool} (h : StepOn G U S S') :
    ∀ w, U w = false → S' w = S w := by
  obtain ⟨x, y, z, hUx, hUy, hUz, _, _, _, _, _, hS'⟩ := h
  intro w hUw
  have hwx : w ≠ x := fun heq => by rw [heq, hUx] at hUw; exact Bool.noConfusion hUw
  have hwy : w ≠ y := fun heq => by rw [heq, hUy] at hUw; exact Bool.noConfusion hUw
  have hwz : w ≠ z := fun heq => by rw [heq, hUz] at hUw; exact Bool.noConfusion hUw
  rw [hS', moveCfg_other S hwx hwy hwz]

theorem StepOn.mono {n : Nat} {G : SimpleGraph n} {U₁ U₂ : Fin n → Bool}
    {S S' : Fin n → Bool} (hsub : ∀ w, U₁ w = true → U₂ w = true)
    (h : StepOn G U₁ S S') : StepOn G U₂ S S' := by
  obtain ⟨x, y, z, hxU, hyU, hzU, hxy, hyz, hx, hy, hz, hS'⟩ := h
  exact ⟨x, y, z, hsub x hxU, hsub y hyU, hsub z hzU, hxy, hyz, hx, hy, hz, hS'⟩

theorem StepOn.frame {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool}
    {S₁ S₂ T₁ : Fin n → Bool} (hstep : StepOn G U S₁ S₂)
    (hagree : ∀ w, U w = true → T₁ w = S₁ w) :
    StepOn G U T₁ (fun w => if U w then S₂ w else T₁ w) := by
  obtain ⟨x, y, z, hxU, hyU, hzU, hxy, hyz, hx, hy, hz, hS₂⟩ := hstep
  refine ⟨x, y, z, hxU, hyU, hzU, hxy, hyz, ?_, ?_, ?_, ?_⟩
  · rw [hagree x hxU, hx]
  · rw [hagree y hyU, hy]
  · rw [hagree z hzU, hz]
  · funext w
    by_cases hUw : U w = true
    · simp only [hUw, ↓reduceIte, hS₂, moveCfg]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · exact (hagree w hUw).symm
    · have hUf : U w = false := Bool.eq_false_iff.mpr hUw
      have hwx : w ≠ x := fun heq => by rw [heq, hxU] at hUf; exact Bool.noConfusion hUf
      have hwy : w ≠ y := fun heq => by rw [heq, hyU] at hUf; exact Bool.noConfusion hUf
      have hwz : w ≠ z := fun heq => by rw [heq, hzU] at hUf; exact Bool.noConfusion hUf
      simp only [hUf, Bool.false_eq_true, ↓reduceIte]
      exact (moveCfg_other T₁ hwx hwy hwz).symm

/-- Reflexive-transitive closure of `StepOn G U`. -/
inductive ReachOn {n : Nat} (G : SimpleGraph n) (U : Fin n → Bool) :
    (Fin n → Bool) → (Fin n → Bool) → Prop where
  | refl (S : Fin n → Bool) : ReachOn G U S S
  | tail {S₁ S₂ S₃ : Fin n → Bool} :
      ReachOn G U S₁ S₂ → StepOn G U S₂ S₃ → ReachOn G U S₁ S₃

theorem ReachOn.single {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool}
    {S₁ S₂ : Fin n → Bool} (h : StepOn G U S₁ S₂) : ReachOn G U S₁ S₂ :=
  ReachOn.tail (ReachOn.refl S₁) h

theorem ReachOn.trans {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool}
    {S₁ S₂ S₃ : Fin n → Bool} (h1 : ReachOn G U S₁ S₂) (h2 : ReachOn G U S₂ S₃) :
    ReachOn G U S₁ S₃ := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact ReachOn.tail ih hstep

theorem ReachOn.head {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool}
    {S₁ S₂ S₃ : Fin n → Bool} (hstep : StepOn G U S₁ S₂) (hreach : ReachOn G U S₂ S₃) :
    ReachOn G U S₁ S₃ :=
  (ReachOn.single hstep).trans hreach

theorem ReachOn.toReach {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool}
    {S₁ S₂ : Fin n → Bool} (h : ReachOn G U S₁ S₂) : Reach G S₁ S₂ := by
  induction h with
  | refl => exact Reach.refl S₁
  | tail _ hstep ih => exact Reach.tail ih hstep.toStep

theorem ReachOn.preserves_outside {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool}
    {S₁ S₂ : Fin n → Bool} (h : ReachOn G U S₁ S₂) :
    ∀ w, U w = false → S₂ w = S₁ w := by
  induction h with
  | refl => intro _ _; rfl
  | tail _ hstep ih =>
    intro w hUw
    rw [hstep.preserves_outside w hUw, ih w hUw]

theorem ReachOn.mono {n : Nat} {G : SimpleGraph n} {U₁ U₂ : Fin n → Bool}
    {S₁ S₂ : Fin n → Bool} (hsub : ∀ w, U₁ w = true → U₂ w = true)
    (h : ReachOn G U₁ S₁ S₂) : ReachOn G U₂ S₁ S₂ := by
  induction h with
  | refl => exact ReachOn.refl S₁
  | tail _ hstep ih => exact ReachOn.tail ih (hstep.mono hsub)

theorem ReachOn.frame {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool}
    {S₁ S₂ T₁ : Fin n → Bool} (h : ReachOn G U S₁ S₂)
    (hagree : ∀ w, U w = true → T₁ w = S₁ w) :
    ReachOn G U T₁ (fun w => if U w then S₂ w else T₁ w) := by
  induction h with
  | refl =>
    have heq : (fun w => if U w then S₁ w else T₁ w) = T₁ := by
      funext w
      by_cases hUw : U w = true
      · simp [hUw, hagree w hUw]
      · simp [hUw]
    rw [heq]
    exact ReachOn.refl T₁
  | @tail S₂' S₃' _ hstep ih =>
    have hagree2 : ∀ w, U w = true → (fun x => if U x then S₂' x else T₁ x) w = S₂' w := by
      intro w hUw; simp [hUw]
    have hstep' := hstep.frame hagree2
    have heq : (fun w => if U w then S₃' w else (if U w then S₂' w else T₁ w)) =
               (fun w => if U w then S₃' w else T₁ w) := by
      funext w
      by_cases hUw : U w = true <;> simp [hUw]
    rw [heq] at hstep'
    exact ReachOn.tail ih hstep'

/-! ## Walks, Connectivity, and Terminal Configurations -/

/-- A walk in `G` from `u` to `v`. -/
inductive Walk {n : Nat} (G : SimpleGraph n) : Fin n → Fin n → Type where
  | nil (u : Fin n) : Walk G u u
  | cons {u v w : Fin n} : G.adj u v → Walk G v w → Walk G u w

/-- A walk in `G` whose vertices all satisfy `U x = true`. -/
inductive WalkOn {n : Nat} (G : SimpleGraph n) (U : Fin n → Bool) :
    Fin n → Fin n → Type where
  | nil {u : Fin n} : U u = true → WalkOn G U u u
  | cons {u v w : Fin n} : U u = true → G.adj u v → WalkOn G U v w → WalkOn G U u w

namespace Walk

def length {n : Nat} {G : SimpleGraph n} : {u v : Fin n} → Walk G u v → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ rest => rest.length + 1

def append {n : Nat} {G : SimpleGraph n} :
    {u v w : Fin n} → Walk G u v → Walk G v w → Walk G u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

def reverse {n : Nat} {G : SimpleGraph n} :
    {u v : Fin n} → Walk G u v → Walk G v u
  | _, _, .nil u => .nil u
  | _, _, .cons h p => p.reverse.append (.cons (G.symm h) (.nil _))

@[simp] theorem length_nil {n : Nat} {G : SimpleGraph n} (u : Fin n) :
    (Walk.nil (G := G) u).length = 0 := rfl

@[simp] theorem length_cons {n : Nat} {G : SimpleGraph n} {u v w : Fin n}
    (h : G.adj u v) (p : Walk G v w) :
    (Walk.cons h p).length = p.length + 1 := rfl

theorem length_append {n : Nat} {G : SimpleGraph n} {u v w : Fin n}
    (p : Walk G u v) (q : Walk G v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [append]
  | cons h p ih => simp [append, ih]; omega

theorem length_reverse {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (p : Walk G u v) : p.reverse.length = p.length := by
  induction p with
  | nil _ => rfl
  | cons h p ih => simp [reverse, length_append, ih]

def toList {n : Nat} {G : SimpleGraph n} : {u v : Fin n} → Walk G u v → List (Fin n)
  | u, _, .nil _ => [u]
  | u, _, .cons _ p => u :: p.toList

theorem head_mem_toList {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (p : Walk G u v) : u ∈ p.toList := by
  cases p <;> simp [toList]

theorem last_mem_toList {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (p : Walk G u v) : v ∈ p.toList := by
  induction p with
  | nil _ => simp [toList]
  | cons _ _ ih => simp [toList, ih]

end Walk

namespace WalkOn

def length {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool} :
    {u v : Fin n} → WalkOn G U u v → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ _ rest => rest.length + 1

def append {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool} :
    {u v w : Fin n} → WalkOn G U u v → WalkOn G U v w → WalkOn G U u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons hu h p, q => .cons hu h (p.append q)

def reverse {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool} :
    {u v : Fin n} → WalkOn G U u v → WalkOn G U v u
  | _, _, .nil hu => .nil hu
  | _, _, .cons hu h p =>
    have hv : U _ = true := match p with | .nil hv => hv | .cons hv _ _ => hv
    p.reverse.append (.cons hv (G.symm h) (.nil hu))

theorem start_mem {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool}
    {u v : Fin n} (p : WalkOn G U u v) : U u = true := by
  cases p with
  | nil hu => exact hu
  | cons hu _ _ => exact hu

theorem end_mem {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool}
    {u v : Fin n} (p : WalkOn G U u v) : U v = true := by
  induction p with
  | nil hu => exact hu
  | cons _ _ _ ih => exact ih

def toWalk {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool} :
    {u v : Fin n} → WalkOn G U u v → Walk G u v
  | _, _, .nil _ => .nil _
  | _, _, .cons _ h p => .cons h p.toWalk

def mono {n : Nat} {G : SimpleGraph n} {U₁ U₂ : Fin n → Bool}
    (hsub : ∀ x, U₁ x = true → U₂ x = true) :
    {u v : Fin n} → WalkOn G U₁ u v → WalkOn G U₂ u v
  | _, _, .nil hu => .nil (hsub _ hu)
  | _, _, .cons hu h p => .cons (hsub _ hu) h (p.mono hsub)

theorem toWalk_length {n : Nat} {G : SimpleGraph n} {U : Fin n → Bool}
    {u v : Fin n} (p : WalkOn G U u v) : p.toWalk.length = p.length := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ ih => simp [toWalk, length, ih]

end WalkOn

/-- `G` is connected if every pair of vertices is joined by a walk. -/
def Connected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, Nonempty (Walk G u v)

private theorem exists_step_along_walk {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    {x y z : Fin n} (hxy : G.adj x y) (hx : S x = true) (hy : S y = true)
    (hz : S z = false) (p : Walk G y z) : ∃ S', Step G S S' := by
  induction p generalizing x with
  | nil =>
    rw [hy] at hz
    exact Bool.noConfusion hz
  | @cons y w z hyw p ih =>
    cases hSw : S w
    · exact ⟨moveCfg S x y w, x, y, w, hxy, hyw, hx, hy, hSw, rfl⟩
    · exact ih hyw hy hSw hz

theorem exists_step_of_not_indep {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    (hconn : Connected G) (hnot : ¬ IsIndep G S) (hf : ∃ z, S z = false) :
    ∃ S', Step G S S' := by
  have hex : ∃ u v : Fin n, G.adj u v ∧ S u = true ∧ S v = true :=
    Classical.byContradiction fun hno =>
      hnot fun u v hadj ⟨hu, hv⟩ => hno ⟨u, v, hadj, hu, hv⟩
  obtain ⟨u, v, huv, hu, hv⟩ := hex
  obtain ⟨z, hz⟩ := hf
  obtain ⟨p⟩ := hconn v z
  exact exists_step_along_walk huv hu hv hz p

theorem terminal_iff_indep_of_exists_false {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    (hconn : Connected G) (hf : ∃ z, S z = false) :
    (¬ ∃ S', Step G S S') ↔ IsIndep G S := by
  constructor
  · intro hno
    exact Classical.byContradiction fun hnot => hno (exists_step_of_not_indep hconn hnot hf)
  · intro hindep ⟨S', x, y, _, hxy, _, hx, hy, _, _⟩
    exact hindep x y hxy ⟨hx, hy⟩

/-- Initial configuration with hole set `H`: pegs at `H v = false`. -/
def initCfg {n : Nat} (H : Fin n → Bool) : Fin n → Bool :=
  fun v => !(H v)

theorem initCfg_eq_false {n : Nat} {H : Fin n → Bool} {v : Fin n} (hv : H v = true) :
    initCfg H v = false := by
  simp [initCfg, hv]

theorem initCfg_eq_true {n : Nat} {H : Fin n → Bool} {v : Fin n} (hv : H v = false) :
    initCfg H v = true := by
  simp [initCfg, hv]

theorem terminal_iff_indep {n : Nat} {G : SimpleGraph n} {H S : Fin n → Bool}
    (hconn : Connected G) (hne : ∃ h, H h = true)
    (hreach : Reach G (initCfg H) S) :
    (¬ ∃ S', Step G S S') ↔ IsIndep G S := by
  obtain ⟨h, hh⟩ := hne
  have hf : ∃ z, S z = false := hreach.exists_false ⟨h, initCfg_eq_false hh⟩
  exact terminal_iff_indep_of_exists_false hconn hf

theorem exists_reach_indep_of_exists_false {n : Nat} {G : SimpleGraph n}
    (hconn : Connected G) :
    ∀ (k : Nat) (S : Fin n → Bool), card S ≤ k → (∃ z, S z = false) →
      ∃ S', Reach G S S' ∧ IsIndep G S'
  | 0, S, hk, hf => by
    have h0 : card S = 0 := Nat.eq_zero_of_le_zero hk
    have hall : ∀ v, S v = false := card_eq_zero_iff.mp h0
    refine ⟨S, Reach.refl S, ?_⟩
    intro u _ _ ⟨hu, _⟩
    rw [hall u] at hu
    exact Bool.noConfusion hu
  | k + 1, S, hk, hf => by
    by_cases hindep : IsIndep G S
    · exact ⟨S, Reach.refl S, hindep⟩
    · obtain ⟨S₁, hstep⟩ := exists_step_of_not_indep hconn hindep hf
      have hc : card S₁ ≤ k := by have := hstep.card_eq; omega
      obtain ⟨S', hreach, hindep'⟩ :=
        exists_reach_indep_of_exists_false hconn k S₁ hc hstep.exists_false
      exact ⟨S', Reach.head hstep hreach, hindep'⟩

theorem exists_reach_indep_of_connected {n : Nat} {G : SimpleGraph n} {H : Fin n → Bool}
    (hconn : Connected G) (hne : ∃ h, H h = true) :
    ∃ S', Reach G (initCfg H) S' ∧ IsIndep G S' := by
  obtain ⟨h, hh⟩ := hne
  exact exists_reach_indep_of_exists_false hconn n (initCfg H) (card_le _)
    ⟨h, initCfg_eq_false hh⟩

/-! ## Bounded Supremum, `alpha`, `Fs`, `Fs1`, `Fs2`, `FsMax` -/

private noncomputable def maxCardAux {n : Nat} (P : (Fin n → Bool) → Prop) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    letI := Classical.propDecidable (∃ S, P S ∧ card S = k + 1)
    if ∃ S, P S ∧ card S = k + 1 then k + 1 else maxCardAux P k

/-- Maximum cardinality of a configuration satisfying `P` (or `0` if none). -/
noncomputable def maxCard {n : Nat} (P : (Fin n → Bool) → Prop) : Nat :=
  maxCardAux P n

private theorem maxCardAux_le {n : Nat} (P : (Fin n → Bool) → Prop) :
    ∀ m, maxCardAux P m ≤ m
  | 0 => Nat.le_refl 0
  | k + 1 => by
    dsimp [maxCardAux]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (maxCardAux_le P k) (Nat.le_succ k)

private theorem le_maxCardAux {n : Nat} (P : (Fin n → Bool) → Prop) :
    ∀ {m k : Nat}, k ≤ m → (∃ S, P S ∧ card S = k) → k ≤ maxCardAux P m
  | 0, k, hkm, _ => by omega
  | m + 1, k, hkm, hex => by
    dsimp [maxCardAux]
    split
    · exact hkm
    · next hno =>
      have hne : k ≠ m + 1 := fun heq => hno (heq ▸ hex)
      exact le_maxCardAux P (by omega) hex

private theorem exists_of_maxCardAux_pos {n : Nat} (P : (Fin n → Bool) → Prop) :
    ∀ {m : Nat}, 0 < maxCardAux P m → ∃ S, P S ∧ card S = maxCardAux P m
  | 0, h => by simp [maxCardAux] at h
  | m + 1, h => by
    dsimp [maxCardAux] at h ⊢
    split at h
    · next hex =>
      split
      · exact hex
      · contradiction
    · next hno =>
      split
      · contradiction
      · exact exists_of_maxCardAux_pos P h

theorem le_maxCard {n : Nat} {P : (Fin n → Bool) → Prop} {S : Fin n → Bool}
    (hPS : P S) : card S ≤ maxCard P :=
  le_maxCardAux P (card_le S) ⟨S, hPS, rfl⟩

theorem exists_of_maxCard {n : Nat} {P : (Fin n → Bool) → Prop} (hne : ∃ S, P S) :
    ∃ S, P S ∧ card S = maxCard P := by
  by_cases hpos : 0 < maxCard P
  · exact exists_of_maxCardAux_pos P hpos
  · have h0 : maxCard P = 0 := Nat.eq_zero_of_not_pos hpos
    obtain ⟨S, hPS⟩ := hne
    have hle : card S ≤ maxCard P := le_maxCard hPS
    exact ⟨S, hPS, by omega⟩

theorem maxCard_le {n : Nat} {P : (Fin n → Bool) → Prop} {m : Nat}
    (hne : ∃ S, P S) (h : ∀ S, P S → card S ≤ m) : maxCard P ≤ m := by
  obtain ⟨S, hPS, hcard⟩ := exists_of_maxCard hne
  rw [← hcard]
  exact h S hPS

/-- Independence number `α(G)`. -/
noncomputable def alpha {n : Nat} (G : SimpleGraph n) : Nat :=
  maxCard (IsIndep G)

theorem le_alpha_of_indep {n : Nat} {G : SimpleGraph n} {S : Fin n → Bool}
    (h : IsIndep G S) : card S ≤ alpha G :=
  le_maxCard h

theorem exists_indep_of_alpha {n : Nat} (G : SimpleGraph n) :
    ∃ S, IsIndep G S ∧ card S = alpha G :=
  exists_of_maxCard ⟨fun _ => false, isIndep_false G⟩

theorem alpha_le_of_forall {n : Nat} {G : SimpleGraph n} {m : Nat}
    (h : ∀ S, IsIndep G S → card S ≤ m) : alpha G ≤ m :=
  maxCard_le ⟨fun _ => false, isIndep_false G⟩ h

/-- Singleton hole set `{r}`. -/
def singleton {n : Nat} (r : Fin n) : Fin n → Bool :=
  fun v => decide (v = r)

/-- Pair hole set `{u, v}`. -/
def pair {n : Nat} (u v : Fin n) : Fin n → Bool :=
  fun w => decide (w = u ∨ w = v)

@[simp] theorem singleton_self {n : Nat} (r : Fin n) : singleton r r = true := by
  simp [singleton]

theorem singleton_ne {n : Nat} {r v : Fin n} (h : v ≠ r) : singleton r v = false := by
  simp [singleton, h]

@[simp] theorem pair_left {n : Nat} (u v : Fin n) : pair u v u = true := by
  simp [pair]

@[simp] theorem pair_right {n : Nat} (u v : Fin n) : pair u v v = true := by
  simp [pair]

theorem pair_ne {n : Nat} {u v w : Fin n} (hu : w ≠ u) (hv : w ≠ v) :
    pair u v w = false := by
  simp [pair, hu, hv]

theorem pair_comm {n : Nat} (u v : Fin n) : pair u v = pair v u := by
  funext w
  simp [pair, or_comm]

/-- Fool's Solitaire number `Fs(G, H)`: max size of reachable independent set from `initCfg H`. -/
noncomputable def Fs {n : Nat} (G : SimpleGraph n) (H : Fin n → Bool) : Nat :=
  maxCard (fun S => Reach G (initCfg H) S ∧ IsIndep G S)

/-- `Fs(G, r) := Fs(G, {r})`. -/
noncomputable def Fs1 {n : Nat} (G : SimpleGraph n) (r : Fin n) : Nat :=
  Fs G (singleton r)

/-- `Fs(G, {u, v})`. -/
noncomputable def Fs2 {n : Nat} (G : SimpleGraph n) (u v : Fin n) : Nat :=
  Fs G (pair u v)

/-- `Fs(G) := max_r Fs(G, r)`. -/
noncomputable def FsMax {n : Nat} (G : SimpleGraph n) : Nat :=
  ((List.finRange n).map (Fs1 G)).foldl max 0

theorem Fs2_symm {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    Fs2 G u v = Fs2 G v u := by
  simp [Fs2, pair_comm]

theorem le_Fs_of_reach_indep {n : Nat} {G : SimpleGraph n} {H S : Fin n → Bool}
    (hr : Reach G (initCfg H) S) (hi : IsIndep G S) : card S ≤ Fs G H :=
  le_maxCard ⟨hr, hi⟩

theorem le_Fs1_of_reach_indep {n : Nat} {G : SimpleGraph n} {r : Fin n} {S : Fin n → Bool}
    (hr : Reach G (initCfg (singleton r)) S) (hi : IsIndep G S) : card S ≤ Fs1 G r :=
  le_Fs_of_reach_indep hr hi

theorem le_Fs2_of_reach_indep {n : Nat} {G : SimpleGraph n} {u v : Fin n} {S : Fin n → Bool}
    (hr : Reach G (initCfg (pair u v)) S) (hi : IsIndep G S) : card S ≤ Fs2 G u v :=
  le_Fs_of_reach_indep hr hi

theorem Fs_le_of_forall {n : Nat} {G : SimpleGraph n} {H : Fin n → Bool} {m : Nat}
    (hne : ∃ S, Reach G (initCfg H) S ∧ IsIndep G S)
    (h : ∀ S, Reach G (initCfg H) S → IsIndep G S → card S ≤ m) :
    Fs G H ≤ m :=
  maxCard_le hne (fun S ⟨hr, hi⟩ => h S hr hi)

theorem exists_reach_indep_of_Fs {n : Nat} {G : SimpleGraph n} {H : Fin n → Bool}
    (hconn : Connected G) (hne : ∃ h, H h = true) :
    ∃ S, Reach G (initCfg H) S ∧ IsIndep G S ∧ card S = Fs G H := by
  obtain ⟨S, ⟨hr, hi⟩, hcard⟩ :=
    exists_of_maxCard (exists_reach_indep_of_connected hconn hne)
  exact ⟨S, hr, hi, hcard⟩

theorem exists_reach_indep_of_Fs1 {n : Nat} {G : SimpleGraph n}
    (hconn : Connected G) (r : Fin n) :
    ∃ S, Reach G (initCfg (singleton r)) S ∧ IsIndep G S ∧ card S = Fs1 G r :=
  exists_reach_indep_of_Fs hconn ⟨r, singleton_self r⟩

theorem exists_reach_indep_of_Fs2 {n : Nat} {G : SimpleGraph n}
    (hconn : Connected G) (u v : Fin n) :
    ∃ S, Reach G (initCfg (pair u v)) S ∧ IsIndep G S ∧ card S = Fs2 G u v :=
  exists_reach_indep_of_Fs hconn ⟨u, pair_left u v⟩

theorem Fs_congr {n : Nat} {G : SimpleGraph n} {H₁ H₂ : Fin n → Bool}
    (h : ∀ v, H₁ v = H₂ v) : Fs G H₁ = Fs G H₂ := by
  have heq : H₁ = H₂ := funext h
  rw [heq]

private theorem le_foldl_max {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    init ≤ (l.map f).foldl max init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init (f a)) (ih (max init (f a)))

private theorem mem_le_foldl_max {α : Type} (f : α → Nat) (l : List α) (init : Nat)
    {x : α} (hx : x ∈ l) : f x ≤ (l.map f).foldl max init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact Nat.le_trans (Nat.le_max_right init (f x)) (le_foldl_max f t _)
    · exact ih _ ht

private theorem exists_eq_foldl_max {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    (l.map f).foldl max init = init ∨ ∃ x ∈ l, f x = (l.map f).foldl max init := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons]
    rcases ih (max init (f a)) with heq | ⟨x, hx, hfx⟩
    · by_cases hle : init ≤ f a
      · have hm : max init (f a) = f a := Nat.max_eq_right hle
        rw [hm] at heq
        rw [hm]
        exact Or.inr ⟨a, List.mem_cons_self, heq.symm⟩
      · have hm : max init (f a) = init := Nat.max_eq_left (Nat.le_of_not_ge hle)
        rw [hm] at heq
        rw [hm]
        exact Or.inl heq
    · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, hfx⟩

theorem Fs1_le_FsMax {n : Nat} (G : SimpleGraph n) (r : Fin n) :
    Fs1 G r ≤ FsMax G :=
  mem_le_foldl_max (Fs1 G) (List.finRange n) 0 (List.mem_finRange r)

theorem exists_Fs1_eq_FsMax {n : Nat} (G : SimpleGraph n) (hn : 0 < n) :
    ∃ r : Fin n, Fs1 G r = FsMax G := by
  have h := exists_eq_foldl_max (Fs1 G) (List.finRange n) 0
  rcases h with heq | ⟨r, _, hr⟩
  · let r0 : Fin n := ⟨0, hn⟩
    have hle := Fs1_le_FsMax G r0
    rw [FsMax, heq] at hle
    exact ⟨r0, by rw [FsMax, heq]; omega⟩
  · exact ⟨r, hr⟩

/-! ## Induced Subgraph Embeddings and Induced Subgraphs -/

/-- An induced graph embedding `H ↪ G`. -/
structure GraphEmb {m n : Nat} (H : SimpleGraph m) (G : SimpleGraph n) where
  toFun : Fin m → Fin n
  inj : ∀ {a b : Fin m}, toFun a = toFun b → a = b
  map_adj : ∀ {a b : Fin m}, H.adj a b ↔ G.adj (toFun a) (toFun b)

namespace GraphEmb

def id {n : Nat} (G : SimpleGraph n) : GraphEmb G G where
  toFun := fun a => a
  inj := fun h => h
  map_adj := Iff.rfl

def comp {k m n : Nat} {K : SimpleGraph k} {H : SimpleGraph m} {G : SimpleGraph n}
    (e₂ : GraphEmb H G) (e₁ : GraphEmb K H) : GraphEmb K G where
  toFun := fun a => e₂.toFun (e₁.toFun a)
  inj := fun h => e₁.inj (e₂.inj h)
  map_adj := Iff.trans e₁.map_adj e₂.map_adj

/-- Membership predicate of the image of `e` in `Fin n`. -/
def inSet {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (v : Fin n) : Bool :=
  (List.finRange m).any (fun a => decide (e.toFun a = v))

theorem inSet_iff {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (v : Fin n) :
    e.inSet v = true ↔ ∃ a : Fin m, e.toFun a = v := by
  simp [inSet, List.any_eq_true, List.mem_finRange]

@[simp] theorem inSet_toFun {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (a : Fin m) : e.inSet (e.toFun a) = true :=
  (e.inSet_iff _).mpr ⟨a, rfl⟩

/-- Partial inverse of `e.toFun`. -/
def find? {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (v : Fin n) : Option (Fin m) :=
  (List.finRange m).find? (fun a => decide (e.toFun a = v))

theorem find?_eq_some_iff {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (v : Fin n) (a : Fin m) :
    e.find? v = some a ↔ e.toFun a = v := by
  constructor
  · intro h
    have hp := List.find?_some h
    simpa using hp
  · intro h
    have hex : ∃ x ∈ List.finRange m, decide (e.toFun x = v) = true :=
      ⟨a, List.mem_finRange a, by simp [h]⟩
    cases hf : e.find? v with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf a (List.mem_finRange a)
      simp [h] at hnone
    | some b =>
      have hb : e.toFun b = v := by simpa using List.find?_some hf
      have hab : b = a := e.inj (hb.trans h.symm)
      subst hab
      rfl

@[simp] theorem find?_toFun {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (a : Fin m) : e.find? (e.toFun a) = some a :=
  (e.find?_eq_some_iff (e.toFun a) a).mpr rfl

theorem find?_eq_none_iff {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (v : Fin n) :
    e.find? v = none ↔ e.inSet v = false := by
  cases hf : e.find? v with
  | none =>
    simp only [true_iff]
    cases hin : e.inSet v
    · rfl
    · exfalso
      obtain ⟨a, ha⟩ := (e.inSet_iff v).mp hin
      have := (e.find?_eq_some_iff v a).mpr ha
      rw [hf] at this
      contradiction
  | some a =>
    have ha := (e.find?_eq_some_iff v a).mp hf
    have hin : e.inSet v = true := (e.inSet_iff v).mpr ⟨a, ha⟩
    simp [hin]

/-- Restrict a configuration on `Fin n` to `Fin m` along `e`. -/
def pull {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (T : Fin n → Bool) : Fin m → Bool :=
  fun a => T (e.toFun a)

/-- Override `B : Fin n → Bool` on the image of `e` with `S : Fin m → Bool`. -/
def put {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (S : Fin m → Bool) (B : Fin n → Bool) : Fin n → Bool :=
  fun v => match e.find? v with
    | some a => S a
    | none => B v

@[simp] theorem put_toFun {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (S : Fin m → Bool) (B : Fin n → Bool) (a : Fin m) :
    e.put S B (e.toFun a) = S a := by
  simp [put]

theorem put_outside {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (S : Fin m → Bool) (B : Fin n → Bool) {v : Fin n}
    (hv : e.inSet v = false) :
    e.put S B v = B v := by
  have hnone := (e.find?_eq_none_iff v).mpr hv
  simp [put, hnone]

@[simp] theorem pull_put {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (S : Fin m → Bool) (B : Fin n → Bool) :
    e.pull (e.put S B) = S := by
  funext a
  simp [pull]

theorem step_put {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) {S₁ S₂ : Fin m → Bool} (B : Fin n → Bool)
    (hstep : Step H S₁ S₂) :
    StepOn G e.inSet (e.put S₁ B) (e.put S₂ B) := by
  obtain ⟨x, y, z, hxy, hyz, hx, hy, hz, hS₂⟩ := hstep
  refine ⟨e.toFun x, e.toFun y, e.toFun z, e.inSet_toFun x, e.inSet_toFun y, e.inSet_toFun z,
    e.map_adj.mp hxy, e.map_adj.mp hyz, ?_, ?_, ?_, ?_⟩
  · simp [hx]
  · simp [hy]
  · simp [hz]
  · funext v
    cases hf : e.find? v with
    | none =>
      have hv : e.inSet v = false := (e.find?_eq_none_iff v).mp hf
      have hne_x : v ≠ e.toFun x := fun heq => by rw [heq, e.inSet_toFun] at hv; exact Bool.noConfusion hv
      have hne_y : v ≠ e.toFun y := fun heq => by rw [heq, e.inSet_toFun] at hv; exact Bool.noConfusion hv
      have hne_z : v ≠ e.toFun z := fun heq => by rw [heq, e.inSet_toFun] at hv; exact Bool.noConfusion hv
      rw [put_outside e S₂ B hv, moveCfg_other (e.put S₁ B) hne_x hne_y hne_z, put_outside e S₁ B hv]
    | some a =>
      have ha : e.toFun a = v := (e.find?_eq_some_iff v a).mp hf
      subst ha
      rw [put_toFun]
      by_cases hax : a = x
      · subst hax; rw [moveCfg_x, hS₂, moveCfg_x]
      · have hne_x : e.toFun a ≠ e.toFun x := fun heq => hax (e.inj heq)
        by_cases hay : a = y
        · subst hay
          have hxy_ne : x ≠ a := H.ne_of_adj hxy
          rw [moveCfg_y (e.put S₁ B) (fun heq => hxy_ne (e.inj heq)), hS₂, moveCfg_y S₁ hxy_ne]
        · have hne_y : e.toFun a ≠ e.toFun y := fun heq => hay (e.inj heq)
          by_cases haz : a = z
          · subst haz
            have hyz_ne : y ≠ a := H.ne_of_adj hyz
            have hxz_ne : x ≠ a := fun heq => by rw [heq, hz] at hx; exact Bool.noConfusion hx
            rw [moveCfg_z (e.put S₁ B) (fun heq => hxz_ne (e.inj heq)) (fun heq => hyz_ne (e.inj heq)),
                hS₂, moveCfg_z S₁ hxz_ne hyz_ne]
          · have hne_z : e.toFun a ≠ e.toFun z := fun heq => haz (e.inj heq)
            rw [moveCfg_other (e.put S₁ B) hne_x hne_y hne_z, put_toFun, hS₂, moveCfg_other S₁ hax hay haz]

theorem reach_put {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) {S₁ S₂ : Fin m → Bool} (B : Fin n → Bool)
    (hreach : Reach H S₁ S₂) :
    ReachOn G e.inSet (e.put S₁ B) (e.put S₂ B) := by
  induction hreach with
  | refl => exact ReachOn.refl (e.put S₁ B)
  | tail _ hstep ih => exact ReachOn.tail ih (e.step_put B hstep)

theorem stepOn_pull {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) {T₁ T₂ : Fin n → Bool}
    (hstep : StepOn G e.inSet T₁ T₂) :
    Step H (e.pull T₁) (e.pull T₂) := by
  obtain ⟨x, y, z, hxU, hyU, hzU, hxy, hyz, hx, hy, hz, hT₂⟩ := hstep
  obtain ⟨ax, rfl⟩ := (e.inSet_iff x).mp hxU
  obtain ⟨ay, rfl⟩ := (e.inSet_iff y).mp hyU
  obtain ⟨az, rfl⟩ := (e.inSet_iff z).mp hzU
  refine ⟨ax, ay, az, e.map_adj.mpr hxy, e.map_adj.mpr hyz, hx, hy, hz, ?_⟩
  funext a
  simp only [pull, hT₂, moveCfg]
  by_cases hax : a = ax
  · subst hax; simp
  · have hne_x : e.toFun a ≠ e.toFun ax := fun heq => hax (e.inj heq)
    by_cases hay : a = ay
    · subst hay; simp [hax, hne_x]
    · have hne_y : e.toFun a ≠ e.toFun ay := fun heq => hay (e.inj heq)
      by_cases haz : a = az
      · subst haz; simp [hax, hay, hne_x, hne_y]
      · have hne_z : e.toFun a ≠ e.toFun az := fun heq => haz (e.inj heq)
        simp [hax, hay, haz, hne_x, hne_y, hne_z]

theorem reachOn_pull {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) {T₁ T₂ : Fin n → Bool}
    (hreach : ReachOn G e.inSet T₁ T₂) :
    Reach H (e.pull T₁) (e.pull T₂) := by
  induction hreach with
  | refl => exact Reach.refl (e.pull T₁)
  | tail _ hstep ih => exact Reach.tail ih (e.stepOn_pull hstep)

theorem isIndep_pull {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) {T : Fin n → Bool} (hi : IsIndep G T) :
    IsIndep H (e.pull T) := by
  intro a b hab ⟨ha, hb⟩
  exact hi (e.toFun a) (e.toFun b) (e.map_adj.mp hab) ⟨ha, hb⟩

theorem isIndep_put {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) {S : Fin m → Bool} {B : Fin n → Bool}
    (hiS : IsIndep H S)
    (hiB : ∀ u v, e.inSet u = false → e.inSet v = false → G.adj u v → ¬ (B u = true ∧ B v = true))
    (hcross : ∀ u v, e.inSet u = false → B u = true → e.inSet v = true → ¬ G.adj u v) :
    IsIndep G (e.put S B) := by
  intro u v huv ⟨hu, hv⟩
  cases hinU : e.inSet u <;> cases hinV : e.inSet v
  · rw [e.put_outside S B hinU] at hu
    rw [e.put_outside S B hinV] at hv
    exact hiB u v hinU hinV huv ⟨hu, hv⟩
  · rw [e.put_outside S B hinU] at hu
    exact hcross u v hinU hu hinV huv
  · rw [e.put_outside S B hinV] at hv
    exact hcross v u hinV hv hinU (G.symm huv)
  · obtain ⟨a, rfl⟩ := (e.inSet_iff u).mp hinU
    obtain ⟨b, rfl⟩ := (e.inSet_iff v).mp hinV
    rw [put_toFun] at hu hv
    exact hiS a b (e.map_adj.mpr huv) ⟨hu, hv⟩

private theorem countP_map_inj {α β : Type} (f : α → β)
    (q : β → Bool) (l : List α) :
    (l.map f).countP q = l.countP (fun x => q (f x)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.countP_cons, ih]

private theorem countP_filter_eq {α : Type} (r p : α → Bool) (l : List α) :
    (l.filter r).countP p = l.countP (fun x => r x && p x) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hrx : r x <;> cases hpx : p x <;> simp [hrx, hpx, ih]

private theorem countP_subset_nodup {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd1 : l₁.Nodup) (hnd2 : l₂.Nodup)
    (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) (p : α → Bool) :
    l₁.countP p = l₂.countP p := by
  induction l₁ generalizing l₂ with
  | nil =>
    have hl2 : l₂ = [] := by
      cases l₂ with
      | nil => rfl
      | cons a _ => exact absurd ((heq a).mpr List.mem_cons_self) List.not_mem_nil
    rw [hl2]
  | cons a t ih =>
    have ha2 : a ∈ l₂ := (heq a).mp List.mem_cons_self
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd1).2
    have hna : a ∉ t := (List.nodup_cons.mp hnd1).1
    let rest2 := l₂.filter (fun x => !decide (x = a))
    have hnd_rest2 : rest2.Nodup := hnd2.filter _
    have hmem_rest2 : ∀ x, x ∈ t ↔ x ∈ rest2 := by
      intro x
      simp only [rest2, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · intro hxt
        exact ⟨(heq x).mp (List.mem_cons_of_mem a hxt), fun h => hna (h ▸ hxt)⟩
      · rintro ⟨hx2, hxne⟩
        rcases List.mem_cons.mp ((heq x).mpr hx2) with rfl | hxt
        · exact absurd rfl hxne
        · exact hxt
    have hcount_split : l₂.countP p = (if p a then 1 else 0) + rest2.countP p := by
      have hsp := countP_split (fun x => decide (x = a)) p l₂
      have hfilt : rest2.countP p = l₂.countP (fun x => !decide (x = a) && p x) :=
        countP_filter_eq (fun x => !decide (x = a)) p l₂
      have ha_cnt : l₂.countP (fun x => decide (x = a) && p x) = if p a then 1 else 0 := by
        clear ih hmem_rest2 hnd_rest2 hna hnd_t heq hnd1 hfilt hsp rest2
        induction l₂ with
        | nil => simp at ha2
        | cons b bs ih2 =>
          simp only [List.countP_cons]
          rcases List.mem_cons.mp ha2 with rfl | hbs
          · have hnot : a ∉ bs := (List.nodup_cons.mp hnd2).1
            have h0 : bs.countP (fun x => decide (x = a) && p x) = 0 := by
              rw [countP_eq_zero_iff]
              intro x hx
              have hxa : x ≠ a := fun h => hnot (h ▸ hx)
              simp [hxa]
            rw [h0]
            cases hpa : p a <;> simp
          · have hnd_bs : bs.Nodup := (List.nodup_cons.mp hnd2).2
            by_cases hba : b = a
            · subst hba
              have hnot : b ∉ bs := (List.nodup_cons.mp hnd2).1
              exact absurd hbs hnot
            · have : decide (b = a) = false := decide_eq_false hba
              simp [this, ih2 hnd_bs hbs]
      rw [hsp, hfilt, ha_cnt]
    rw [List.countP_cons, hcount_split, ih hnd_t hnd_rest2 hmem_rest2]
    cases p a <;> simp <;> omega

theorem card_pull_eq {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (T : Fin n → Bool) :
    card (e.pull T) = (List.finRange n).countP (fun v => e.inSet v && T v) := by
  have h1 : (List.finRange m).countP (fun a => T (e.toFun a)) =
      ((List.finRange m).map e.toFun).countP T := by
    rw [countP_map_inj e.toFun]
  have hnd_map : ((List.finRange m).map e.toFun).Nodup :=
    List.Pairwise.map e.toFun (fun _ _ hne heq => hne (e.inj heq)) (List.nodup_finRange m)
  have hnd_filt : ((List.finRange n).filter e.inSet).Nodup :=
    (List.nodup_finRange n).filter _
  have heq : ∀ v, v ∈ (List.finRange m).map e.toFun ↔ v ∈ (List.finRange n).filter e.inSet := by
    intro v
    simp only [List.mem_map, List.mem_finRange, true_and, List.mem_filter, e.inSet_iff]
  have h2 := countP_subset_nodup hnd_map hnd_filt heq T
  have h3 : ((List.finRange n).filter e.inSet).countP T =
      (List.finRange n).countP (fun v => e.inSet v && T v) :=
    countP_filter_eq e.inSet T (List.finRange n)
  dsimp only [card]
  unfold pull
  rw [h1, h2, h3]

theorem card_put {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (S : Fin m → Bool) (B : Fin n → Bool) :
    card (e.put S B) = card S + (List.finRange n).countP (fun v => !e.inSet v && B v) := by
  have hsplit := card_split e.inSet (e.put S B)
  have h1 : (List.finRange n).countP (fun v => e.inSet v && e.put S B v) = card S := by
    have := e.card_pull_eq (e.put S B)
    rw [e.pull_put] at this
    exact this.symm
  have h2 : (List.finRange n).countP (fun v => !e.inSet v && e.put S B v) =
      (List.finRange n).countP (fun v => !e.inSet v && B v) := by
    apply countP_congr
    intro v _
    cases hin : e.inSet v
    · simp [e.put_outside S B hin]
    · simp
  omega

theorem alpha_le_of_emb {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) : alpha H ≤ alpha G := by
  obtain ⟨S, hS, hcard⟩ := exists_indep_of_alpha H
  have hind : IsIndep G (e.put S (fun _ => false)) := by
    apply e.isIndep_put hS
    · intro _ _ _ _ _ ⟨hu, _⟩; exact Bool.noConfusion hu
    · intro _ _ _ hu _ _; exact Bool.noConfusion hu
  have hc : card (e.put S (fun _ => false)) = card S := by
    rw [e.card_put]
    have h0 : (List.finRange n).countP (fun v => !e.inSet v && false) = 0 := by
      simp
    omega
  rw [← hcard, ← hc]
  exact le_alpha_of_indep hind

theorem alpha_eq_of_surj {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (hsurj : ∀ v, e.inSet v = true) : alpha H = alpha G := by
  apply Nat.le_antisymm (e.alpha_le_of_emb)
  obtain ⟨T, hT, hcard⟩ := exists_indep_of_alpha G
  have hind : IsIndep H (e.pull T) := e.isIndep_pull hT
  have hc : card (e.pull T) = card T := by
    rw [e.card_pull_eq]
    exact countP_congr (fun v _ => by simp [hsurj v])
  rw [← hcard, ← hc]
  exact le_alpha_of_indep hind

theorem connected_of_surj {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (hsurj : ∀ v, e.inSet v = true) (hH : Connected H) :
    Connected G := by
  intro u v
  obtain ⟨a, rfl⟩ := (e.inSet_iff u).mp (hsurj u)
  obtain ⟨b, rfl⟩ := (e.inSet_iff v).mp (hsurj v)
  obtain ⟨p⟩ := hH a b
  refine ⟨?_⟩
  induction p with
  | nil x => exact Walk.nil (e.toFun x)
  | cons hadj _ ih => exact Walk.cons (e.map_adj.mp hadj) ih

theorem Fs_eq_of_surj {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (hsurj : ∀ v, e.inSet v = true)
    (holeH : Fin m → Bool) (holeG : Fin n → Bool)
    (hhole : ∀ a, holeG (e.toFun a) = holeH a) :
    Fs H holeH = Fs G holeG := by
  apply Nat.le_antisymm
  · by_cases hex : ∃ S, Reach H (initCfg holeH) S ∧ IsIndep H S
    · apply Fs_le_of_forall hex
      intro S hr hi
      have hreach : Reach G (e.put (initCfg holeH) (fun _ => false))
          (e.put S (fun _ => false)) := (e.reach_put _ hr).toReach
      have hinit : e.put (initCfg holeH) (fun _ => false) = initCfg holeG := by
        funext v
        obtain ⟨a, rfl⟩ := (e.inSet_iff v).mp (hsurj v)
        simp [initCfg, hhole a]
      rw [hinit] at hreach
      have hind : IsIndep G (e.put S (fun _ => false)) := by
        apply e.isIndep_put hi
        · intro _ _ _ _ _ ⟨hu, _⟩; exact Bool.noConfusion hu
        · intro _ _ _ hu _ _; exact Bool.noConfusion hu
      have hc : card (e.put S (fun _ => false)) = card S := by
        rw [e.card_put]
        have h0 : (List.finRange n).countP (fun v => !e.inSet v && false) = 0 := by
          simp
        omega
      rw [← hc]
      exact le_Fs_of_reach_indep hreach hind
    · have h0 : Fs H holeH = 0 := by
        exact Classical.byContradiction fun hne =>
          let hlt : 0 < Fs H holeH := Nat.pos_of_ne_zero hne
          let ⟨S, ⟨hr, hi⟩, _⟩ := exists_of_maxCardAux_pos _ hlt
          hex ⟨S, hr, hi⟩
      rw [h0]
      exact Nat.zero_le _
  · by_cases hex : ∃ T, Reach G (initCfg holeG) T ∧ IsIndep G T
    · apply Fs_le_of_forall hex
      intro T hr hi
      have hreachOn : ReachOn G e.inSet (initCfg holeG) T := by
        clear hi
        induction hr with
        | refl => exact ReachOn.refl (initCfg holeG)
        | tail _ hstep ih =>
          obtain ⟨x, y, z, hxy, hyz, hx, hy, hz, hS'⟩ := hstep
          exact ReachOn.tail ih ⟨x, y, z, hsurj x, hsurj y, hsurj z, hxy, hyz, hx, hy, hz, hS'⟩
      have hreach := e.reachOn_pull hreachOn
      have hinit : e.pull (initCfg holeG) = initCfg holeH := by
        funext a
        simp [pull, initCfg, hhole a]
      rw [hinit] at hreach
      have hind := e.isIndep_pull hi
      have hc : card (e.pull T) = card T := by
        rw [e.card_pull_eq]
        exact countP_congr (fun v _ => by simp [hsurj v])
      rw [← hc]
      exact le_Fs_of_reach_indep hreach hind
    · have h0 : Fs G holeG = 0 := by
        exact Classical.byContradiction fun hne =>
          let hlt : 0 < Fs G holeG := Nat.pos_of_ne_zero hne
          let ⟨T, ⟨hr, hi⟩, _⟩ := exists_of_maxCardAux_pos _ hlt
          hex ⟨T, hr, hi⟩
      rw [h0]
      exact Nat.zero_le _

theorem Fs1_eq_of_surj {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (hsurj : ∀ v, e.inSet v = true) (a : Fin m) :
    Fs1 H a = Fs1 G (e.toFun a) := by
  apply e.Fs_eq_of_surj hsurj
  intro b
  by_cases hba : b = a
  · subst hba; simp
  · have hne : e.toFun b ≠ e.toFun a := fun heq => hba (e.inj heq)
    simp [singleton_ne hba, singleton_ne hne]

theorem Fs2_eq_of_surj {m n : Nat} {H : SimpleGraph m} {G : SimpleGraph n}
    (e : GraphEmb H G) (hsurj : ∀ v, e.inSet v = true) (a b : Fin m) :
    Fs2 H a b = Fs2 G (e.toFun a) (e.toFun b) := by
  apply e.Fs_eq_of_surj hsurj
  intro c
  by_cases hca : c = a
  · subst hca; simp
  · by_cases hcb : c = b
    · subst hcb; simp
    · have hne_a : e.toFun c ≠ e.toFun a := fun heq => hca (e.inj heq)
      have hne_b : e.toFun c ≠ e.toFun b := fun heq => hcb (e.inj heq)
      simp [pair_ne hca hcb, pair_ne hne_a hne_b]

end GraphEmb

/-! ## Induced Subgraph on `U : Fin n → Bool` -/

/-- List of vertices in `Fin n` satisfying `U v = true`. -/
def vertsOf {n : Nat} (U : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter U

theorem nodup_vertsOf {n : Nat} (U : Fin n → Bool) : (vertsOf U).Nodup :=
  (List.nodup_finRange n).filter U

theorem mem_vertsOf {n : Nat} {U : Fin n → Bool} {v : Fin n} :
    v ∈ vertsOf U ↔ U v = true := by
  simp [vertsOf, List.mem_filter, List.mem_finRange]

theorem vertsOf_length_eq_countP {n : Nat} (U : Fin n → Bool) :
    (vertsOf U).length = (List.finRange n).countP U := by
  simp [vertsOf, List.countP_eq_length_filter]

theorem vertsOf_length_le {n : Nat} (U : Fin n → Bool) : (vertsOf U).length ≤ n := by
  rw [vertsOf_length_eq_countP]
  exact card_le U

theorem vertsOf_length_lt {n : Nat} {U : Fin n → Bool} (h : ∃ v, U v = false) :
    (vertsOf U).length < n := by
  rw [vertsOf_length_eq_countP]
  exact card_lt_of_exists_false h

/-- Induced subgraph of `G` on `U : Fin n → Bool`. -/
def induceGraph {n : Nat} (G : SimpleGraph n) (U : Fin n → Bool) :
    SimpleGraph (vertsOf U).length where
  adj a b := G.adj ((vertsOf U)[a]) ((vertsOf U)[b])
  symm h := G.symm h
  loopless a := G.loopless _
  decAdj a b := G.decAdj _ _

private theorem nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i] = l[j] → i = j
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | x :: xs, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
    exfalso
    have hnot : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hmem : (x :: xs)[j + 1] ∈ xs := List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
    change x = (x :: xs)[j + 1] at heq
    exact hnot (heq ▸ hmem)
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
    exfalso
    have hnot : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hmem : (x :: xs)[i + 1] ∈ xs := List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
    change (x :: xs)[i + 1] = x at heq
    exact hnot (heq.symm ▸ hmem)
  | x :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hsub := nodup_getElem_inj hnd_xs (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq
    exact congrArg Nat.succ hsub

/-- Canonical induced embedding of `induceGraph G U` into `G`. -/
def induceEmb {n : Nat} (G : SimpleGraph n) (U : Fin n → Bool) :
    GraphEmb (induceGraph G U) G where
  toFun a := (vertsOf U)[a]
  inj {a b} h := Fin.ext (nodup_getElem_inj (nodup_vertsOf U) a.isLt b.isLt h)
  map_adj := Iff.rfl

@[simp] theorem induceEmb_inSet {n : Nat} (G : SimpleGraph n) (U : Fin n → Bool) (v : Fin n) :
    (induceEmb G U).inSet v = U v := by
  cases hUv : U v
  · rw [Bool.eq_false_iff]
    intro hin
    obtain ⟨a, ha⟩ := ((induceEmb G U).inSet_iff v).mp hin
    have hmem : v ∈ vertsOf U := by
      rw [← ha]
      exact List.getElem_mem a.isLt
    have := mem_vertsOf.mp hmem
    rw [hUv] at this
    exact Bool.noConfusion this
  · rw [(induceEmb G U).inSet_iff]
    have hmem : v ∈ vertsOf U := mem_vertsOf.mpr hUv
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨i, hi⟩, hget⟩

theorem exists_induceEmb_toFun {n : Nat} (G : SimpleGraph n) {U : Fin n → Bool} {v : Fin n}
    (hv : U v = true) :
    ∃ a : Fin (vertsOf U).length, (induceEmb G U).toFun a = v := by
  rw [← (induceEmb G U).inSet_iff, induceEmb_inSet]
  exact hv

theorem induceEmb_toFun_mem {n : Nat} (G : SimpleGraph n) (U : Fin n → Bool)
    (a : Fin (vertsOf U).length) :
    U ((induceEmb G U).toFun a) = true := by
  rw [← induceEmb_inSet G U]
  exact (induceEmb G U).inSet_toFun a

theorem induceGraph_connected_of_walkOn {n : Nat} (G : SimpleGraph n) (U : Fin n → Bool)
    (h : ∀ u v, U u = true → U v = true → Nonempty (WalkOn G U u v)) :
    Connected (induceGraph G U) := by
  intro a b
  let e := induceEmb G U
  have ha : U (e.toFun a) = true := induceEmb_toFun_mem G U a
  have hb : U (e.toFun b) = true := induceEmb_toFun_mem G U b
  obtain ⟨w⟩ := h (e.toFun a) (e.toFun b) ha hb
  suffices ∀ {u v : Fin n} (p : WalkOn G U u v) (au bv : Fin (vertsOf U).length),
      e.toFun au = u → e.toFun bv = v → Nonempty (Walk (induceGraph G U) au bv) by
    exact this w a b rfl rfl
  intro u v p
  induction p with
  | nil _ =>
    intro au bv hau hbv
    have : au = bv := e.inj (hau.trans hbv.symm)
    subst this
    exact ⟨Walk.nil au⟩
  | @cons x y z _ hxy _ ih =>
    intro ax az hax haz
    have hyU : U y = true := by
      cases ‹WalkOn G U y z› with
      | nil hy => exact hy
      | cons hy _ _ => exact hy
    obtain ⟨ay, hay⟩ := exists_induceEmb_toFun G hyU
    obtain ⟨ihw⟩ := ih ay az hay haz
    have hadj : (induceGraph G U).adj ax ay := by
      rw [e.map_adj, hax, hay]
      exact hxy
    exact ⟨Walk.cons hadj ihw⟩

/-! ## Disjoint-Component Union Lemma -/

/-- A component together with an embedding into `G` and a reachable independent target. -/
structure CompData {n : Nat} (G : SimpleGraph n) where
  m : Nat
  graph : SimpleGraph m
  emb : GraphEmb graph G
  hole : Fin m → Bool
  target : Fin m → Bool
  reach : Reach graph (initCfg hole) target
  indep : IsIndep graph target

/-- Predicate saying `v` belongs to at least one component in `comps`. -/
def inAnyComp {n : Nat} {G : SimpleGraph n} (comps : List (CompData G)) (v : Fin n) : Bool :=
  comps.any (fun c => c.emb.inSet v)

@[simp] theorem inAnyComp_nil {n : Nat} {G : SimpleGraph n} (v : Fin n) :
    inAnyComp (G := G) [] v = false := rfl

@[simp] theorem inAnyComp_cons {n : Nat} {G : SimpleGraph n}
    (c : CompData G) (rest : List (CompData G)) (v : Fin n) :
    inAnyComp (c :: rest) v = (c.emb.inSet v || inAnyComp rest v) := rfl

/-- Pairwise disjointness and non-adjacency across a list of `CompData`. -/
inductive CompListValid {n : Nat} {G : SimpleGraph n} : List (CompData G) → Prop where
  | nil : CompListValid []
  | cons {c : CompData G} {rest : List (CompData G)} :
      (∀ v, c.emb.inSet v = true → inAnyComp rest v = false) →
      (∀ u v, c.emb.inSet u = true → inAnyComp rest v = true → ¬ G.adj u v) →
      CompListValid rest →
      CompListValid (c :: rest)

theorem combine_components {n : Nat} {G : SimpleGraph n}
    (S : Fin n → Bool) (comps : List (CompData G))
    (hvalid : CompListValid comps)
    (hmatch : ∀ c ∈ comps, ∀ a : Fin c.m, S (c.emb.toFun a) = !(c.hole a))
    (hindOut : ∀ u v, inAnyComp comps u = false → inAnyComp comps v = false →
      G.adj u v → ¬ (S u = true ∧ S v = true))
    (hcrossOut : ∀ u v, inAnyComp comps u = false → S u = true →
      inAnyComp comps v = true → ¬ G.adj u v) :
    ∃ S' : Fin n → Bool,
      Reach G S S' ∧
      IsIndep G S' ∧
      card S' = (List.finRange n).countP (fun v => !inAnyComp comps v && S v) +
                sumNat (comps.map (fun c => card c.target)) := by
  induction comps generalizing S with
  | nil =>
    refine ⟨S, Reach.refl S, ?_, ?_⟩
    · intro u v huv ⟨hu, hv⟩
      exact hindOut u v rfl rfl huv ⟨hu, hv⟩
    · simp [card]
  | cons c rest ih =>
    cases hvalid with
    | cons hdisj hnoEdge hrestValid =>
      let S₁ : Fin n → Bool := c.emb.put c.target S
      have hputInit : c.emb.put (initCfg c.hole) S = S := by
        funext v
        cases hf : c.emb.find? v with
        | none =>
          have hv : c.emb.inSet v = false := (c.emb.find?_eq_none_iff v).mp hf
          exact c.emb.put_outside _ _ hv
        | some a =>
          have ha := (c.emb.find?_eq_some_iff v a).mp hf
          subst ha
          rw [GraphEmb.put_toFun]
          exact (hmatch c List.mem_cons_self a).symm
      have hreach1 : Reach G S S₁ := by
        have hr := (c.emb.reach_put S c.reach).toReach
        rw [hputInit] at hr
        exact hr
      have hmatchRest : ∀ d ∈ rest, ∀ a : Fin d.m, S₁ (d.emb.toFun a) = !(d.hole a) := by
        intro d hd a
        have hinc : c.emb.inSet (d.emb.toFun a) = false := by
          cases hin : c.emb.inSet (d.emb.toFun a)
          · rfl
          · exfalso
            have hinRest : inAnyComp rest (d.emb.toFun a) = true := by
              simp only [inAnyComp, List.any_eq_true]
              exact ⟨d, hd, d.emb.inSet_toFun a⟩
            have hfalse := hdisj (d.emb.toFun a) hin
            rw [hinRest] at hfalse
            exact Bool.noConfusion hfalse
        dsimp [S₁]
        rw [GraphEmb.put_outside c.emb c.target S hinc]
        exact hmatch d (List.mem_cons_of_mem c hd) a
      have hindOutRest : ∀ u v, inAnyComp rest u = false → inAnyComp rest v = false →
          G.adj u v → ¬ (S₁ u = true ∧ S₁ v = true) := by
        intro u v huRest hvRest huv ⟨hu1, hv1⟩
        dsimp [S₁] at hu1 hv1
        cases huC : c.emb.inSet u <;> cases hvC : c.emb.inSet v
        · rw [GraphEmb.put_outside c.emb c.target S huC] at hu1
          rw [GraphEmb.put_outside c.emb c.target S hvC] at hv1
          have huAll : inAnyComp (c :: rest) u = false := by simp [huC, huRest]
          have hvAll : inAnyComp (c :: rest) v = false := by simp [hvC, hvRest]
          exact hindOut u v huAll hvAll huv ⟨hu1, hv1⟩
        · rw [GraphEmb.put_outside c.emb c.target S huC] at hu1
          have huAll : inAnyComp (c :: rest) u = false := by simp [huC, huRest]
          have hvAll : inAnyComp (c :: rest) v = true := by simp [hvC]
          exact hcrossOut u v huAll hu1 hvAll huv
        · rw [GraphEmb.put_outside c.emb c.target S hvC] at hv1
          have hvAll : inAnyComp (c :: rest) v = false := by simp [hvC, hvRest]
          have huAll : inAnyComp (c :: rest) u = true := by simp [huC]
          exact hcrossOut v u hvAll hv1 huAll (G.symm huv)
        · obtain ⟨au, rfl⟩ := (c.emb.inSet_iff u).mp huC
          obtain ⟨av, rfl⟩ := (c.emb.inSet_iff v).mp hvC
          rw [GraphEmb.put_toFun] at hu1 hv1
          exact c.indep au av (c.emb.map_adj.mpr huv) ⟨hu1, hv1⟩
      have hcrossOutRest : ∀ u v, inAnyComp rest u = false → S₁ u = true →
          inAnyComp rest v = true → ¬ G.adj u v := by
        intro u v huRest hu1 hvRest huv
        dsimp [S₁] at hu1
        cases huC : c.emb.inSet u
        · rw [GraphEmb.put_outside c.emb c.target S huC] at hu1
          have huAll : inAnyComp (c :: rest) u = false := by simp [huC, huRest]
          have hvAll : inAnyComp (c :: rest) v = true := by simp [hvRest]
          exact hcrossOut u v huAll hu1 hvAll huv
        · exact hnoEdge u v huC hvRest huv
      obtain ⟨S', hreach2, hindep', hcard'⟩ :=
        ih S₁ hrestValid hmatchRest hindOutRest hcrossOutRest
      refine ⟨S', hreach1.trans hreach2, hindep', ?_⟩
      rw [hcard']
      have hsplit : (List.finRange n).countP (fun v => !inAnyComp rest v && S₁ v) =
          (List.finRange n).countP (fun v => !inAnyComp (c :: rest) v && S v) + card c.target := by
        have hsp := countP_split c.emb.inSet (fun v => !inAnyComp rest v && S₁ v) (List.finRange n)
        have h1 : (List.finRange n).countP (fun v => c.emb.inSet v && (!inAnyComp rest v && S₁ v)) =
            card c.target := by
          have hcongr : (List.finRange n).countP (fun v => c.emb.inSet v && (!inAnyComp rest v && S₁ v)) =
              (List.finRange n).countP (fun v => c.emb.inSet v && S₁ v) := by
            apply countP_congr
            intro v _
            cases hinc : c.emb.inSet v
            · simp
            · simp [hdisj v hinc]
          rw [hcongr, ← c.emb.card_pull_eq S₁]
          simp [S₁]
        have h2 : (List.finRange n).countP (fun v => !c.emb.inSet v && (!inAnyComp rest v && S₁ v)) =
            (List.finRange n).countP (fun v => !inAnyComp (c :: rest) v && S v) := by
          apply countP_congr
          intro v _
          cases hinc : c.emb.inSet v
          · simp [GraphEmb.put_outside c.emb c.target S hinc, S₁, hinc]
          · simp [hinc]
        omega
      simp only [List.map_cons, sumNat_cons]
      omega

theorem le_Fs_of_combine {n : Nat} {G : SimpleGraph n}
    {H S : Fin n → Bool} (hinit : Reach G (initCfg H) S)
    (comps : List (CompData G))
    (hvalid : CompListValid comps)
    (hmatch : ∀ c ∈ comps, ∀ a : Fin c.m, S (c.emb.toFun a) = !(c.hole a))
    (hindOut : ∀ u v, inAnyComp comps u = false → inAnyComp comps v = false →
      G.adj u v → ¬ (S u = true ∧ S v = true))
    (hcrossOut : ∀ u v, inAnyComp comps u = false → S u = true →
      inAnyComp comps v = true → ¬ G.adj u v) :
    (List.finRange n).countP (fun v => !inAnyComp comps v && S v) +
      sumNat (comps.map (fun c => card c.target)) ≤ Fs G H := by
  obtain ⟨S', hreach, hindep, hcard⟩ :=
    combine_components S comps hvalid hmatch hindOut hcrossOut
  rw [← hcard]
  exact le_Fs_of_reach_indep (hinit.trans hreach) hindep

theorem countP_singleton_eq_one {n : Nat} (r : Fin n) :
    (List.finRange n).countP (fun v => decide (v = r)) = 1 := by
  rw [List.countP_eq_length_filter]
  have hnd := (List.nodup_finRange n).filter (fun v => decide (v = r))
  have hmem : r ∈ (List.finRange n).filter (fun v => decide (v = r)) := by
    simp [List.mem_filter, List.mem_finRange]
  cases hf : (List.finRange n).filter (fun v => decide (v = r)) with
  | nil => rw [hf] at hmem; simp at hmem
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b _ =>
      rw [hf] at hnd
      have ha : a = r := by
        have := List.mem_filter.mp (hf ▸ List.mem_cons_self)
        simpa using this.2
      have hb : b = r := by
        have := List.mem_filter.mp (hf ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        simpa using this.2
      exact absurd (ha.trans hb.symm)
        (fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self))

theorem countP_disjoint_or {α : Type} (p q s : α → Bool) (l : List α)
    (hdisj : ∀ x ∈ l, ¬ (p x = true ∧ q x = true)) :
    l.countP (fun x => (p x || q x) && s x) =
      l.countP (fun x => p x && s x) + l.countP (fun x => q x && s x) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    have hda := hdisj a List.mem_cons_self
    have iht := ih (fun x hx => hdisj x (List.mem_cons_of_mem a hx))
    cases hpa : p a <;> cases hqa : q a <;> cases hsa : s a
    · simp [iht]
    · simp [iht]
    · simp [iht]
    · simp [iht]; omega
    · simp [iht]
    · simp [iht]; omega
    · exact absurd ⟨hpa, hqa⟩ hda
    · exact absurd ⟨hpa, hqa⟩ hda

end Problem13
