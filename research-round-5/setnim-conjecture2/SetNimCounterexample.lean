import Mathlib

/-!
# A counterexample to Conjecture 2 of Kadam--Dufour--Heubach

Source: arXiv:2604.02587v1, Section 8, page 29.
All games below use exactly the legal-move convention of Definition 1.1:
only stacks in one chosen maximal move set may decrease, at least one stack
strictly decreases, and the last player to move wins.
-/

namespace SetNim

abbrev Position (n : ℕ) := Fin n → ℕ

structure Game (n : ℕ) where
  moves : Finset (Finset (Fin n))
  moves_nonempty : moves.Nonempty
  cover : ∀ i, ∃ A ∈ moves, i ∈ A
  maximal : ∀ A ∈ moves, ∀ B ∈ moves, A ⊆ B → A = B

structure Move {n : ℕ} (G : Game n) (p q : Position n) : Prop where
  play : ∃ A ∈ G.moves, ∀ i, q i ≠ p i → i ∈ A
  le : ∀ i, q i ≤ p i
  ne : q ≠ p

def weight {n : ℕ} (p : Position n) : ℕ := ∑ i, p i

theorem Move.weight_lt {n : ℕ} {G : Game n} {p q : Position n} (h : Move G p q) :
    weight q < weight p := by
  apply Finset.sum_lt_sum
  · intro i _
    exact h.le i
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h.ne
    exact ⟨i, Finset.mem_univ i, lt_of_le_of_ne (h.le i) hi⟩

/-- Previous-player (P) positions, by well-founded recursion on legal moves. -/
def IsP {n : ℕ} (G : Game n) (p : Position n) : Prop :=
  ∀ q, (h : Move G p q) → ¬ IsP G q
termination_by weight p
decreasing_by exact h.weight_lt

@[simp] theorem isP_iff {n : ℕ} (G : Game n) (p : Position n) :
    IsP G p ↔ ∀ q, Move G p q → ¬ IsP G q := by
  rw [IsP]

theorem isP_iff_of_candidate {n : ℕ} (G : Game n) (Q : Position n → Prop)
    (no_move : ∀ p, Q p → ∀ q, Move G p q → ¬ Q q)
    (winning_move : ∀ p, ¬ Q p → ∃ q, Move G p q ∧ Q q) (p : Position n) :
    IsP G p ↔ Q p := by
  induction hw : weight p using Nat.strong_induction_on generalizing p with
  | h w ih =>
    constructor
    · intro hp
      by_contra hQ
      obtain ⟨q, hmove, hq⟩ := winning_move p hQ
      exact (isP_iff G p).mp hp q hmove ((ih (weight q) (by have := hmove.weight_lt; omega) q rfl).mpr hq)
    · intro hp
      rw [isP_iff]
      intro q hmove hPq
      exact no_move p hp q hmove ((ih (weight q) (by have := hmove.weight_lt; omega) q rfl).mp hPq)

theorem not_isP_iff {n : ℕ} (G : Game n) (p : Position n) :
    ¬ IsP G p ↔ ∃ q, Move G p q ∧ IsP G q := by
  rw [isP_iff]
  push_neg
  rfl

/-- Definition 3.1, with the original integer coefficient and nonnegativity condition. -/
def Invariant {n : ℕ} (G : Game n) (z : Position n) : Prop :=
  ∀ p : Position n, ∀ c : ℤ,
    (∀ i, 0 ≤ (p i : ℤ) + c * (z i : ℤ)) →
    (IsP G p ↔ IsP G (fun i => ((p i : ℤ) + c * (z i : ℤ)).toNat))

def ZeroOne {n : ℕ} (z : Position n) : Prop := ∀ i, z i = 0 ∨ z i = 1

theorem Move.single {n : ℕ} {G : Game n} {p : Position n} {j : Fin n} {v : ℕ}
    (hv : v < p j) (hj : ∃ A ∈ G.moves, j ∈ A) :
    Move G p (Function.update p j v) := by
  obtain ⟨A, hA, hjA⟩ := hj
  refine ⟨⟨A, hA, ?_⟩, ?_, ?_⟩
  · intro i hi
    by_cases hij : i = j
    · simpa [hij] using hjA
    · simp [Function.update_apply, hij] at hi
  · intro i
    by_cases hij : i = j
    · subst i
      simp [Function.update_apply, Nat.le_of_lt hv]
    · simp [Function.update_apply, hij]
  · intro heq
    have := congrFun heq j
    simp [Function.update_apply] at this
    omega

def nim3 : Game 3 where
  moves := {{0}, {1}, {2}}
  moves_nonempty := by decide
  cover := by decide
  maximal := by decide

/-- The useful one-pile form of the standard three-pile Nim winning move. -/
theorem nim3_winning_move (a b c : ℕ) (h : a ^^^ b ^^^ c ≠ 0) :
    b ^^^ c < a ∨ a ^^^ c < b ∨ a ^^^ b < c := by
  have hpos : 0 < a ^^^ b ^^^ c := Nat.pos_of_ne_zero h
  by_cases hab : a ^^^ b < c
  · exact Or.inr (Or.inr hab)
  · have hcb : c < a ^^^ b := lt_of_le_of_ne (Nat.le_of_not_gt hab) (by
      intro heq
      apply h
      rw [← heq, Nat.xor_self])
    rcases Nat.lt_xor_cases hcb with ha | hb
    · exact Or.inl (by simpa [Nat.xor_comm] using ha)
    · exact Or.inr (Or.inl (by simpa [Nat.xor_comm] using hb))

/-- A P-position cannot reach another P-position by changing one pile. -/
theorem xor_eq_of_single_change {a b c a' : ℕ}
    (h : a ^^^ b ^^^ c = 0) (h' : a' ^^^ b ^^^ c = 0) : a = a' := by
  have heq : a ^^^ (b ^^^ c) = a' ^^^ (b ^^^ c) := by
    rw [← Nat.xor_assoc, ← Nat.xor_assoc, h, h']
  exact Nat.xor_left_inj.mp heq

/-- Three-pile Nim: P iff the bitwise xor is zero. -/
theorem isP_nim3 (p : Position 3) : IsP nim3 p ↔ p 0 ^^^ p 1 ^^^ p 2 = 0 := by
  apply isP_iff_of_candidate nim3 (fun p => p 0 ^^^ p 1 ^^^ p 2 = 0)
  · intro p hp q hq hxq
    obtain ⟨A, hA, hsub⟩ := hq.play
    simp [nim3] at hA
    rcases hA with rfl | rfl | rfl
    · have h1 : q 1 = p 1 := by
        by_contra hh
        have := hsub 1 hh
        simp at this
      have h2 : q 2 = p 2 := by
        by_contra hh
        have := hsub 2 hh
        simp at this
      have heq : q 0 = p 0 := by
        apply xor_eq_of_single_change hxq
        simpa [h1, h2] using hp
      apply hq.ne
      funext i
      fin_cases i
      · exact heq
      · exact h1
      · exact h2
    · have h0 : q 0 = p 0 := by
        by_contra hh
        have := hsub 0 hh
        simp at this
      have h2 : q 2 = p 2 := by
        by_contra hh
        have := hsub 2 hh
        simp at this
      have heq : q 1 = p 1 := by
        symm
        apply xor_eq_of_single_change (a := p 1) (b := p 0) (c := p 2) (a' := q 1)
        · simpa [h0, Nat.xor_comm, Nat.xor_left_comm, Nat.xor_assoc] using hp
        · simpa [h0, h2, Nat.xor_comm, Nat.xor_left_comm, Nat.xor_assoc] using hxq
      apply hq.ne
      funext i
      fin_cases i
      · exact h0
      · exact heq
      · exact h2
    · have h0 : q 0 = p 0 := by
        by_contra hh
        have := hsub 0 hh
        simp at this
      have h1 : q 1 = p 1 := by
        by_contra hh
        have := hsub 1 hh
        simp at this
      have heq : q 2 = p 2 := by
        symm
        apply xor_eq_of_single_change (a := p 2) (b := p 0) (c := p 1) (a' := q 2)
        · simpa [h0, Nat.xor_comm, Nat.xor_left_comm, Nat.xor_assoc] using hp
        · simpa [h0, h1, Nat.xor_comm, Nat.xor_left_comm, Nat.xor_assoc] using hxq
      apply hq.ne
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact heq
  · intro p hp
    have hw := nim3_winning_move (p 0) (p 1) (p 2) hp
    rcases hw with h | h | h
    · refine ⟨Function.update p 0 (p 1 ^^^ p 2), Move.single h ⟨{0}, by decide, by simp⟩, ?_⟩
      simp [Nat.xor_assoc, Nat.xor_xor_cancel_left]
    · refine ⟨Function.update p 1 (p 0 ^^^ p 2), Move.single h ⟨{1}, by decide, by simp⟩, ?_⟩
      simp [Nat.xor_comm, Nat.xor_left_comm, Nat.xor_assoc]
    · refine ⟨Function.update p 2 (p 0 ^^^ p 1), Move.single h ⟨{2}, by decide, by simp⟩, ?_⟩
      simp [Nat.xor_assoc]



/-- The original stacks of the doubling construction, at coordinates 1,...,m. -/
def old (m : ℕ) : Fin m ↪ Fin (m + 2) := (Fin.succEmb m).trans Fin.castSuccEmb

@[simp] theorem old_val (m : ℕ) (i : Fin m) : (old m i : ℕ) = i + 1 := rfl
@[simp] theorem old_ne_zero (m : ℕ) (i : Fin m) : old m i ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp at this
@[simp] theorem zero_ne_old (m : ℕ) (i : Fin m) : 0 ≠ old m i := (old_ne_zero m i).symm
@[simp] theorem old_ne_last (m : ℕ) (i : Fin m) : old m i ≠ Fin.last (m + 1) := by
  intro h
  have := congrArg Fin.val h
  simp at this
  have hi := i.isLt
  omega
@[simp] theorem last_ne_old (m : ℕ) (i : Fin m) : Fin.last (m + 1) ≠ old m i :=
  (old_ne_last m i).symm

@[simp] theorem old_eq_castSucc_succ (m : ℕ) (i : Fin m) :
    old m i = i.castSucc.succ := Fin.castSucc_succ i

@[simp] theorem update_zero_old {m : ℕ} (p : Position (m + 2)) (v : ℕ) (i : Fin m) :
    Function.update p 0 v (old m i) = p (old m i) := by simp [Function.update_apply]

@[simp] theorem update_last_old {m : ℕ} (p : Position (m + 2)) (v : ℕ) (i : Fin m) :
    Function.update p (Fin.last (m + 1)) v (old m i) = p (old m i) := by
  simp [Function.update_apply]

/-- Add two coordinated stacks 0 and m+1 to any nonempty SetNim game. -/
def double {m : ℕ} (H : Game m) : Game (m + 2) where
  moves := (H.moves.image fun B => insert 0 (B.image (old m))) ∪
    (H.moves.image fun B => insert (Fin.last (m + 1)) (B.image (old m)))
  moves_nonempty := by
    obtain ⟨B, hB⟩ := H.moves_nonempty
    refine ⟨insert 0 (B.image (old m)), ?_⟩
    simp only [Finset.mem_union, Finset.mem_image]
    exact Or.inl ⟨B, hB, rfl⟩
  cover := by
    intro i
    obtain ⟨B, hB⟩ := H.moves_nonempty
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨insert 0 (B.image (old m)), ?_, Finset.mem_insert_self _ _⟩
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl ⟨B, hB, rfl⟩
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · refine ⟨insert (Fin.last (m + 1)) (B.image (old m)), ?_, Finset.mem_insert_self _ _⟩
        simp only [Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨B, hB, rfl⟩
      · obtain ⟨C, hC, hkC⟩ := H.cover k
        refine ⟨insert 0 (C.image (old m)), ?_, ?_⟩
        · simp only [Finset.mem_union, Finset.mem_image]
          exact Or.inl ⟨C, hC, rfl⟩
        · apply Finset.mem_insert_of_mem
          exact Finset.mem_image.mpr ⟨k, hkC, Fin.succ_castSucc k⟩
  maximal := by
    intro A hA C hC hsub
    simp only [Finset.mem_union, Finset.mem_image] at hA hC
    rcases hA with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩ <;>
      rcases hC with ⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩
    · have hBD : B = D := H.maximal B hB D hD (by
        intro i hi
        have hi' := hsub (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
        simp only [Finset.mem_insert, Finset.mem_image] at hi'
        rcases hi' with hbad | ⟨j, hj, hji⟩
        · exact False.elim (old_ne_zero m i hbad)
        · exact (old m).injective hji ▸ hj)
      rw [hBD]
    · have h0 := hsub (Finset.mem_insert_self 0 (B.image (old m)))
      simp at h0
    · have h0 := hsub (Finset.mem_insert_self (Fin.last (m + 1)) (B.image (old m)))
      simp at h0
    · have hBD : B = D := H.maximal B hB D hD (by
        intro i hi
        have hi' := hsub (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
        simp only [Finset.mem_insert, Finset.mem_image] at hi'
        rcases hi' with hbad | ⟨j, hj, hji⟩
        · exact False.elim (old_ne_last m i hbad)
        · exact (old m).injective hji ▸ hj)
      rw [hBD]

theorem mem_double_moves {m : ℕ} {H : Game m} {A : Finset (Fin (m + 2))} :
    A ∈ (double H).moves ↔
      (∃ B ∈ H.moves, insert 0 (B.image (old m)) = A) ∨
      (∃ B ∈ H.moves, insert (Fin.last (m + 1)) (B.image (old m)) = A) := by
  simp only [double, Finset.mem_union, Finset.mem_image]

/-- Assemble a doubled position from its two new stacks and its old position. -/
def doublePos {m : ℕ} (a b : ℕ) (r : Position m) : Position (m + 2) :=
  Fin.cases a (Fin.lastCases b r)

@[simp] theorem doublePos_zero {m : ℕ} (a b : ℕ) (r : Position m) :
    doublePos a b r 0 = a := rfl
@[simp] theorem doublePos_last {m : ℕ} (a b : ℕ) (r : Position m) :
    doublePos a b r (Fin.last (m + 1)) = b := by
  unfold doublePos
  rw [← Fin.succ_last m, Fin.cases_succ, Fin.lastCases_last]
@[simp] theorem doublePos_old {m : ℕ} (a b : ℕ) (r : Position m) (i : Fin m) :
    doublePos a b r (old m i) = r i := by
  unfold doublePos
  change Fin.cases a (Fin.lastCases b r) i.succ.castSucc = r i
  rw [Fin.castSucc_succ, Fin.cases_succ, Fin.lastCases_castSucc]

def oldPart {m : ℕ} (p : Position (m + 2)) : Position m := fun i => p (old m i)

@[simp] theorem oldPart_doublePos {m : ℕ} (a b : ℕ) (r : Position m) :
    oldPart (doublePos a b r) = r := by
  funext i
  exact doublePos_old a b r i



theorem double_ext {m : ℕ} {p q : Position (m + 2)}
    (h0 : q 0 = p 0) (hl : q (Fin.last (m + 1)) = p (Fin.last (m + 1)))
    (ho : oldPart q = oldPart p) : q = p := by
  funext i
  refine Fin.cases h0 (fun j => ?_) i
  refine Fin.lastCases hl (fun k => ?_) j
  exact congrFun ho k

/-- Legal moves of the old game lift to the copy containing stack 0;
that stack may simultaneously be reduced. -/
theorem lift_old_move_zero {m : ℕ} {H : Game m} {a b a' : ℕ} {r s : Position m}
    (h : Move H r s) (ha : a' ≤ a) :
    Move (double H) (doublePos a b r) (doublePos a' b s) := by
  obtain ⟨B, hB, hsub⟩ := h.play
  refine ⟨⟨insert 0 (B.image (old m)), ?_, ?_⟩, ?_, ?_⟩
  · exact mem_double_moves.mpr (Or.inl ⟨B, hB, rfl⟩)
  · intro i hi
    induction i using Fin.cases with
    | zero => exact Finset.mem_insert_self _ _
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.succ_last] at hi
        simp only [doublePos_last, ne_eq, not_true_eq_false] at hi
      | cast k =>
        apply Finset.mem_insert_of_mem
        apply Finset.mem_image.mpr
        refine ⟨k, hsub k ?_, old_eq_castSucc_succ m k⟩
        rw [← old_eq_castSucc_succ m k] at hi
        simpa only [doublePos_old] using hi
  · intro i
    induction i using Fin.cases with
    | zero => simpa using ha
    | succ j =>
      induction j using Fin.lastCases with
      | last => simp
      | cast k =>
        rw [← old_eq_castSucc_succ m k]
        simpa only [doublePos_old] using h.le k
  · intro heq
    apply h.ne
    have hh := congrArg oldPart heq
    simpa using hh

/-- The same lifting lemma for the copy containing the last stack. -/
theorem lift_old_move_last {m : ℕ} {H : Game m} {a b b' : ℕ} {r s : Position m}
    (h : Move H r s) (hb : b' ≤ b) :
    Move (double H) (doublePos a b r) (doublePos a b' s) := by
  obtain ⟨B, hB, hsub⟩ := h.play
  refine ⟨⟨insert (Fin.last (m + 1)) (B.image (old m)), ?_, ?_⟩, ?_, ?_⟩
  · exact mem_double_moves.mpr (Or.inr ⟨B, hB, rfl⟩)
  · intro i hi
    induction i using Fin.cases with
    | zero =>
      simp only [doublePos_zero, ne_eq, not_true_eq_false] at hi
    | succ j =>
      induction j using Fin.lastCases with
      | last => exact Finset.mem_insert_self _ _
      | cast k =>
        apply Finset.mem_insert_of_mem
        apply Finset.mem_image.mpr
        refine ⟨k, hsub k ?_, old_eq_castSucc_succ m k⟩
        rw [← old_eq_castSucc_succ m k] at hi
        simpa only [doublePos_old] using hi
  · intro i
    induction i using Fin.cases with
    | zero => simp
    | succ j =>
      induction j using Fin.lastCases with
      | last => simpa using hb
      | cast k =>
        rw [← old_eq_castSucc_succ m k]
        simpa only [doublePos_old] using h.le k
  · intro heq
    apply h.ne
    have hh := congrArg oldPart heq
    simpa using hh

/-- Every doubled position is determined by its two new stacks and its old part. -/
theorem doublePos_eta {m : ℕ} (p : Position (m + 2)) :
    doublePos (p 0) (p (Fin.last (m + 1))) (oldPart p) = p :=
  double_ext (doublePos_zero _ _ _) (doublePos_last _ _ _) (oldPart_doublePos _ _ _)

/-- The doubling construction: P iff the two new stacks agree and the old game is P. -/
theorem isP_double {m : ℕ} (H : Game m) (p : Position (m + 2)) :
    IsP (double H) p ↔ p 0 = p (Fin.last (m + 1)) ∧ IsP H (oldPart p) := by
  apply isP_iff_of_candidate (double H)
    (fun p => p 0 = p (Fin.last (m + 1)) ∧ IsP H (oldPart p))
  · intro p hp q hq hQq
    obtain ⟨A, hA, hsub⟩ := hq.play
    rcases mem_double_moves.mp hA with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩
    · have hl : q (Fin.last (m + 1)) = p (Fin.last (m + 1)) := by
        by_contra hh
        have hm := hsub _ hh
        simp at hm
      have h0 : q 0 = p 0 := by
        calc q 0 = q (Fin.last (m + 1)) := hQq.1
          _ = p (Fin.last (m + 1)) := hl
          _ = p 0 := hp.1.symm
      have hmove : Move H (oldPart p) (oldPart q) := by
        refine ⟨⟨B, hB, ?_⟩, ?_, ?_⟩
        · intro i hi
          have hi' : q (old m i) ≠ p (old m i) := hi
          have hm := hsub _ hi'
          simp only [Finset.mem_insert, Finset.mem_image] at hm
          rcases hm with hbad | ⟨j, hj, hji⟩
          · exact False.elim (old_ne_zero m i hbad)
          · exact (old m).injective hji ▸ hj
        · exact fun i => hq.le (old m i)
        · intro heq
          exact hq.ne (double_ext h0 hl heq)
      exact ((isP_iff H _).mp hp.2 _ hmove) hQq.2
    · have h0 : q 0 = p 0 := by
        by_contra hh
        have hm := hsub _ hh
        simp at hm
      have hl : q (Fin.last (m + 1)) = p (Fin.last (m + 1)) := by
        calc q (Fin.last (m + 1)) = q 0 := hQq.1.symm
          _ = p 0 := h0
          _ = p (Fin.last (m + 1)) := hp.1
      have hmove : Move H (oldPart p) (oldPart q) := by
        refine ⟨⟨B, hB, ?_⟩, ?_, ?_⟩
        · intro i hi
          have hi' : q (old m i) ≠ p (old m i) := hi
          have hm := hsub _ hi'
          simp only [Finset.mem_insert, Finset.mem_image] at hm
          rcases hm with hbad | ⟨j, hj, hji⟩
          · exact False.elim (old_ne_last m i hbad)
          · exact (old m).injective hji ▸ hj
        · exact fun i => hq.le (old m i)
        · intro heq
          exact hq.ne (double_ext h0 hl heq)
      exact ((isP_iff H _).mp hp.2 _ hmove) hQq.2
  · intro p hp
    by_cases hOld : IsP H (oldPart p)
    · have hne : p 0 ≠ p (Fin.last (m + 1)) := by
        intro hh
        exact hp ⟨hh, hOld⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨B, hB⟩ := H.moves_nonempty
        refine ⟨Function.update p (Fin.last (m + 1)) (p 0), ?_, ?_⟩
        · apply Move.single hlt
          exact ⟨insert (Fin.last (m + 1)) (B.image (old m)),
            mem_double_moves.mpr (Or.inr ⟨B, hB, rfl⟩), Finset.mem_insert_self _ _⟩
        · constructor
          · simp [Function.update_apply]
          · change IsP H (fun i => Function.update p (Fin.last (m + 1)) (p 0) (old m i))
            simp only [update_last_old]
            exact hOld
      · obtain ⟨B, hB⟩ := H.moves_nonempty
        refine ⟨Function.update p 0 (p (Fin.last (m + 1))), ?_, ?_⟩
        · apply Move.single hgt
          exact ⟨insert 0 (B.image (old m)),
            mem_double_moves.mpr (Or.inl ⟨B, hB, rfl⟩), Finset.mem_insert_self _ _⟩
        · constructor
          · simp [Function.update_apply]
          · change IsP H (fun i => Function.update p 0 (p (Fin.last (m + 1))) (old m i))
            simp only [update_zero_old]
            exact hOld
    · obtain ⟨s, hmove, hs⟩ := (not_isP_iff H _).mp hOld
      rcases lt_trichotomy (p 0) (p (Fin.last (m + 1))) with hlt | heq | hgt
      · rw [← doublePos_eta p]
        exact ⟨doublePos (p 0) (p 0) s, lift_old_move_last hmove (Nat.le_of_lt hlt),
          by
            refine ⟨?_, ?_⟩
            · rw [doublePos_zero, doublePos_last]
            · rw [oldPart_doublePos]
              exact hs⟩
      · rw [← doublePos_eta p]
        exact ⟨doublePos (p 0) (p 0) s, by simpa [heq] using
          (lift_old_move_zero (b := p (Fin.last (m + 1))) hmove (Nat.le_refl (p 0))),
          by
            refine ⟨?_, ?_⟩
            · rw [doublePos_zero, doublePos_last]
            · rw [oldPart_doublePos]
              exact hs⟩
      · rw [← doublePos_eta p]
        exact ⟨doublePos (p (Fin.last (m + 1))) (p (Fin.last (m + 1))) s,
          lift_old_move_zero hmove (Nat.le_of_lt hgt), by
            refine ⟨?_, ?_⟩
            · rw [doublePos_zero, doublePos_last]
            · rw [oldPart_doublePos]
              exact hs⟩



/-- The terminal position is P, directly from Definition 1.1. -/
theorem isP_zero {n : ℕ} (G : Game n) : IsP G (fun _ => 0) := by
  rw [isP_iff]
  intro q hq
  exfalso
  apply hq.ne
  funext i
  exact Nat.eq_zero_of_le_zero (hq.le i)

/-- Natural-number special case `c = 1` of Definition 3.1. -/
theorem Invariant.add_one {n : ℕ} {G : Game n} {z : Position n}
    (hz : Invariant G z) {p : Position n} (hp : IsP G p) :
    IsP G (fun i => p i + z i) := by
  have hnonneg : ∀ i, 0 ≤ (p i : ℤ) + (1 : ℤ) * (z i : ℤ) := by
    intro i
    positivity
  have hh := (hz p 1 hnonneg).mp hp
  convert hh using 1
  funext i
  simp only [one_mul]
  have hh := Int.toNat_of_nonneg (hnonneg i)
  simp only [one_mul] at hh
  omega

/-- Natural-number special case `c = -1` of Definition 3.1. -/
theorem Invariant.sub_one {n : ℕ} {G : Game n} {z : Position n}
    (hz : Invariant G z) {p : Position n} (hp : IsP G p) (hle : ∀ i, z i ≤ p i) :
    IsP G (fun i => p i - z i) := by
  have hnonneg : ∀ i, 0 ≤ (p i : ℤ) + (-1 : ℤ) * (z i : ℤ) := by
    intro i
    have := hle i
    simp only [Int.reduceNeg, neg_mul, one_mul]
    omega
  have hh := (hz p (-1) hnonneg).mp hp
  convert hh using 1
  funext i
  have := hle i
  simp only [Int.reduceNeg, neg_mul, one_mul]
  omega

/-- Any zero-one invariant vector is itself a P-position (take p=0, c=1). -/
theorem Invariant.isP_self {n : ℕ} {G : Game n} {z : Position n}
    (hz : Invariant G z) : IsP G z := by
  have hh := hz.add_one (p := fun _ => 0) (isP_zero G)
  convert hh using 1
  funext i
  simp

/-- The connected star K_1,3, with centre 0 and leaves 1,2,3. -/
def star3 : Game 4 where
  moves := {{0, 1}, {0, 2}, {0, 3}}
  moves_nonempty := by decide
  cover := by decide
  maximal := by decide

def tail3 (p : Position 4) : Position 3 := fun i => p i.succ

/-- Reduce the centre and, if desired, one leaf in a single legal star move. -/
theorem star_zero_leaf_move {p : Position 4} {j : Fin 3} {v : ℕ} (hv : v < p j.succ) :
    Move star3 p (Function.update (Function.update p 0 0) j.succ v) := by
  refine ⟨⟨{0, j.succ}, by fin_cases j <;> decide, ?_⟩, ?_, ?_⟩
  · intro i hi
    fin_cases j <;> fin_cases i <;>
      simp_all [Function.update_apply]
  · intro i
    fin_cases j <;> fin_cases i <;>
      simp_all [Function.update_apply, Nat.le_of_lt hv] <;> omega
  · intro heq
    have hh := congrFun heq j.succ
    simp [Function.update_apply] at hh
    omega

/-- P-positions of the star: its centre is zero and its leaves form a Nim P-position. -/
theorem isP_star3 (p : Position 4) :
    IsP star3 p ↔ p 0 = 0 ∧ p 1 ^^^ p 2 ^^^ p 3 = 0 := by
  apply isP_iff_of_candidate star3
    (fun p => p 0 = 0 ∧ p 1 ^^^ p 2 ^^^ p 3 = 0)
  · intro p hp q hq hQq
    obtain ⟨A, hA, hsub⟩ := hq.play
    simp [star3] at hA
    rcases hA with rfl | rfl | rfl
    · have hmove : Move nim3 (tail3 p) (tail3 q) := by
        refine ⟨⟨{0}, by decide, ?_⟩, ?_, ?_⟩
        · intro i hi
          have hh := hsub i.succ hi
          fin_cases i <;> simp_all
        · exact fun i => hq.le i.succ
        · intro heq
          apply hq.ne
          funext i
          fin_cases i
          · exact hQq.1.trans hp.1.symm
          · exact congrFun heq 0
          · exact congrFun heq 1
          · exact congrFun heq 2
      exact ((isP_iff nim3 _).mp ((isP_nim3 _).mpr hp.2) _ hmove) ((isP_nim3 _).mpr hQq.2)
    · have hmove : Move nim3 (tail3 p) (tail3 q) := by
        refine ⟨⟨{1}, by decide, ?_⟩, ?_, ?_⟩
        · intro i hi
          have hh := hsub i.succ hi
          fin_cases i <;> simp_all
        · exact fun i => hq.le i.succ
        · intro heq
          apply hq.ne
          funext i
          fin_cases i
          · exact hQq.1.trans hp.1.symm
          · exact congrFun heq 0
          · exact congrFun heq 1
          · exact congrFun heq 2
      exact ((isP_iff nim3 _).mp ((isP_nim3 _).mpr hp.2) _ hmove) ((isP_nim3 _).mpr hQq.2)
    · have hmove : Move nim3 (tail3 p) (tail3 q) := by
        refine ⟨⟨{2}, by decide, ?_⟩, ?_, ?_⟩
        · intro i hi
          have hh := hsub i.succ hi
          fin_cases i <;> simp_all
        · exact fun i => hq.le i.succ
        · intro heq
          apply hq.ne
          funext i
          fin_cases i
          · exact hQq.1.trans hp.1.symm
          · exact congrFun heq 0
          · exact congrFun heq 1
          · exact congrFun heq 2
      exact ((isP_iff nim3 _).mp ((isP_nim3 _).mpr hp.2) _ hmove) ((isP_nim3 _).mpr hQq.2)
  · intro p hp
    by_cases hx : p 1 ^^^ p 2 ^^^ p 3 = 0
    · have h0 : p 0 ≠ 0 := by
        intro hh
        exact hp ⟨hh, hx⟩
      have hpos : 0 < p 0 := Nat.pos_of_ne_zero h0
      refine ⟨Function.update p 0 0, Move.single hpos ⟨{0, 1}, by decide, by simp⟩, ?_⟩
      constructor
      · simp
      · simpa [Function.update_apply] using hx
    · have hw := nim3_winning_move (p 1) (p 2) (p 3) hx
      rcases hw with h | h | h
      · refine ⟨Function.update (Function.update p 0 0) 1 (p 2 ^^^ p 3),
          star_zero_leaf_move (j := 0) h, ?_⟩
        constructor
        · simp
        · simp [Nat.xor_assoc, Nat.xor_xor_cancel_left]
      · refine ⟨Function.update (Function.update p 0 0) 2 (p 1 ^^^ p 3),
          star_zero_leaf_move (j := 1) h, ?_⟩
        constructor
        · simp
        · simp [Nat.xor_comm, Nat.xor_left_comm, Nat.xor_assoc]
      · refine ⟨Function.update (Function.update p 0 0) 3 (p 1 ^^^ p 2),
          star_zero_leaf_move (j := 2) h, ?_⟩
        constructor
        · simp
        · simp [Nat.xor_assoc]

/-- The five-stack game SN(5,{{0,1},{0,2},{0,3},{1,4},{2,4},{3,4}}). -/
def G5 : Game 5 := double nim3

theorem G5_moves_exact :
    G5.moves = {{0, 1}, {0, 2}, {0, 3}, {1, 4}, {2, 4}, {3, 4}} := by decide

/-- Statement (a): the complete P-position formula for G5. -/
theorem isP_G5 (p : Position 5) :
    IsP G5 p ↔ p 0 = p 4 ∧ (p 1 ^^^ p 2 ^^^ p 3 = 0) := by
  rw [G5, isP_double, isP_nim3]
  rfl

/-- The unique nonzero zero-one invariant vector of G5. -/
def z5 : Position 5 := ![1, 0, 0, 0, 1]



theorem z5_zeroOne : ZeroOne z5 := by
  intro i
  fin_cases i <;> decide

theorem z5_ne_zero : z5 ≠ (fun _ => 0) := by
  intro h
  have hh := congrFun h 0
  simp [z5] at hh

/-- Statement (b), existence: z5 is invariant with the original integer coefficient c. -/
theorem invariant_z5 : Invariant G5 z5 := by
  intro p c hnonneg
  rw [isP_G5, isP_G5]
  simp [z5]
  intro hx
  constructor
  · intro heq
    rw [heq]
  · intro heq
    have heq' := congrArg (fun n : ℕ => (n : ℤ)) heq
    have h0 : 0 ≤ (p 0 : ℤ) + c := by simpa [z5] using hnonneg 0
    have h4 : 0 ≤ (p 4 : ℤ) + c := by simpa [z5] using hnonneg 4
    rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h4] at heq'
    have heqNat : (p 0 : ℤ) = (p 4 : ℤ) := by omega
    exact_mod_cast heqNat

/-- No nonzero zero-one vector is invariant for ordinary three-pile Nim. -/
theorem nim3_zeroOne_invariant_eq_zero {z : Position 3}
    (hz01 : ZeroOne z) (hz : Invariant nim3 z) : z = (fun _ => 0) := by
  have hzP := hz.isP_self
  rw [isP_nim3] at hzP
  have no01 : ¬ (z 0 = 1 ∧ z 1 = 1 ∧ z 2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    have hp : IsP nim3 ![1, 0, 1] := (isP_nim3 _).mpr (by decide)
    have hh := hz.add_one hp
    rw [isP_nim3] at hh
    norm_num [h0, h1, h2] at hh

  have no02 : ¬ (z 0 = 1 ∧ z 1 = 0 ∧ z 2 = 1) := by
    rintro ⟨h0, h1, h2⟩
    have hp : IsP nim3 ![1, 1, 0] := (isP_nim3 _).mpr (by decide)
    have hh := hz.add_one hp
    rw [isP_nim3] at hh
    norm_num [h0, h1, h2] at hh

  have no12 : ¬ (z 0 = 0 ∧ z 1 = 1 ∧ z 2 = 1) := by
    rintro ⟨h0, h1, h2⟩
    have hp : IsP nim3 ![1, 0, 1] := (isP_nim3 _).mpr (by decide)
    have hh := hz.add_one hp
    rw [isP_nim3] at hh
    norm_num [h0, h1, h2] at hh

  rcases hz01 0 with h0 | h0 <;> rcases hz01 1 with h1 | h1 <;>
    rcases hz01 2 with h2 | h2
  all_goals simp_all
  funext i
  fin_cases i <;> simp_all

/-- Statement (d), H0: ordinary three-pile Nim has no nonzero invariant vector. -/
theorem nim3_no_nonzero_invariant :
    ¬ ∃ z : Position 3, z ≠ (fun _ => 0) ∧ ZeroOne z ∧ Invariant nim3 z := by
  rintro ⟨z, hnz, hz01, hz⟩
  exact hnz (nim3_zeroOne_invariant_eq_zero hz01 hz)

/-- Statement (d), H1: the star also has no nonzero invariant vector. -/
theorem star3_no_nonzero_invariant :
    ¬ ∃ z : Position 4, z ≠ (fun _ => 0) ∧ ZeroOne z ∧ Invariant star3 z := by
  rintro ⟨z, hnz, hz01, hz⟩
  have hzP := hz.isP_self
  rw [isP_star3] at hzP
  have hTailInv : Invariant nim3 (tail3 z) := by
    intro r c hnonneg
    let p : Position 4 := Fin.cases 0 r
    have hpnonneg : ∀ i, 0 ≤ (p i : ℤ) + c * (z i : ℤ) := by
      intro i
      fin_cases i
      · have hc : c * (z 0 : ℤ) = 0 := by rw [hzP.1]; simp
        simp [p, hc]
      · change 0 ≤ (r 0 : ℤ) + c * (z 1 : ℤ)
        exact hnonneg 0
      · change 0 ≤ (r 1 : ℤ) + c * (z 2 : ℤ)
        exact hnonneg 1
      · change 0 ≤ (r 2 : ℤ) + c * (z 3 : ℤ)
        exact hnonneg 2
    have hh := hz p c hpnonneg
    rw [isP_star3, isP_star3] at hh
    rw [isP_nim3, isP_nim3]
    change r 0 ^^^ r 1 ^^^ r 2 = 0 ↔
      ((r 0 : ℤ) + c * (z 1 : ℤ)).toNat ^^^
        ((r 1 : ℤ) + c * (z 2 : ℤ)).toNat ^^^
        ((r 2 : ℤ) + c * (z 3 : ℤ)).toNat = 0
    change (0 = 0 ∧ r 0 ^^^ r 1 ^^^ r 2 = 0) ↔
      ((((0 : ℤ) + c * (z 0 : ℤ)).toNat = 0) ∧
        ((r 0 : ℤ) + c * (z 1 : ℤ)).toNat ^^^
          ((r 1 : ℤ) + c * (z 2 : ℤ)).toNat ^^^
          ((r 2 : ℤ) + c * (z 3 : ℤ)).toNat = 0) at hh
    rw [hzP.1] at hh
    norm_num at hh
    simpa only [Nat.xor_eq_zero_iff] using hh
  have hTailZero : tail3 z = (fun _ => 0) :=
    nim3_zeroOne_invariant_eq_zero (fun i => hz01 i.succ) hTailInv
  apply hnz
  funext i
  fin_cases i
  · exact hzP.1
  · exact congrFun hTailZero 0
  · exact congrFun hTailZero 1
  · exact congrFun hTailZero 2



/-- Statement (b), uniqueness: no other nonzero zero-one vector is invariant. -/
theorem invariant_eq_z5 {z : Position 5} (hnz : z ≠ (fun _ => 0))
    (hz01 : ZeroOne z) (hz : Invariant G5 z) : z = z5 := by
  have hzP := hz.isP_self
  rw [isP_G5] at hzP
  have h04 : z 0 = z 4 := hzP.1
  have hxor : z 1 ^^^ z 2 ^^^ z 3 = 0 := hzP.2
  have no12 : ¬ (z 1 = 1 ∧ z 2 = 1 ∧ z 3 = 0) := by
    rintro ⟨h1, h2, h3⟩
    have hp : IsP G5 ![0, 1, 0, 1, 0] := (isP_G5 _).mpr (by decide)
    have hh := hz.add_one hp
    rw [isP_G5] at hh
    norm_num [h1, h2, h3] at hh
  have no13 : ¬ (z 1 = 1 ∧ z 2 = 0 ∧ z 3 = 1) := by
    rintro ⟨h1, h2, h3⟩
    have hp : IsP G5 ![0, 1, 1, 0, 0] := (isP_G5 _).mpr (by decide)
    have hh := hz.add_one hp
    rw [isP_G5] at hh
    norm_num [h1, h2, h3] at hh
  have no23 : ¬ (z 1 = 0 ∧ z 2 = 1 ∧ z 3 = 1) := by
    rintro ⟨h1, h2, h3⟩
    have hp : IsP G5 ![0, 1, 0, 1, 0] := (isP_G5 _).mpr (by decide)
    have hh := hz.add_one hp
    rw [isP_G5] at hh
    norm_num [h1, h2, h3] at hh
  have hnz_copy := hnz
  clear hnz
  have hm : z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0 := by
    rcases hz01 1 with h1 | h1 <;> rcases hz01 2 with h2 | h2 <;>
      rcases hz01 3 with h3 | h3
    all_goals simp_all
  rcases hm with ⟨h1, h2, h3⟩
  have h0 : z 0 = 1 := by
    rcases hz01 0 with h0 | h0
    · exfalso
      apply hnz_copy
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h04.symm.trans h0
    · exact h0
  have h4 : z 4 = 1 := by rw [← h04, h0]
  clear hnz_copy
  funext i
  fin_cases i <;> simp [z5, h0, h1, h2, h3, h4]

/-- Statement (c): Proposition 3.4's covering hypothesis fails at p=(0,1,1,1,0). -/
theorem proposition_3_4_cover_fails :
    ¬ ∃ A ∈ G5.moves, ({1, 2, 3} : Finset (Fin 5)) ⊆ A := by decide


/-- A merge in Definition 2.4 must involve at least two stacks to reduce their number. -/
def MergeReducible {n : ℕ} (G : Game n) : Prop :=
  ∃ C : Finset (Fin n), 2 ≤ C.card ∧ ∀ A ∈ G.moves, C ⊆ A ∨ C ∩ A = ∅

theorem star3_merge_irreducible : ¬ MergeReducible star3 := by
  unfold MergeReducible
  decide
theorem nim3_merge_irreducible : ¬ MergeReducible nim3 := by
  unfold MergeReducible
  decide

/-- Footnote 6: both reduced games have more than one stack. -/
def SingleNimStack {n : ℕ} (_G : Game n) : Prop := n = 1

theorem star3_nontrivial : ¬ SingleNimStack star3 := by
  unfold SingleNimStack
  decide
theorem nim3_nontrivial : ¬ SingleNimStack nim3 := by
  unfold SingleNimStack
  decide

/-- Surviving stacks for the subspace p4 = 0. -/
def keep4 : Fin 4 ↪ Fin 5 := Fin.castAddEmb 1

/-- Surviving stacks {1,2,3} for the subspace p0 = p4 = 0. -/
def keep3 : Fin 3 ↪ Fin 5 := old 3

/-- Definition 2.2 on this vertex subset: restrict each set by inverse image. -/
def restrict4 (A : Finset (Fin 5)) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => keep4 i ∈ A)

/-- Definition 2.2 on the second vertex subset. -/
def restrict3 (A : Finset (Fin 5)) : Finset (Fin 3) :=
  Finset.univ.filter (fun i => keep3 i ∈ A)

/-- All (not only maximal) restricted move sets, before applying Definition 1.1's
convention that only maximal allowable move sets are listed. -/
def rawZero4 : Finset (Finset (Fin 4)) := G5.moves.image restrict4

def rawZero3 : Finset (Finset (Fin 3)) := G5.moves.image restrict3

/-- Retain exactly the maximal sets in a finite collection. -/
def maximalSets {n : ℕ} (S : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  S.filter (fun A => ∀ B ∈ S, A ⊆ B → A = B)

theorem rawZero4_exact :
    rawZero4 = {{0, 1}, {0, 2}, {0, 3}, {1}, {2}, {3}} := by decide

theorem rawZero3_exact : rawZero3 = {{0}, {1}, {2}} := by decide

/-- The p4=0 zero reduction is precisely the stated star game. -/
theorem zeroReduction4_moves : maximalSets rawZero4 = star3.moves := by decide

/-- The p0=p4=0 zero reduction is precisely ordinary three-pile Nim. -/
theorem zeroReduction3_moves : maximalSets rawZero3 = nim3.moves := by decide

/-- Definition 2.1's sub-game condition for the first reduction. -/
theorem zeroReduction4_subgame :
    ∀ A ∈ G5.moves, ∃ B ∈ star3.moves, restrict4 A ⊆ B := by decide

/-- Definition 2.1's sub-game condition for the second reduction. -/
theorem zeroReduction3_subgame :
    ∀ A ∈ G5.moves, ∃ B ∈ nim3.moves, restrict3 A ⊆ B := by decide

/-- The one invariance-reduction step used in the counterexample. -/
def reduce_z5 (p : Position 5) : Position 5 :=
  fun i => p i - min (p 0) (p 4) * z5 i

theorem reduce_z5_middle (p : Position 5) (i : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3) :
    reduce_z5 p i = p i := by
  rcases hi with rfl | rfl | rfl <;> simp [reduce_z5, z5]

theorem reduce_z5_last_of_le (p : Position 5) (h : p 4 ≤ p 0) : reduce_z5 p 4 = 0 := by
  change p 4 - min (p 0) (p 4) * 1 = 0
  rw [mul_one, Nat.min_eq_right h, Nat.sub_self]

theorem reduce_z5_zero (p : Position 5) (h : p 0 ≤ p 4) : reduce_z5 p 0 = 0 := by
  simp [reduce_z5, z5, Nat.min_eq_left h]

/-- The indicator-minimum step creates a zero at stack 0 or stack 4. -/
theorem reduce_z5_cases (p : Position 5) :
    reduce_z5 p 0 = 0 ∨ reduce_z5 p 4 = 0 := by
  rcases le_total (p 0) (p 4) with h | h
  · exact Or.inl (reduce_z5_zero p h)
  · exact Or.inr (reduce_z5_last_of_le p h)

/-- The H1 case occurs, for example, after reducing p=(1,0,0,0,0). -/
theorem reduce_z5_witness_H1 :
    reduce_z5 ![1, 0, 0, 0, 0] 0 = 1 ∧
    reduce_z5 ![1, 0, 0, 0, 0] 4 = 0 := by decide

/-- The H0 case occurs, for example, after reducing p=(1,0,1,0,1). -/
theorem reduce_z5_witness_H0 :
    reduce_z5 ![1, 0, 1, 0, 1] 0 = 0 ∧
    reduce_z5 ![1, 0, 1, 0, 1] 4 = 0 := by decide

/-- Compact packaged form of the counterexample. -/
theorem counterexample_summary :
    (z5 ≠ (fun _ => 0) ∧ ZeroOne z5 ∧ Invariant G5 z5) ∧
    (∀ z : Position 5, z ≠ (fun _ => 0) → ZeroOne z → Invariant G5 z → z = z5) ∧
    ¬ SingleNimStack star3 ∧ ¬ MergeReducible star3 ∧
    ¬ (∃ z : Position 4, z ≠ (fun _ => 0) ∧ ZeroOne z ∧ Invariant star3 z) ∧
    ¬ SingleNimStack nim3 ∧ ¬ MergeReducible nim3 ∧
    ¬ (∃ z : Position 3, z ≠ (fun _ => 0) ∧ ZeroOne z ∧ Invariant nim3 z) := by
  exact ⟨⟨z5_ne_zero, z5_zeroOne, invariant_z5⟩,
    fun _ hnz hz01 hz => invariant_eq_z5 hnz hz01 hz,
    star3_nontrivial, star3_merge_irreducible, star3_no_nonzero_invariant,
    nim3_nontrivial, nim3_merge_irreducible, nim3_no_nonzero_invariant⟩

#print axioms isP_double
#print axioms isP_G5
#print axioms invariant_z5
#print axioms invariant_eq_z5
#print axioms proposition_3_4_cover_fails
#print axioms isP_star3
#print axioms star3_no_nonzero_invariant
#print axioms isP_nim3
#print axioms nim3_no_nonzero_invariant
#print axioms zeroReduction4_moves
#print axioms zeroReduction3_moves
#print axioms star3_merge_irreducible
#print axioms nim3_merge_irreducible
#print axioms counterexample_summary

end SetNim
