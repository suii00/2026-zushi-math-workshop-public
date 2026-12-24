import PathFour

namespace CircularNim.Regular

/-- Keep the piles indexed by `keep` and fill the other coordinates with zero. -/
def zeroExtend {m n : Nat} (keep : Fin m → Fin n) (p : Position m) (i : Fin n) : Nat :=
  ((List.finRange m).find? (fun k => keep k == i)).elim 0 p

private theorem find_keep_some {m n : Nat} {keep : Fin m → Fin n} {i : Fin n} {k : Fin m}
    (h : (List.finRange m).find? (fun j => keep j == i) = some k) : keep k = i := by
  have := List.find?_some h
  simpa using this

private theorem find_keep_none {m n : Nat} {keep : Fin m → Fin n} {i : Fin n} :
    (List.finRange m).find? (fun j => keep j == i) = none ↔ ∀ k, keep k ≠ i := by
  simp [List.find?_eq_none]

theorem zeroExtend_keep {m n : Nat} {keep : Fin m → Fin n} (inj : Function.Injective keep)
    (p : Position m) (k : Fin m) : zeroExtend keep p (keep k) = p k := by
  unfold zeroExtend
  cases h : (List.finRange m).find? (fun j => keep j == keep k) with
  | none =>
    exact False.elim ((find_keep_none.mp h) k rfl)
  | some j =>
    obtain rfl := inj (find_keep_some h)
    rfl

theorem zeroExtend_zero {m n : Nat} {keep : Fin m → Fin n} (p : Position m) {i : Fin n}
    (outside : ∀ k, keep k ≠ i) : zeroExtend keep p i = 0 := by
  simp [zeroExtend, find_keep_none.mpr outside]

theorem zeroExtend_restrict {m n : Nat} {keep : Fin m → Fin n} (x : Position n)
    (zero : ∀ i, (∀ k, keep k ≠ i) → x i = 0) : zeroExtend keep (fun k => x (keep k)) = x := by
  funext i
  unfold zeroExtend
  cases h : (List.finRange m).find? (fun j => keep j == i) with
  | none =>
    exact (zero i (find_keep_none.mp h)).symm
  | some k =>
    exact congrArg x (find_keep_some h)

/-- A reduced board preserves and reflects moves when each smaller edge has
a covering larger edge and the surviving vertices of every larger edge fit
in a smaller edge. A singleton may be covered by either incident edge. -/
theorem zeroExtend_moves {m n : Nat} {keep : Fin m → Fin n}
    {smallAdj : Fin m → Fin m → Prop} {largeAdj : Fin n → Fin n → Prop}
    (inj : Function.Injective keep)
    (lift : ∀ a b, smallAdj a b → ∃ i j, largeAdj i j ∧
      (keep a = i ∨ keep a = j) ∧ (keep b = i ∨ keep b = j))
    (project : ∀ i j, largeAdj i j → ∃ a b, smallAdj a b ∧
      ∀ k, (keep k = i ∨ keep k = j) → k = a ∨ k = b)
    (p : Position m) (Q : Position n) :
    EdgeMove largeAdj (zeroExtend keep p) Q ↔
      ∃ q, EdgeMove smallAdj p q ∧ zeroExtend keep q = Q := by
  constructor
  · rintro ⟨le, ⟨t, lt⟩, i, j, adj, fixed⟩
    let q : Position m := fun k => Q (keep k)
    have outside (u : Fin n) (h : ∀ k, keep k ≠ u) : Q u = 0 :=
      Nat.eq_zero_of_le_zero (zeroExtend_zero p h ▸ le u)
    have strict : ∃ k, q k < p k := by
      classical
      by_cases h : ∃ k, keep k = t
      · obtain ⟨k, rfl⟩ := h
        exact ⟨k, by simpa only [zeroExtend_keep inj] using lt⟩
      · have zero := zeroExtend_zero p (fun k hk => h ⟨k, hk⟩)
        omega
    obtain ⟨a, b, adj', covers⟩ := project i j adj
    refine ⟨q, ⟨?_, strict, a, b, adj', ?_⟩, zeroExtend_restrict Q outside⟩
    · intro k
      simpa only [zeroExtend_keep inj] using le (keep k)
    · intro k na nb
      have avoid : ¬(keep k = i ∨ keep k = j) := fun h =>
        (covers k h).elim na nb
      simpa only [zeroExtend_keep inj] using
        fixed (keep k) (fun h => avoid (Or.inl h)) (fun h => avoid (Or.inr h))
  · rintro ⟨q, ⟨le, ⟨t, lt⟩, a, b, adj, fixed⟩, rfl⟩
    obtain ⟨i, j, adj', coverA, coverB⟩ := lift a b adj
    have origin (u : Fin n) : (∃ k, keep k = u) ∨ (∀ k, keep k ≠ u) := by
      classical
      by_cases h : ∃ k, keep k = u
      · exact Or.inl h
      · exact Or.inr fun k hk => h ⟨k, hk⟩
    refine ⟨?_, ⟨keep t, by simpa only [zeroExtend_keep inj] using lt⟩, i, j, adj', ?_⟩
    · intro u
      rcases origin u with ⟨k, rfl⟩ | h
      · simpa only [zeroExtend_keep inj] using le k
      · simp [zeroExtend_zero _ h]
    · intro u ni nj
      rcases origin u with ⟨k, rfl⟩ | h
      · have avoid (l : Fin m) (covered : keep l = i ∨ keep l = j) : k ≠ l := by
          rintro rfl
          exact covered.elim ni nj
        have na := avoid a coverA
        have nb := avoid b coverB
        simpa only [zeroExtend_keep inj] using fixed k na nb
      · simp [zeroExtend_zero _ h]

private instance {n : Nat} (i j : Fin n) : Decidable (AdjPath i j) :=
  inferInstanceAs (Decidable (j.val = i.val + 1))

private instance {n : Nat} (i j : Fin n) : Decidable (AdjCycle i j) :=
  inferInstanceAs (Decidable (j.val = (i.val + 1) % n))

/-- The four surviving piles, in cyclic order after the two consecutive zeros
starting at index `r`. Indices are zero-based. -/
def keepFour (r : Fin 6) (i : Fin 4) : Fin 6 := i.natAdd 2 + r

/-- The five surviving piles in cyclic order after the zero at index `r`. -/
def keepFive (r : Fin 6) (i : Fin 5) : Fin 6 := i.natAdd 1 + r

/-- T4. At any consecutive pair of zeros, the subgame of CN(6,2) is PN(4,2),
with exactly the same outgoing moves after zero extension. -/
theorem cycle_adjacent_zeros_moves (r : Fin 6) (p : Position 4) (Q : Position 6) :
    (cycle 6).Move (zeroExtend (keepFour r) p) Q ↔
      ∃ q, (path 4).Move p q ∧ zeroExtend (keepFour r) q = Q := by
  apply zeroExtend_moves
  · exact (show ∀ r : Fin 6, ∀ a b : Fin 4, keepFour r a = keepFour r b → a = b by decide) r
  · exact (show ∀ r : Fin 6, ∀ a b : Fin 4, AdjPath a b →
        ∃ i j, AdjCycle i j ∧ (keepFour r a = i ∨ keepFour r a = j) ∧
          (keepFour r b = i ∨ keepFour r b = j) by decide) r
  · exact (show ∀ r : Fin 6, ∀ i j : Fin 6, AdjCycle i j →
        ∃ a b : Fin 4, AdjPath a b ∧
          ∀ k, (keepFour r k = i ∨ keepFour r k = j) → k = a ∨ k = b by decide) r

theorem cycle_adjacent_zeros_sg (r : Fin 6) (p : Position 4) :
    (cycle 6).sg (zeroExtend (keepFour r) p) = (path 4).sg p :=
  (path 4).sg_eq_of_embedding (cycle 6) (zeroExtend (keepFour r))
    (cycle_adjacent_zeros_moves r) p

/-- At any zero pile, the remaining five piles give PN(5,2). -/
theorem cycle_single_zero_moves (r : Fin 6) (p : Position 5) (Q : Position 6) :
    (cycle 6).Move (zeroExtend (keepFive r) p) Q ↔
      ∃ q, (path 5).Move p q ∧ zeroExtend (keepFive r) q = Q := by
  apply zeroExtend_moves
  · exact (show ∀ r : Fin 6, ∀ a b : Fin 5, keepFive r a = keepFive r b → a = b by decide) r
  · exact (show ∀ r : Fin 6, ∀ a b : Fin 5, AdjPath a b →
        ∃ i j, AdjCycle i j ∧ (keepFive r a = i ∨ keepFive r a = j) ∧
          (keepFive r b = i ∨ keepFive r b = j) by decide) r
  · exact (show ∀ r : Fin 6, ∀ i j : Fin 6, AdjCycle i j →
        ∃ a b : Fin 5, AdjPath a b ∧
          ∀ k, (keepFive r k = i ∨ keepFive r k = j) → k = a ∨ k = b by decide) r

theorem cycle_single_zero_sg (r : Fin 6) (p : Position 5) :
    (cycle 6).sg (zeroExtend (keepFive r) p) = (path 5).sg p :=
  (path 5).sg_eq_of_embedding (cycle 6) (zeroExtend (keepFive r))
    (cycle_single_zero_moves r) p

/-- The classification for any CN(6,2) position with two adjacent zero piles. -/
theorem cycle_adjacent_zeros_p_iff (x : Position 6) (r : Fin 6)
    (h0 : x (0 + r) = 0) (h1 : x (1 + r) = 0) :
    (cycle 6).IsP x ↔
      (x (3 + r) = 0 ∧ x (2 + r) = x (4 + r) + x (5 + r)) ∨
      (x (4 + r) = 0 ∧ x (2 + r) + x (3 + r) = x (5 + r)) := by
  have representation : zeroExtend (keepFour r) (fun k => x (keepFour r k)) = x := by
    apply zeroExtend_restrict
    intro i outside
    have cover := (show ∀ r i : Fin 6, (∀ k : Fin 4, keepFour r k ≠ i) →
      i = 0 + r ∨ i = 1 + r by decide) r i outside
    exact cover.elim (fun e => e.symm ▸ h0) (fun e => e.symm ▸ h1)
  have same : (cycle 6).IsP x ↔ (path 4).IsP (fun k => x (keepFour r k)) := by
    unfold Game.IsP
    rw [← cycle_adjacent_zeros_sg r, representation]
  exact same.trans (path_four_p_iff _)

/-- The general one-zero question is the five-pile path P-position question. -/
theorem cycle_single_zero_p_iff (x : Position 6) (r : Fin 6) (h : x (0 + r) = 0) :
    (cycle 6).IsP x ↔ (path 5).IsP (fun k => x (keepFive r k)) := by
  have representation : zeroExtend (keepFive r) (fun k => x (keepFive r k)) = x := by
    apply zeroExtend_restrict
    intro i outside
    have eq := (show ∀ r i : Fin 6, (∀ k : Fin 5, keepFive r k ≠ i) →
      i = 0 + r by decide) r i outside
    exact eq.symm ▸ h
  unfold Game.IsP
  rw [← cycle_single_zero_sg r, representation]

end CircularNim.Regular
