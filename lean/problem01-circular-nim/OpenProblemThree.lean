import DisjunctiveSum

namespace CircularNim.Regular

/-- The maximal move sets of the paper's game G are {0,1}, {1,2}, and {3}. -/
def AdjProblemThree (i j : Fin 4) : Prop :=
  (i.val < 2 ∧ j.val = i.val + 1) ∨ (i = 3 ∧ j = 3)

def problemThree : Game (Position 4) := edgeGame AdjProblemThree

private def joinProblemThree (p : Position 3 × Nat) : Position 4 :=
  Fin.lastCases p.2 p.1

private def splitProblemThree (p : Position 4) : Position 3 × Nat :=
  (fun i => p i.castSucc, p 3)

@[simp] private theorem join_last (p : Position 3 × Nat) : joinProblemThree p 3 = p.2 := rfl

@[simp] private theorem join_cast (p : Position 3 × Nat) (i : Fin 3) :
    joinProblemThree p i.castSucc = p.1 i := Fin.lastCases_castSucc i

private theorem join_split (p : Position 4) : joinProblemThree (splitProblemThree p) = p := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rfl
  · simp [splitProblemThree]

private theorem problem_three_move_iff (p q : Position 3 × Nat) :
    problemThree.Move (joinProblemThree p) (joinProblemThree q) ↔ ((path 3).sum nim).Move p q := by
  change EdgeMove AdjProblemThree _ _ ↔ (EdgeMove AdjPath p.1 q.1 ∧ q.2 = p.2) ∨
    (q.2 < p.2 ∧ q.1 = p.1)
  constructor
  · rintro ⟨le, ⟨k, lt⟩, i, j, adjacent, fixed⟩
    rcases adjacent with ⟨hi, hij⟩ | ⟨rfl, rfl⟩
    · let i' : Fin 3 := ⟨i.val, by omega⟩
      let j' : Fin 3 := ⟨j.val, by omega⟩
      have castI : i'.castSucc = i := Fin.eq_of_val_eq rfl
      have castJ : j'.castSucc = j := Fin.eq_of_val_eq rfl
      have last : q.2 = p.2 := fixed 3 (by omega) (by omega)
      refine Or.inl ⟨⟨fun t => ?_, ?_, i', j', hij, ?_⟩, last⟩
      · simpa only [join_cast] using le t.castSucc
      · revert lt
        refine Fin.lastCases ?_ (fun t strict => ⟨t, ?_⟩) k
        · change q.2 < p.2 → _
          omega
        · simpa only [join_cast] using strict
      · intro t outsideI outsideJ
        have eq := fixed t.castSucc
          (fun h => outsideI (Fin.castSucc_inj.mp (h.trans castI.symm)))
          (fun h => outsideJ (Fin.castSucc_inj.mp (h.trans castJ.symm)))
        simpa only [join_cast] using eq
    · have firstThree : q.1 = p.1 := by
        funext t
        have ht : t.castSucc ≠ (3 : Fin 4) := by
          intro h
          have valEq : t.val = 3 := Fin.val_eq_of_eq h
          omega
        simpa only [join_cast] using fixed t.castSucc ht ht
      refine Or.inr ⟨?_, firstThree⟩
      revert lt
      refine Fin.lastCases (fun h => h) (fun t strict => ?_) k
      simp only [join_cast, firstThree, Nat.lt_irrefl] at strict
  · rintro (⟨⟨le, ⟨k, lt⟩, i, j, hij, fixed⟩, last⟩ | ⟨lt, firstThree⟩)
    · have hi : i.val < 2 := by
        unfold AdjPath at hij
        omega
      refine ⟨?_, ⟨k.castSucc, by simpa only [join_cast] using lt⟩,
        i.castSucc, j.castSucc, Or.inl ⟨hi, hij⟩, ?_⟩
      · intro t
        refine Fin.lastCases (Nat.le_of_eq last) (fun s => ?_) t
        simpa only [join_cast] using le s
      · intro t
        refine Fin.lastCases (fun _ _ => last) (fun s outsideI outsideJ => ?_) t
        simp only [join_cast]
        exact fixed s (fun h => outsideI (Fin.castSucc_inj.mpr h))
          (fun h => outsideJ (Fin.castSucc_inj.mpr h))
    · refine ⟨?_, ⟨3, lt⟩, 3, 3, Or.inr ⟨rfl, rfl⟩, ?_⟩
      · intro t
        refine Fin.lastCases (Nat.le_of_lt lt) (fun s => ?_) t
        simp [firstThree]
      · intro t
        refine Fin.lastCases (fun outside _ => False.elim (outside rfl)) (fun s _ _ => ?_) t
        simp [firstThree]

/-- The displayed graph split preserves the set of all legal followers. -/
theorem problemThree_moves (p Q : Position 4) :
    problemThree.Move p Q ↔ ((path 3).sum nim).Move (fun i => p i.castSucc, p 3)
      (fun i => Q i.castSucc, Q 3) := by
  have moves := problem_three_move_iff (splitProblemThree p) (splitProblemThree Q)
  rw [join_split, join_split] at moves
  exact moves

/-- T2. The SG value of G is that of its three-heap path xor its isolated heap. -/
theorem problemThree_sg (p : Position 4) :
    problemThree.sg p = (path 3).sg (fun i => p i.castSucc) ^^^ p 3 := by
  have preserved := Game.sg_eq_of_embedding ((path 3).sum nim) problemThree
    joinProblemThree (fun q Q => by
      constructor
      · intro move
        refine ⟨splitProblemThree Q, (problem_three_move_iff _ _).mp ?_, join_split Q⟩
        simpa only [join_split] using move
      · rintro ⟨s, move, rfl⟩
        exact (problem_three_move_iff _ _).mpr move) (splitProblemThree p)
  rw [join_split, Game.sum_sg, nim_sg] at preserved
  exact preserved

theorem problemThree_p_iff (p : Position 4) :
    problemThree.IsP p ↔ p 3 = (path 3).sg (fun i => p i.castSucc) := by
  rw [Game.IsP, problemThree_sg, xor_eq_zero_iff, eq_comm]

/-- A proposed value function describes all of G's P-positions exactly when it
gives the SG function of the three-heap path. -/
theorem problemThree_classification_iff (f : Position 3 → Nat) :
    (∀ p : Position 4, problemThree.IsP p ↔ p 3 = f (fun i => p i.castSucc)) ↔
      ∀ q : Position 3, f q = (path 3).sg q := by
  constructor
  · intro classify q
    have pathRecovered : (fun i => joinProblemThree (q, f q) i.castSucc) = q := by
      funext i
      simp
    have hP : problemThree.IsP (joinProblemThree (q, f q)) := by
      apply (classify _).mpr
      rw [pathRecovered, join_last]
    simpa only [pathRecovered, join_last] using (problemThree_p_iff _).mp hP
  · intro values p
    rw [problemThree_p_iff, values]

/-- The path's coordinates are written from left to right. -/
def pathThreePosition (a b c : Nat) : Position 3 :=
  Fin.cases a (Fin.cases b (Fin.cases c Fin.elim0))

@[simp] theorem pathThreePosition_zero (a b c : Nat) : pathThreePosition a b c 0 = a := rfl
@[simp] theorem pathThreePosition_one (a b c : Nat) : pathThreePosition a b c 1 = b := rfl
@[simp] theorem pathThreePosition_two (a b c : Nat) : pathThreePosition a b c 2 = c := rfl

private theorem fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private theorem path_three_move_iff (p q : Position 3) :
    (path 3).Move p q ↔
      (q 2 = p 2 ∧ q 0 ≤ p 0 ∧ q 1 ≤ p 1 ∧ (q 0 < p 0 ∨ q 1 < p 1)) ∨
      (q 0 = p 0 ∧ q 1 ≤ p 1 ∧ q 2 ≤ p 2 ∧ (q 1 < p 1 ∨ q 2 < p 2)) := by
  change EdgeMove AdjPath p q ↔ _
  constructor
  · rintro ⟨le, ⟨k, lt⟩, i, j, adjacent, fixed⟩
    have edges : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by
      unfold AdjPath at adjacent
      omega
    rcases edges with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h2 := fixed 2 (by decide) (by decide)
      refine Or.inl ⟨h2, le 0, le 1, ?_⟩
      rcases fin_three_cases k with rfl | rfl | rfl <;> omega
    · have h0 := fixed 0 (by decide) (by decide)
      refine Or.inr ⟨h0, le 1, le 2, ?_⟩
      rcases fin_three_cases k with rfl | rfl | rfl <;> omega
  · rintro (⟨h2, le0, le1, lt⟩ | ⟨h0, le1, le2, lt⟩)
    · refine ⟨?_, lt.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩), 0, 1, rfl, ?_⟩
      · intro k
        rcases fin_three_cases k with rfl | rfl | rfl <;> omega
      · intro k outsideLeft outsideRight
        rcases fin_three_cases k with rfl | rfl | rfl <;> simp_all
    · refine ⟨?_, lt.elim (fun h => ⟨1, h⟩) (fun h => ⟨2, h⟩), 1, 2, rfl, ?_⟩
      · intro k
        rcases fin_three_cases k with rfl | rfl | rfl <;> omega
      · intro k outsideLeft outsideRight
        rcases fin_three_cases k with rfl | rfl | rfl <;> simp_all

private theorem zero_center_moves_iff (p q : Nat × Nat) :
    (path 3).Move (pathThreePosition p.1 0 p.2) (pathThreePosition q.1 0 q.2) ↔
      (nim.sum nim).Move p q := by
  rw [path_three_move_iff]
  change _ ↔ (q.1 < p.1 ∧ q.2 = p.2) ∨ (q.2 < p.2 ∧ q.1 = p.1)
  simp only [pathThreePosition_zero, pathThreePosition_one, pathThreePosition_two]
  omega

private theorem zero_center_coordinates {p : Position 3} (center : p 1 = 0) :
    pathThreePosition (p 0) 0 (p 2) = p := by
  funext i
  rcases fin_three_cases i with rfl | rfl | rfl <;> simp [center]

/-- On a zero middle heap, the two endpoints play ordinary two-heap Nim. -/
theorem path_three_sg_center_zero (a c : Nat) :
    (path 3).sg (pathThreePosition a 0 c) = a ^^^ c := by
  have h := Game.sg_eq_of_embedding (nim.sum nim) (path 3)
    (fun p => pathThreePosition p.1 0 p.2) (fun p Q => by
      constructor
      · intro move
        have center : Q 1 = 0 := by
          rcases (path_three_move_iff _ _).mp move with ⟨_, _, le, _⟩ | ⟨_, le, _, _⟩ <;>
            simpa only [pathThreePosition_one, Nat.le_zero] using le
        refine ⟨(Q 0, Q 2), (zero_center_moves_iff _ _).mp ?_, zero_center_coordinates center⟩
        simpa only [zero_center_coordinates center] using move
      · rintro ⟨q, move, rfl⟩
        exact (zero_center_moves_iff _ _).mpr move) (a, c)
  simpa only [Game.sum_sg, nim_sg] using h

/-- T3. A three-heap path is a P-position exactly when its middle heap is zero
and its endpoints are equal. -/
theorem path_three_p_iff (p : Position 3) :
    (path 3).IsP p ↔ p 1 = 0 ∧ p 0 = p 2 := by
  by_cases center : p 1 = 0
  · have sg : (path 3).sg p = p 0 ^^^ p 2 :=
      (zero_center_coordinates center) ▸ path_three_sg_center_zero (p 0) (p 2)
    simp [Game.IsP, center, sg, xor_eq_zero_iff]
  · have centerPositive : 0 < p 1 := Nat.pos_of_ne_zero center
    have losing (v : Nat) : (path 3).IsP (pathThreePosition v 0 v) := by
      rw [Game.IsP, path_three_sg_center_zero, Nat.xor_self]
    have win : ¬ (path 3).IsP p := by
      rw [(path 3).p_iff_no_p_option p]
      intro absent
      by_cases ends : p 0 ≤ p 2
      · exact absent ⟨pathThreePosition (p 0) 0 (p 0), (path_three_move_iff _ _).mpr
            (Or.inr ⟨rfl, Nat.zero_le _, ends, Or.inl centerPositive⟩), losing (p 0)⟩
      · exact absent ⟨pathThreePosition (p 2) 0 (p 2), (path_three_move_iff _ _).mpr
            (Or.inl ⟨rfl, Nat.le_of_lt (Nat.lt_of_not_ge ends), Nat.zero_le _, Or.inr centerPositive⟩),
            losing (p 2)⟩
    simp [center, win]

private theorem problem_three_p_coordinates (p : Position 4) :
    problemThree.IsP p ↔ p 3 = (path 3).sg (pathThreePosition (p 0) (p 1) (p 2)) := by
  have eq : (fun i : Fin 3 => p i.castSucc) = pathThreePosition (p 0) (p 1) (p 2) := by
    funext i
    rcases fin_three_cases i with rfl | rfl | rfl <;> rfl
  rw [problemThree_p_iff, eq]

private theorem problem_three_zero_center_p {p : Position 4} (center : p 1 = 0) :
    problemThree.IsP p ↔ p 3 = p 0 ^^^ p 2 := by
  rw [problem_three_p_coordinates, center, path_three_sg_center_zero]

private theorem sg_ne_one_of_positive_center {a b c : Nat} (center : 0 < b)
    (endpoint : a = 1 ∨ c = 1) : (path 3).sg (pathThreePosition a b c) ≠ 1 := by
  intro value
  have missing := ((path 3).sg_isSG (pathThreePosition a b c)).1
  rw [value] at missing
  rcases endpoint with rfl | rfl
  · refine missing ⟨pathThreePosition 1 0 0, (path_three_move_iff _ _).mpr
        (Or.inr ⟨rfl, Nat.zero_le _, Nat.zero_le _, Or.inl center⟩), ?_⟩
    rw [path_three_sg_center_zero, Nat.xor_zero]
  · refine missing ⟨pathThreePosition 0 0 1, (path_three_move_iff _ _).mpr
        (Or.inl ⟨rfl, Nat.zero_le _, Nat.zero_le _, Or.inr center⟩), ?_⟩
    rw [path_three_sg_center_zero, Nat.zero_xor]

private def problemThreePosition (a b c d : Nat) : Position 4 :=
  joinProblemThree (pathThreePosition a b c, d)

/-- For every nonzero binary vector, adding it once sends some P-position of
G to an N-position. The proof uses only the zero-center formula and a single
SG value reachable from a positive-center position. -/
theorem problemThree_no_nonzero_binary_invariant (z : Position 4)
    (binary : ∀ i, z i ≤ 1) (nonzero : z ≠ (fun _ => 0)) :
    ∃ p, problemThree.IsP p ∧ ¬ problemThree.IsP (fun i => p i + z i) := by
  have zeroP : problemThree.IsP (fun _ => 0) :=
    (problem_three_zero_center_p rfl).mpr rfl
  by_cases notP : ¬ problemThree.IsP z
  · exact ⟨_, zeroP, by simpa only [Nat.zero_add] using notP⟩
  have zP : problemThree.IsP z := Classical.byContradiction notP
  have leftBound := binary 0
  have rightBound := binary 2
  have singleBound := binary 3
  by_cases center : z 1 = 0
  · have zXor := (problem_three_zero_center_p center).mp zP
    have leftCase : z 0 = 0 ∨ z 0 = 1 := by omega
    have rightCase : z 2 = 0 ∨ z 2 = 1 := by omega
    rcases leftCase with left | left <;> rcases rightCase with right | right
    · have last : z 3 = 0 := by simpa only [left, right, Nat.xor_zero] using zXor
      apply False.elim (nonzero ?_)
      funext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi with rfl | rfl | rfl | rfl <;> assumption
    · have last : z 3 = 1 := by simpa only [left, right, Nat.zero_xor] using zXor
      let p := problemThreePosition 1 0 0 1
      refine ⟨p, (problem_three_zero_center_p (p := p) rfl).mpr (by decide), ?_⟩
      intro after
      have h := (problem_three_zero_center_p (p := fun i => p i + z i) (by
        change 0 + z 1 = 0
        simpa only [Nat.zero_add] using center)).mp after
      change 1 + z 3 = (1 + z 0) ^^^ (0 + z 2) at h
      rw [left, right, last] at h
      exact (by decide : ¬ 2 = 0) h
    · have last : z 3 = 1 := by simpa only [left, right, Nat.xor_zero] using zXor
      let p := problemThreePosition 0 0 1 1
      refine ⟨p, (problem_three_zero_center_p (p := p) rfl).mpr (by decide), ?_⟩
      intro after
      have h := (problem_three_zero_center_p (p := fun i => p i + z i) (by
        change 0 + z 1 = 0
        simpa only [Nat.zero_add] using center)).mp after
      change 1 + z 3 = (0 + z 0) ^^^ (1 + z 2) at h
      rw [left, right, last] at h
      exact (by decide : ¬ 2 = 0) h
    · have last : z 3 = 0 := by simpa only [left, right, Nat.xor_self] using zXor
      let p := problemThreePosition 0 0 1 1
      refine ⟨p, (problem_three_zero_center_p (p := p) rfl).mpr (by decide), ?_⟩
      intro after
      have h := (problem_three_zero_center_p (p := fun i => p i + z i) (by
        change 0 + z 1 = 0
        simpa only [Nat.zero_add] using center)).mp after
      change 1 + z 3 = (0 + z 0) ^^^ (1 + z 2) at h
      rw [left, right, last] at h
      exact (by decide : ¬ 1 = 3) h
  · have centerPositive := Nat.pos_of_ne_zero center
    have sgZ := (problem_three_p_coordinates z).mp zP
    have lastNotZero : z 3 ≠ 0 := by
      intro hz
      rw [hz] at sgZ
      exact center ((path_three_p_iff _).mp sgZ.symm).1
    have last : z 3 = 1 := by omega
    have neither : ¬ (z 0 = 1 ∨ z 2 = 1) := by
      intro h
      exact sg_ne_one_of_positive_center centerPositive h (sgZ.symm.trans last)
    have left : z 0 = 0 := by omega
    let p := problemThreePosition 1 0 1 0
    refine ⟨p, (problem_three_zero_center_p (p := p) rfl).mpr (by decide), ?_⟩
    intro after
    have h := (problem_three_p_coordinates _).mp after
    change 0 + z 3 = (path 3).sg (pathThreePosition (1 + z 0) (0 + z 1) (1 + z 2)) at h
    have endpoint : 1 + z 0 = 1 := by omega
    rw [last, Nat.zero_add, Nat.zero_add] at h
    exact sg_ne_one_of_positive_center centerPositive (Or.inl endpoint) h.symm

end CircularNim.Regular
