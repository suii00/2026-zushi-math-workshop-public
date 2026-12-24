import RowTile

namespace Gale
/-- Positive triples only query whether the sparse row code equals one.
Certifying that predicate once allows all later recurrence checks to use bits. -/
theorem lookup_flag {row : Array Nat} {f : Nat → Bool} {n : Nat}
    (he : row.map (fun v => v == 1) = Array.ofFn (fun i : Fin n => f i.val))
    (ho : ∀ i, n ≤ i → f i = false) (i : Nat) :
    (row.getD i 0 == 1) = f i := by
  have h := congrArg (fun arr : Array Bool => arr[i]?) he
  simp only [Array.getElem?_map, Array.getElem?_ofFn] at h
  rw [Array.getD_eq_getD_getElem?]
  split at h <;> rename_i hi
  · cases q : row[i]? <;> simp_all
  · specialize ho i (by omega)
    cases q : row[i]? <;> simp_all

def rowWithFlag (row : Array Nat) (f : Nat → Bool) (x : Pos) : Bool :=
  if terminal x then true
  else if x.a = 0 then
    if x.b = 0 then false else f (tripleRank x.b x.c x.d)
  else row.getD (tripleRank x.a x.b x.c) 0 = x.d + 2

theorem classifier_with_flag (row : Array Nat) (f : Nat → Bool)
    (h : ∀ i, (row.getD i 0 == 1) = f i) (x : Pos) :
    RowClassifier row x = rowWithFlag row f x := by
  unfold RowClassifier rowWithFlag
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  exact h _

def tileWithFlag (row : Array Nat) (f : Nat → Bool) (B a b : Nat) :=
  (tileCandidates B a b).all fun x =>
    decide (rowWithFlag row f x =
      if terminal x then true else (sortedMoves x).all (fun y => !rowWithFlag row f y))

theorem tile_of_flag (row : Array Nat) (f : Nat → Bool)
    (h : ∀ i, (row.getD i 0 == 1) = f i) (B a b : Nat) :
    validRowTile row B a b = tileWithFlag row f B a b := by
  simp only [tileWithFlag, validRowTile, classifier_with_flag row f h]

end Gale
