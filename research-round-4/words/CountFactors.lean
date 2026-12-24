import LiteralSquares

namespace SevenRuns

/-- Any actual contiguous nonempty pair of anagrammatic halves occurs in the
deduplicated factor list. This direction allows counting constructed families. -/
theorem mem_of_factor (w pre x y post : List Bool)
    (hw : w=pre++(x++y)++post) (hp : x.Perm y) (hx : 0<x.length) :
    x++y ∈ squareFactors w := by
  obtain rfl := hw
  have he := hp.length_eq
  have hk : x.length-1+1=x.length := by omega
  apply (mem_squareFactors _ _).mpr
  refine ⟨pre.length,x.length-1,?_,?_,?_⟩
  · simp; omega
  · simp; omega
  · simp only [hk,List.append_assoc, List.drop_length_add_append,
      List.drop_left, List.take_left]
    simpa [he] using hp

/-- A list of distinct constructed factors gives a valid lower bound regardless
of any unlisted factors. -/
theorem family_bound (w : List Bool) (family : List (List Bool))
    (distinct : family.Nodup) (occurs : ∀ s ∈ family, s ∈ squareFactors w) :
    family.length ≤ (squareFactors w).length := by
  suffices aux : ∀ (xs ys : List (List Bool)), xs.Nodup →
      (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length by exact aux _ _ distinct occurs
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro ys hn hs
    have hx := hs x (by simp)
    have hn' := List.nodup_cons.mp hn
    have ht : ∀ t ∈ xs, t ∈ ys.erase x := by
      intro t ht
      have hne : x ≠ t := by rintro rfl; exact hn'.1 ht
      exact (List.mem_erase_of_ne hne.symm).mpr (hs t (List.mem_cons_of_mem _ ht))
    have hh := ih (ys.erase x) hn'.2 ht
    have hy := List.length_erase_of_mem hx
    have hh' : 0 < ys.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

#print axioms mem_of_factor
#print axioms family_bound
end SevenRuns
