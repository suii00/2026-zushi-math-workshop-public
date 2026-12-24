import SmallRowQueries
import PassRows27

namespace PassNim.FixedRows

theorem row27_mod15 (y : Nat) (hy : 50 ≤ y) :
    Losing true 27 (128*y+5) (128*y+18) ↔ y%15=5 := by
  rw [losing_iff_value27 27 _ _ (by decide)]
  have h := query_residues (row 27) 128 5 18 15 50 (· == 5) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) y hy
  simpa [query, value] using (congrArg (· = true) h).to_iff

#print axioms row27_mod15
end PassNim.FixedRows
