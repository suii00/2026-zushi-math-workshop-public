import SetNimCounterexample

namespace SetNim
theorem exactStarInput :
    ¬ IsP G5 ![2,1,1,1,1] ∧
    reduce_z5 ![2,1,1,1,1] = ![1,1,1,1,0] := by
  constructor
  · rw [isP_G5]
    decide
  · decide

theorem exactNimInput :
    ¬ IsP G5 ![1,1,1,1,1] ∧
    reduce_z5 ![1,1,1,1,1] = ![0,1,1,1,0] := by
  constructor
  · rw [isP_G5]
    decide
  · decide

theorem parent_merge_irreducible : ¬ MergeReducible G5 := by
  unfold MergeReducible
  rw [G5_moves_exact]
  decide

#print axioms parent_merge_irreducible
#print axioms exactStarInput
#print axioms exactNimInput
end SetNim
