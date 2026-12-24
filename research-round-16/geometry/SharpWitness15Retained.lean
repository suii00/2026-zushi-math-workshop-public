import SharpWitness16

namespace SixNew.Incidence

def points15 := (points16.filter fun p => p != ⟨1,-5,1⟩) ++ [⟨15,-77,16⟩]
def new15 := points15.filter fun p => !old.contains p

theorem witness15 : sharpExample points15 15 = true := by decide +kernel

theorem new15_general_position : new15.length = 9 ∧
    (new15.all fun p => new15.all fun q => new15.all fun r =>
      p == q || p == r || q == r || dot (cross p q) r != 0) = true := by decide +kernel

#print axioms witness15
#print axioms new15_general_position
end SixNew.Incidence
