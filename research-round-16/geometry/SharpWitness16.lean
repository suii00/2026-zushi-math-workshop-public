import SharpWitness15

namespace SixNew.Incidence

def points16 := (points17.filter fun p => p != ⟨-2,1,1⟩) ++ [⟨-9,5,2⟩]
def new16 := points16.filter fun p => !old.contains p

theorem witness16 : sharpExample points16 16 = true := by decide +kernel

theorem new16_general_position : new16.length = 8 ∧
    (new16.all fun p => new16.all fun q => new16.all fun r =>
      p == q || p == r || q == r || dot (cross p q) r != 0) = true := by decide +kernel

#print axioms witness16
#print axioms new16_general_position
end SixNew.Incidence
