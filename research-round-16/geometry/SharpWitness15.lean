import Incidence15

namespace SixNew.Incidence

def removedOrbit : List Vec :=
  [⟨-961,961,520⟩, ⟨0,-961,260⟩, ⟨961,961,520⟩]

def extraOrbits : List Vec :=
  [⟨-20,36,3⟩, ⟨-8,-48,3⟩, ⟨28,12,3⟩,
   ⟨-24,11,17⟩, ⟨13,-83,34⟩, ⟨35,61,34⟩]

def points18 := (old.filter fun p => !removedOrbit.contains p) ++ extraOrbits
def points17 := (points18.filter fun p => p != ⟨-3,1,1⟩) ++ [⟨-5,2,2⟩]

def affineSides (ps : List Vec) (p q : Vec) : Int :=
  let l := cross p q
  (ps.countP fun v => dot l v > 0 : Nat) - (ps.countP fun v => dot l v < 0 : Nat)

def sharpExample (ps : List Vec) (retained : Nat) : Bool :=
  ps.length == 24 && ps.eraseDups.length == 24 &&
    ps.all (fun p => p.z > 0 && canon p == p) &&
    ps.countP (fun p => old.contains p) == retained &&
    ps.all (fun p => ps.all fun q => p == q || (affineSides ps p q).natAbs ≥ 2) &&
    ps.any (fun p => ps.any fun q => p != q && (affineSides ps p q).natAbs == 2)

theorem witness18 : sharpExample points18 18 = true := by decide +kernel
theorem witness17 : sharpExample points17 17 = true := by decide +kernel

#print axioms witness18
#print axioms witness17
end SixNew.Incidence
