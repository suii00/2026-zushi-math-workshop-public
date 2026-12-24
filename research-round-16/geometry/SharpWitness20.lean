import SharpWitness15

namespace SixNew.Incidence

def extras20 : List Vec := [⟨-4,4,1⟩, ⟨4,4,1⟩, ⟨0,-8,1⟩, ⟨-961,-961,158⟩]
def points20 := (old.filter fun p => p != ⟨-3,1,1⟩) ++ extras20
def points19 := (points20.filter fun p => p != ⟨-961,961,520⟩) ++ [⟨0,2,1⟩]

def minimumExact (ps : List Vec) (retained size value : Nat) : Bool :=
  ps.length == size && ps.eraseDups.length == size &&
    ps.all (fun p => p.z > 0 && canon p == p) &&
    ps.countP (fun p => old.contains p) == retained &&
    ps.all (fun p => ps.all fun q => p == q || (affineSides ps p q).natAbs ≥ value) &&
    ps.any (fun p => ps.any fun q => p != q && (affineSides ps p q).natAbs == value)

def minimumOne (ps : List Vec) (retained : Nat) (size : Nat := 24) : Bool :=
  minimumExact ps retained size 1

theorem witness19 : minimumOne points19 19 = true := by decide +kernel
theorem witness20 : minimumOne points20 20 = true := by decide +kernel

def new19 := points19.filter fun p => !old.contains p
def points26 := old ++ new19
theorem witness26 : minimumOne points26 21 26 = true := by decide +kernel

def extensionSeeds : List (List Vec) :=
  [[], [⟨-4,4,1⟩], [⟨-4,4,1⟩, ⟨1,-1,1⟩], extras20.take 3,
   [⟨-4,4,1⟩, ⟨4,4,1⟩, ⟨-961,-961,158⟩, ⟨1,-1,1⟩],
   new19, new19 ++ [⟨1,-1,1⟩]]

theorem extensionSeeds_exact : extensionSeeds.length = 7 ∧
    (extensionSeeds.zipIdx.all fun (extra, k) =>
      minimumExact (old ++ extra) 21 (21+k) (if k % 2 == 0 then 2 else 1)) = true :=
  by decide +kernel

theorem new19_general_position : new19.length = 5 ∧
    (new19.all fun p => new19.all fun q => new19.all fun r =>
      p == q || p == r || q == r || dot (cross p q) r != 0) = true := by decide +kernel

#print axioms witness19
#print axioms witness20
#print axioms witness26
#print axioms extensionSeeds_exact
#print axioms new19_general_position
end SixNew.Incidence
