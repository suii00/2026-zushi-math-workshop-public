import Midpoint

namespace SevenRuns

/-- Right minus left counts among complete interior runs other than the middle. -/
def diff (q : Bool) (L R : List Bool) : Int := (R.count q : Int) - L.count q

/-- Pick endpoint lengths u,v, cut t letters into a run of c copies of p. -/
def validCut (u v c t : Nat) (last p : Bool) (L R : List Bool) :=
  ((List.replicate u false ++ L) ++ List.replicate t p).Perm
    (List.replicate (c-t) p ++ (R ++ List.replicate v last))

theorem six_even (u v c t : Nat) (L R : List Bool) (h : t ≤ c) :
    validCut u v c t true false L R ↔
    -(v:Int)=diff true L R ∧ 2*(t:Int)=diff false L R + c - u := by
  unfold validCut
  rw [split_run_iff _ _ _ _ _ h]
  simp [diff,List.count_replicate]
  omega

theorem six_odd (u v c t : Nat) (L R : List Bool) (h : t ≤ c) :
    validCut u v c t true true L R ↔
    (u:Int)=diff false L R ∧ 2*(t:Int)=diff true L R + c + v := by
  unfold validCut
  rw [split_run_iff _ _ _ _ _ h]
  simp [diff,List.count_replicate]
  omega

theorem seven_odd (u v c t : Nat) (L R : List Bool) (h : t ≤ c) :
    validCut u v c t false true L R ↔
    (v:Int)-u= -diff false L R ∧ 2*(t:Int)=diff true L R + c := by
  unfold validCut
  rw [split_run_iff _ _ _ _ _ h]
  simp [diff,List.count_replicate]
  omega

theorem seven_even (u v c t : Nat) (L R : List Bool) (h : t ≤ c) :
    validCut u v c t false false L R ↔
    diff true L R=0 ∧ 2*(t:Int)=diff false L R + c + v - u := by
  unfold validCut
  rw [split_run_iff _ _ _ _ _ h]
  simp [diff,List.count_replicate]
  omega

/-- Integer indices for a diagonal's lattice points. The number of possible
indices is max(0,min(a,e-k)-max(0,-k)). Each index determines both endpoints. -/
theorem diagonal_indices (a e k u v : Int) :
    (0 < u ∧ u ≤ a ∧ 0 < v ∧ v ≤ e ∧ v-u=k) ↔
    ∃ i : Fin ((min a (e-k) - max 0 (-k)).toNat),
      u=max 0 (-k) + (i.val:Int) + 1 ∧ v=u+k := by
  constructor
  · intro h
    let j := (u - max 0 (-k) - 1).toNat
    have hj : j < (min a (e-k)-max 0 (-k)).toNat := by dsimp [j]; omega
    refine ⟨⟨j,hj⟩, ?_, ?_⟩
    · dsimp [j]; omega
    · omega
  · rintro ⟨⟨j,hj⟩,hu,hv⟩
    simp only at hu
    omega

theorem diagonal_injective (k : Int) (i j : Nat)
    (h : max 0 (-k) + (i:Int) + 1 = max 0 (-k) + (j:Int) + 1) : i=j := by omega

/-- Index all integers x in [lo,hi] congruent to r modulo two, including the
empty interval and intervals with either endpoint negative. -/
theorem parity_indices (lo hi r x : Int) :
    (lo ≤ x ∧ x ≤ hi ∧ x%2=r%2) ↔
    ∃ i : Fin (((hi-r%2)/2 - (lo-1-r%2)/2).toNat),
      x=2*((lo-1-r%2)/2 + (i.val:Int) + 1) + r%2 := by
  constructor
  · intro h
    let j := ((x-r%2)/2 - (lo-1-r%2)/2 - 1).toNat
    have hj : j < ((hi-r%2)/2 - (lo-1-r%2)/2).toNat := by dsimp [j]; omega
    refine ⟨⟨j,hj⟩, ?_⟩
    dsimp [j]
    omega
  · rintro ⟨⟨j,hj⟩,hx⟩
    simp only at hx
    omega

theorem parity_injective (s r : Int) (i j : Nat)
    (h : 2*(s+(i:Int)+1)+r = 2*(s+(j:Int)+1)+r) : i=j := by omega

#print axioms six_even
#print axioms six_odd
#print axioms seven_even
#print axioms seven_odd
#print axioms diagonal_indices
#print axioms diagonal_injective
#print axioms parity_indices
#print axioms parity_injective
end SevenRuns
