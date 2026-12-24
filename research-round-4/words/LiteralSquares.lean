import RunFactors
import Midpoint

namespace SevenRuns

/-- Distinct, nonempty literal square factors; i is the starting index
and h is the common positive length of the two halves. -/
def squareFactors (w : List Bool) : List (List Bool) :=
  ((List.range w.length).flatMap fun i =>
    (List.range ((w.length-i)/2)).filterMap fun k =>
      let h := k+1
      let x := (w.drop i).take h
      let y := (w.drop (i+h)).take h
      if x.Perm y then some (x++y) else none).eraseDups

theorem mem_squareFactors (w s : List Bool) :
    s ∈ squareFactors w ↔
    ∃ i k : Nat, i < w.length ∧ k < (w.length-i)/2 ∧
      let x := (w.drop i).take (k+1)
      let y := (w.drop (i+(k+1))).take (k+1)
      x.Perm y ∧ s=x++y := by
  simp only [squareFactors, List.mem_eraseDups, List.mem_flatMap,
    List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i,hi,k,hk,h⟩
    refine ⟨i,k,hi,hk,?_⟩
    split at h <;> simp_all
  · rintro ⟨i,k,hi,hk,hp,hs⟩
    exact ⟨i,hi,k,hk,by simp [hp,hs]⟩

theorem squareFactors_sound (w s : List Bool) (h : s ∈ squareFactors w) :
    IsAbelianSquare s := by
  obtain ⟨i,k,_,_,hp,hs⟩ := (mem_squareFactors w s).mp h
  exact ⟨_,_,hs,hp⟩

def sevenWord (a b c d e f g : Nat) : List Bool :=
  expand false [a,b,c,d,e,f,g]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- Kernel-evaluated exhaustive family: each run has length either 1 or 2. -/
theorem oneTwoGrid (a b c d e f g : Fin 2) :
    let w := sevenWord (a+1 : Nat) (b+1 : Nat) (c+1 : Nat) (d+1 : Nat)
          (e+1 : Nat) (f+1 : Nat) (g+1 : Nat)
    w.length/4+1 ≤ (squareFactors w).length := by
  revert a b c d e f g
  decide +kernel

#print axioms mem_squareFactors
#print axioms squareFactors_sound
#print axioms oneTwoGrid
end SevenRuns
