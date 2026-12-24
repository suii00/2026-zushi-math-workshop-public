import StepBounds

namespace SevenRunSteps

structure Pattern where
  evenPositions : List (List Nat)
  oddPositions : List (List Nat)
  terms : List Term

/-- The next distinct run length has either the opposite parity (increment 1)
or the same parity (increment 2), before adding a nonnegative even surplus. -/
private def chainRoots : List (List Nat) → Int → List (List (Nat × Int))
  | [], _ => [[]]
  | g::gs, prev => [prev+1,prev+2].flatMap fun x =>
      (chainRoots gs x).map fun rest => (g.map (fun i => (i,x))) ++ rest

private def values (pairs : List (Nat × Int)) : List Int :=
  (List.range 7).map fun i => (pairs.lookup i).getD 0

def roots (p : Pattern) : List (List Int) :=
  (chainRoots p.evenPositions 0).flatMap fun a =>
    (chainRoots p.oddPositions 0).map fun b => values (a++b)

private def suffixSteps : List (List Nat) → List Step
  | [] => []
  | g::gs => (g++gs.flatten)::suffixSteps gs

def steps (p : Pattern) : List Step := suffixSteps p.evenPositions ++ suffixSteps p.oddPositions

def checkPattern (p : Pattern) : Bool := (roots p).all fun root => check root (steps p) p.terms

/-- Decomposition of an arbitrary strict increment into the minimal increment
at its parity and an even surplus. -/
theorem decompose_increment (v old : Nat) (h : old<v) :
    ∃ δ k : Nat, (δ=1 ∨ δ=2) ∧ v=old+δ+2*k := by
  by_cases hp : (v-old)%2=0
  · exact ⟨2,(v-old-2)/2,Or.inr rfl,by omega⟩
  · exact ⟨1,(v-old-1)/2,Or.inl rfl,by omega⟩

def minGap (n : Nat) : Nat := if n%2=0 then 2 else 1
def surplus (n : Nat) : Nat := (n-minGap n)/2

/-- Apply this to every prefix of an increasing chain's positive gaps.
Every even surplus is added to that group and its successors. -/
theorem prefix_decomposition (gaps : List Nat) (hp : ∀ n ∈ gaps, 0<n) :
    gaps.sum = (gaps.map minGap).sum + 2*(gaps.map surplus).sum := by
  induction gaps with
  | nil => simp
  | cons n ns ih =>
    have hn := hp n (by simp)
    have hh := ih (fun i h => hp i (List.mem_cons_of_mem _ h))
    have hn' : n=minGap n+2*surplus n := by
      unfold surplus minGap
      split <;> omega
    simp only [List.sum_cons, List.map_cons]
    omega

/-- Each row selects an arithmetic estimate from one-, three- or four-run families.
A group of positions denotes equal lengths. Later groups have greater lengths.
Positions are zero-based. The first 32 rows order odd positions left-to-right,
the last 32 right-to-left. -/
def pattern0 : Pattern := ⟨[[0,2,4,6]], [[1,3,5]], [.half 0 none,.half 1 none,.half 0 (some 0),.half 1 (some 1)]⟩
def pattern1 : Pattern := ⟨[[0,2,4,6]], [[1,3],[5]], [.half 0 none,.half 5 none,.whenEven 0 5,.half 0 (some 0),.half 1 (some 5)]⟩
def pattern2 : Pattern := ⟨[[0,2,4,6]], [[1],[3,5]], [.half 0 none,.half 3 none,.whenEven 0 1,.whenEven 0 3,.half 0 (some 0),.half 3 (some 3),.minusOne]⟩
def pattern3 : Pattern := ⟨[[0,2,4,6]], [[1],[3],[5]], [.half 0 none,.half 5 none,.whenEven 0 3,.half 1 (some 3),.half 0 none,.half 3 none]⟩
def pattern4 : Pattern := ⟨[[0,2,4],[6]], [[1,3,5]], [.half 6 none,.half 1 none,.whenEven 1 0,.half 0 (some 0),.half 1 (some 1)]⟩
def pattern5 : Pattern := ⟨[[0,2,4],[6]], [[1,3],[5]], [.half 6 none,.half 5 none,.whenEven 0 1,.whenEven 0 5,.half 0 none,.half 1 (some 5)]⟩
def pattern6 : Pattern := ⟨[[0,2,4],[6]], [[1],[3,5]], [.half 6 none,.half 3 none,.whenEven 3 0,.half 0 (some 0),.half 3 (some 3),.minusOne]⟩
def pattern7 : Pattern := ⟨[[0,2,4],[6]], [[1],[3],[5]], [.half 6 none,.half 5 none,.whenEven 0 3,.half 0 none,.half 3 (some 5)]⟩
def pattern8 : Pattern := ⟨[[0,2],[4,6]], [[1,3,5]], [.half 4 none,.half 1 none,.whenEven 1 0,.whenEven 1 4,.half 0 (some 4),.half 1 (some 1)]⟩
def pattern9 : Pattern := ⟨[[0,2],[4,6]], [[1,3],[5]], [.half 4 none,.half 5 none,.whenEven 1 0,.whenEven 1 4,.whenEven 4 5,.half 0 (some 4),.half 1 (some 5)]⟩
def pattern10 : Pattern := ⟨[[0,2],[4,6]], [[1],[3,5]], [.half 4 none,.half 3 none,.whenEven 0 1,.whenEven 1 0,.whenEven 4 3,.whenEven 3 4,.half 1 (some 3),.half 0 (some 4)]⟩
def pattern11 : Pattern := ⟨[[0,2],[4,6]], [[1],[3],[5]], [.half 4 none,.half 5 none,.whenEven 0 3,.half 0 (some 4),.half 3 (some 5)]⟩
def pattern12 : Pattern := ⟨[[0,2],[4],[6]], [[1,3,5]], [.half 6 none,.half 1 none,.whenEven 1 4,.half 0 (some 4),.half 1 (some 1)]⟩
def pattern13 : Pattern := ⟨[[0,2],[4],[6]], [[1,3],[5]], [.half 6 none,.half 5 none,.whenEven 1 4,.whenEven 4 5,.half 0 (some 4),.half 1 (some 5)]⟩
def pattern14 : Pattern := ⟨[[0,2],[4],[6]], [[1],[3,5]], [.half 6 none,.half 3 none,.whenEven 1 0,.whenEven 3 4,.half 1 (some 3),.half 0 (some 4)]⟩
def pattern15 : Pattern := ⟨[[0,2],[4],[6]], [[1],[3],[5]], [.half 6 none,.half 5 none,.whenEven 3 4,.half 0 (some 4),.half 3 none]⟩
def pattern16 : Pattern := ⟨[[0],[2,4,6]], [[1,3,5]], [.half 2 none,.half 1 none,.half 2 none,.half 1 (some 1),.half 2 (some 2),.minusOne]⟩
def pattern17 : Pattern := ⟨[[0],[2,4,6]], [[1,3],[5]], [.half 2 none,.half 5 none,.half 2 (some 2),.half 1 (some 5)]⟩
def pattern18 : Pattern := ⟨[[0],[2,4,6]], [[1],[3,5]], [.half 2 none,.half 3 none,.whenEven 2 3,.half 2 (some 2),.half 3 (some 3),.minusOne]⟩
def pattern19 : Pattern := ⟨[[0],[2,4,6]], [[1],[3],[5]], [.half 2 none,.half 5 none,.half 0 (some 2),.half 2 none,.half 3 none]⟩
def pattern20 : Pattern := ⟨[[0],[2,4],[6]], [[1,3,5]], [.half 6 none,.half 1 none,.whenEven 1 2,.half 0 none,.half 1 (some 1),.half 2 (some 2),.minusOne]⟩
def pattern21 : Pattern := ⟨[[0],[2,4],[6]], [[1,3],[5]], [.half 6 none,.half 5 none,.whenEven 2 1,.whenEven 2 5,.half 2 none,.half 1 (some 5)]⟩
def pattern22 : Pattern := ⟨[[0],[2,4],[6]], [[1],[3,5]], [.half 6 none,.half 3 none,.whenEven 3 2,.half 2 (some 2),.half 3 (some 3),.minusOne]⟩
def pattern23 : Pattern := ⟨[[0],[2,4],[6]], [[1],[3],[5]], [.half 6 none,.half 5 none,.half 2 none,.half 3 none]⟩
def pattern24 : Pattern := ⟨[[0],[2],[4,6]], [[1,3,5]], [.half 4 none,.half 1 none,.whenEven 1 2,.half 0 none,.half 2 (some 4),.half 1 (some 1)]⟩
def pattern25 : Pattern := ⟨[[0],[2],[4,6]], [[1,3],[5]], [.half 4 none,.half 5 none,.whenEven 1 2,.half 0 (some 2),.half 2 none,.half 1 (some 5)]⟩
def pattern26 : Pattern := ⟨[[0],[2],[4,6]], [[1],[3,5]], [.half 4 none,.half 3 none,.whenEven 1 2,.half 0 (some 2),.half 1 (some 3),.half 2 (some 4)]⟩
def pattern27 : Pattern := ⟨[[0],[2],[4,6]], [[1],[3],[5]], [.half 4 none,.half 5 none,.half 2 (some 4),.half 3 none]⟩
def pattern28 : Pattern := ⟨[[0],[2],[4],[6]], [[1,3,5]], [.half 6 none,.half 1 none,.whenEven 1 2,.whenEven 1 4,.half 0 (some 2),.half 2 (some 4),.half 1 none]⟩
def pattern29 : Pattern := ⟨[[0],[2],[4],[6]], [[1,3],[5]], [.half 6 none,.half 5 none,.whenEven 4 5,.half 0 (some 2),.half 2 none,.half 1 (some 5)]⟩
def pattern30 : Pattern := ⟨[[0],[2],[4],[6]], [[1],[3,5]], [.half 6 none,.half 3 none,.whenEven 4 3,.whenEven 3 4,.half 1 (some 3),.half 2 (some 4)]⟩
def pattern31 : Pattern := ⟨[[0],[2],[4],[6]], [[1],[3],[5]], [.half 6 none,.half 5 none,.half 0 none,.half 2 none,.half 3 none]⟩
def pattern32 : Pattern := ⟨[[0,2,4,6]], [[5,3,1]], [.half 0 none,.half 5 none,.half 0 (some 0),.half 5 (some 5)]⟩
def pattern33 : Pattern := ⟨[[0,2,4,6]], [[5,3],[1]], [.half 0 none,.half 1 none,.whenEven 0 1,.half 5 (some 1),.half 0 (some 0)]⟩
def pattern34 : Pattern := ⟨[[0,2,4,6]], [[5],[3,1]], [.half 0 none,.half 3 none,.whenEven 0 5,.half 3 none,.half 0 (some 0)]⟩
def pattern35 : Pattern := ⟨[[0,2,4,6]], [[5],[3],[1]], [.half 0 none,.half 1 none,.whenEven 0 3,.half 3 none,.half 5 (some 3),.half 0 none]⟩
def pattern36 : Pattern := ⟨[[0,2,4],[6]], [[5,3,1]], [.half 6 none,.half 5 none,.whenEven 5 0,.half 0 (some 0),.half 5 (some 5)]⟩
def pattern37 : Pattern := ⟨[[0,2,4],[6]], [[5,3],[1]], [.half 6 none,.half 1 none,.whenEven 0 1,.whenEven 0 5,.half 5 (some 1),.half 0 none]⟩
def pattern38 : Pattern := ⟨[[0,2,4],[6]], [[5],[3,1]], [.half 6 none,.half 3 none,.whenEven 3 0,.half 3 none,.half 0 (some 0)]⟩
def pattern39 : Pattern := ⟨[[0,2,4],[6]], [[5],[3],[1]], [.half 6 none,.half 1 none,.whenEven 0 3,.half 3 none,.half 5 none,.half 0 none]⟩
def pattern40 : Pattern := ⟨[[0,2],[4,6]], [[5,3,1]], [.half 4 none,.half 5 none,.whenEven 5 0,.whenEven 5 4,.half 0 (some 4),.half 5 (some 5)]⟩
def pattern41 : Pattern := ⟨[[0,2],[4,6]], [[5,3],[1]], [.half 4 none,.half 1 none,.whenEven 0 1,.whenEven 4 5,.half 5 (some 1),.half 0 (some 4)]⟩
def pattern42 : Pattern := ⟨[[0,2],[4,6]], [[5],[3,1]], [.half 4 none,.half 3 none,.whenEven 3 0,.whenEven 5 4,.whenEven 4 5,.half 5 (some 5),.half 4 (some 4),.minusOne]⟩
def pattern43 : Pattern := ⟨[[0,2],[4,6]], [[5],[3],[1]], [.half 4 none,.half 1 none,.whenEven 0 3,.half 3 (some 1),.half 4 none]⟩
def pattern44 : Pattern := ⟨[[0,2],[4],[6]], [[5,3,1]], [.half 6 none,.half 5 none,.whenEven 5 4,.half 0 (some 4),.half 5 (some 5)]⟩
def pattern45 : Pattern := ⟨[[0,2],[4],[6]], [[5,3],[1]], [.half 6 none,.half 1 none,.whenEven 5 0,.whenEven 5 4,.half 5 (some 1),.half 0 (some 4)]⟩
def pattern46 : Pattern := ⟨[[0,2],[4],[6]], [[5],[3,1]], [.half 6 none,.half 3 none,.whenEven 5 4,.whenEven 4 5,.half 5 (some 5),.half 4 (some 4),.minusOne]⟩
def pattern47 : Pattern := ⟨[[0,2],[4],[6]], [[5],[3],[1]], [.half 6 none,.half 1 none,.half 3 none,.half 4 none]⟩
def pattern48 : Pattern := ⟨[[0],[2,4,6]], [[5,3,1]], [.half 2 none,.half 5 none,.half 2 none,.half 5 (some 5),.half 2 (some 2),.minusOne]⟩
def pattern49 : Pattern := ⟨[[0],[2,4,6]], [[5,3],[1]], [.half 2 none,.half 1 none,.half 2 none,.half 2 (some 2),.half 5 (some 5),.minusOne]⟩
def pattern50 : Pattern := ⟨[[0],[2,4,6]], [[5],[3,1]], [.half 2 none,.half 3 none,.half 3 none,.half 2 (some 2)]⟩
def pattern51 : Pattern := ⟨[[0],[2,4,6]], [[5],[3],[1]], [.half 2 none,.half 1 none,.whenEven 2 3,.half 5 (some 3),.half 2 (some 2)]⟩
def pattern52 : Pattern := ⟨[[0],[2,4],[6]], [[5,3,1]], [.half 6 none,.half 5 none,.whenEven 5 2,.half 0 none,.half 5 (some 5),.half 2 (some 2),.minusOne]⟩
def pattern53 : Pattern := ⟨[[0],[2,4],[6]], [[5,3],[1]], [.half 6 none,.half 1 none,.whenEven 5 2,.whenEven 2 5,.half 2 (some 2),.half 5 (some 5),.minusOne]⟩
def pattern54 : Pattern := ⟨[[0],[2,4],[6]], [[5],[3,1]], [.half 6 none,.half 3 none,.whenEven 2 5,.half 3 none,.half 2 (some 2)]⟩
def pattern55 : Pattern := ⟨[[0],[2,4],[6]], [[5],[3],[1]], [.half 6 none,.half 1 none,.whenEven 2 3,.half 5 (some 3),.half 2 none]⟩
def pattern56 : Pattern := ⟨[[0],[2],[4,6]], [[5,3,1]], [.half 4 none,.half 5 none,.whenEven 5 2,.half 0 none,.half 2 (some 4),.half 5 (some 5)]⟩
def pattern57 : Pattern := ⟨[[0],[2],[4,6]], [[5,3],[1]], [.half 4 none,.half 1 none,.whenEven 4 5,.half 2 (some 4),.half 5 (some 5)]⟩
def pattern58 : Pattern := ⟨[[0],[2],[4,6]], [[5],[3,1]], [.half 4 none,.half 3 none,.whenEven 3 2,.half 0 (some 2),.half 5 (some 5),.half 4 (some 4),.minusOne]⟩
def pattern59 : Pattern := ⟨[[0],[2],[4,6]], [[5],[3],[1]], [.half 4 none,.half 1 none,.whenEven 4 5,.half 5 (some 5),.half 4 (some 4),.minusOne]⟩
def pattern60 : Pattern := ⟨[[0],[2],[4],[6]], [[5,3,1]], [.half 6 none,.half 5 none,.whenEven 5 2,.whenEven 5 4,.half 0 (some 2),.half 2 (some 4),.half 5 none]⟩
def pattern61 : Pattern := ⟨[[0],[2],[4],[6]], [[5,3],[1]], [.half 6 none,.half 1 none,.whenEven 5 2,.whenEven 5 4,.half 2 (some 4),.half 5 none]⟩
def pattern62 : Pattern := ⟨[[0],[2],[4],[6]], [[5],[3,1]], [.half 6 none,.half 3 none,.whenEven 4 5,.half 0 (some 2),.half 5 (some 5),.half 4 (some 4),.minusOne]⟩
def pattern63 : Pattern := ⟨[[0],[2],[4],[6]], [[5],[3],[1]], [.half 6 none,.half 1 none,.whenEven 5 4,.half 5 (some 5),.half 4 (some 4),.minusOne]⟩

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

theorem checked0 : checkPattern pattern0 = true := by decide +kernel
theorem checked1 : checkPattern pattern1 = true := by decide +kernel
theorem checked2 : checkPattern pattern2 = true := by decide +kernel
theorem checked3 : checkPattern pattern3 = true := by decide +kernel
theorem checked4 : checkPattern pattern4 = true := by decide +kernel
theorem checked5 : checkPattern pattern5 = true := by decide +kernel
theorem checked6 : checkPattern pattern6 = true := by decide +kernel
theorem checked7 : checkPattern pattern7 = true := by decide +kernel
theorem checked8 : checkPattern pattern8 = true := by decide +kernel
theorem checked9 : checkPattern pattern9 = true := by decide +kernel
theorem checked10 : checkPattern pattern10 = true := by decide +kernel
theorem checked11 : checkPattern pattern11 = true := by decide +kernel
theorem checked12 : checkPattern pattern12 = true := by decide +kernel
theorem checked13 : checkPattern pattern13 = true := by decide +kernel
theorem checked14 : checkPattern pattern14 = true := by decide +kernel
theorem checked15 : checkPattern pattern15 = true := by decide +kernel
theorem checked16 : checkPattern pattern16 = true := by decide +kernel
theorem checked17 : checkPattern pattern17 = true := by decide +kernel
theorem checked18 : checkPattern pattern18 = true := by decide +kernel
theorem checked19 : checkPattern pattern19 = true := by decide +kernel
theorem checked20 : checkPattern pattern20 = true := by decide +kernel
theorem checked21 : checkPattern pattern21 = true := by decide +kernel
theorem checked22 : checkPattern pattern22 = true := by decide +kernel
theorem checked23 : checkPattern pattern23 = true := by decide +kernel
theorem checked24 : checkPattern pattern24 = true := by decide +kernel
theorem checked25 : checkPattern pattern25 = true := by decide +kernel
theorem checked26 : checkPattern pattern26 = true := by decide +kernel
theorem checked27 : checkPattern pattern27 = true := by decide +kernel
theorem checked28 : checkPattern pattern28 = true := by decide +kernel
theorem checked29 : checkPattern pattern29 = true := by decide +kernel
theorem checked30 : checkPattern pattern30 = true := by decide +kernel
theorem checked31 : checkPattern pattern31 = true := by decide +kernel
theorem checked32 : checkPattern pattern32 = true := by decide +kernel
theorem checked33 : checkPattern pattern33 = true := by decide +kernel
theorem checked34 : checkPattern pattern34 = true := by decide +kernel
theorem checked35 : checkPattern pattern35 = true := by decide +kernel
theorem checked36 : checkPattern pattern36 = true := by decide +kernel
theorem checked37 : checkPattern pattern37 = true := by decide +kernel
theorem checked38 : checkPattern pattern38 = true := by decide +kernel
theorem checked39 : checkPattern pattern39 = true := by decide +kernel
theorem checked40 : checkPattern pattern40 = true := by decide +kernel
theorem checked41 : checkPattern pattern41 = true := by decide +kernel
theorem checked42 : checkPattern pattern42 = true := by decide +kernel
theorem checked43 : checkPattern pattern43 = true := by decide +kernel
theorem checked44 : checkPattern pattern44 = true := by decide +kernel
theorem checked45 : checkPattern pattern45 = true := by decide +kernel
theorem checked46 : checkPattern pattern46 = true := by decide +kernel
theorem checked47 : checkPattern pattern47 = true := by decide +kernel
theorem checked48 : checkPattern pattern48 = true := by decide +kernel
theorem checked49 : checkPattern pattern49 = true := by decide +kernel
theorem checked50 : checkPattern pattern50 = true := by decide +kernel
theorem checked51 : checkPattern pattern51 = true := by decide +kernel
theorem checked52 : checkPattern pattern52 = true := by decide +kernel
theorem checked53 : checkPattern pattern53 = true := by decide +kernel
theorem checked54 : checkPattern pattern54 = true := by decide +kernel
theorem checked55 : checkPattern pattern55 = true := by decide +kernel
theorem checked56 : checkPattern pattern56 = true := by decide +kernel
theorem checked57 : checkPattern pattern57 = true := by decide +kernel
theorem checked58 : checkPattern pattern58 = true := by decide +kernel
theorem checked59 : checkPattern pattern59 = true := by decide +kernel
theorem checked60 : checkPattern pattern60 = true := by decide +kernel
theorem checked61 : checkPattern pattern61 = true := by decide +kernel
theorem checked62 : checkPattern pattern62 = true := by decide +kernel
theorem checked63 : checkPattern pattern63 = true := by decide +kernel


def patterns : List Pattern := [pattern0, pattern1, pattern2, pattern3, pattern4, pattern5, pattern6, pattern7, pattern8, pattern9, pattern10, pattern11, pattern12, pattern13, pattern14, pattern15, pattern16, pattern17, pattern18, pattern19, pattern20, pattern21, pattern22, pattern23, pattern24, pattern25, pattern26, pattern27, pattern28, pattern29, pattern30, pattern31, pattern32, pattern33, pattern34, pattern35, pattern36, pattern37, pattern38, pattern39, pattern40, pattern41, pattern42, pattern43, pattern44, pattern45, pattern46, pattern47, pattern48, pattern49, pattern50, pattern51, pattern52, pattern53, pattern54, pattern55, pattern56, pattern57, pattern58, pattern59, pattern60, pattern61, pattern62, pattern63]

theorem checked_patterns : patterns.all checkPattern = true := by
  simp only [patterns, List.all_cons, List.all_nil, Bool.true_and, checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, checked14, checked15, checked16, checked17, checked18, checked19, checked20, checked21, checked22, checked23, checked24, checked25, checked26, checked27, checked28, checked29, checked30, checked31, checked32, checked33, checked34, checked35, checked36, checked37, checked38, checked39, checked40, checked41, checked42, checked43, checked44, checked45, checked46, checked47, checked48, checked49, checked50, checked51, checked52, checked53, checked54, checked55, checked56, checked57, checked58, checked59, checked60, checked61, checked62, checked63]

theorem pattern_count : patterns.length=64 := by decide +kernel
theorem representative_count : (patterns.map (fun p => (roots p).length)).sum=1944 := by decide +kernel

/-- All nonnegative combinations of a listed root's generating increments
satisfy the selected arithmetic lower bound, with no maximum length. -/
theorem all_generated (p : Pattern) (hp : p ∈ patterns) (root : List Int) (hr : root ∈ roots p)
    (v : Values) (hv : Generated (lookup root) (steps p) v) :
    (total v (List.range 7))/4+1 ≤ total (value v) p.terms := by
  have h1 : checkPattern p=true := List.all_eq_true.mp checked_patterns p hp
  have h2 := List.all_eq_true.mp h1 root hr
  exact certify root (steps p) p.terms v h2 hv

#print axioms prefix_decomposition
#print axioms checked_patterns
#print axioms representative_count
#print axioms all_generated
end SevenRunSteps
