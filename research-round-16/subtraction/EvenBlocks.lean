import Std

namespace EvenBlocks

/-- Subtractions 1, L, L+1 at size x=b*L+r, L=2*n. The labels below
    preserve all exceptional positions and parity in the interior. -/
def rowTag (b : Nat) := if b < 4 then b else 4 + b%2
def colTag (r : Nat) := if r < 5 then r else 6 + r%2
def rowRep (b : Nat) := if b < 8 then b else 6 + b%2
def colRep (n r : Nat) :=
  if n < 5 ∨ r < 6 then r else if r+1=2*n then 9 else 6 + r%2

structure Rows where
  prev2 : Nat
  prev : Nat
  here : Nat
  next : Nat
  next2 : Nat
  deriving DecidableEq

structure Cols where
  prev : Nat
  here : Nat
  next : Nat
  last : Bool
  deriving DecidableEq

def rowWindow (b : Nat) : Rows :=
  ⟨rowTag (b-2), rowTag (b-1), rowTag b, rowTag (b+1), rowTag (b+2)⟩

def colWindow (n r : Nat) : Cols :=
  ⟨colTag (r-1), colTag r, colTag (r+1), decide (r+1=2*n)⟩

private theorem rows_reduce (b : Nat) : rowWindow b = rowWindow (rowRep b) := by
  by_cases h : b < 8
  · simp [rowRep, h]
  · simp only [rowRep, ite_eq_right h, rowWindow, rowTag]
    congr 1 <;> split <;> split <;> omega

private theorem cols_reduce (n r : Nat) (hn : 3 ≤ n) :
    colWindow n r = colWindow (min n 5) (colRep n r) := by
  by_cases small : n < 5
  · have hm : min n 5 = n := Nat.min_eq_left (by omega)
    simp [colRep, small, hm]
  · have hm : min n 5 = 5 := Nat.min_eq_right (by omega)
    simp only [hm, colRep, small, false_or]
    by_cases first : r < 6
    · simp [first, colWindow, show r+1 ≠ 2*n by omega, show r+1 ≠ 10 by omega]
    · by_cases last : r+1=2*n
      · simp [first, last, colWindow, colTag, show ¬r-1 < 5 by omega,
          show ¬r < 5 by omega] <;> omega
      · simp only [ite_eq_right first, ite_eq_right last, colWindow, colTag]
        congr 1 <;> try (split <;> split <;> omega)
        all_goals simp <;> omega

abbrev Value := Nat → Nat → Nat

def ordinary : Value := fun b r => 2*(b%2) + r%2
def extra : Value := fun b r => 2*(b%2) + (1-r%2)

def passed : Value := fun b r =>
  match b with
  | 0 => if r=0 then 0 else if r=1 then 2 else 1-r%2
  | 1 => if r=0 then 1 else if r=1 then 4 else if r=2 then 0 else 3-r%2
  | 2 => if r=0 then 3 else if r=3 then 3 else 1-r%2
  | 3 => if r=0 then 1 else if r=1 then 2 else if r=3 then 0 else
         if r=4 then 4 else 3-r%2
  | 4 => if r=0 then 3 else if r=3 then 2 else 1-r%2
  | _ => if r=0 then 1 else if r=1 then 2 else if r=3 then 0 else 3-r%2

def back (f : Value) (b : Rows) (r : Cols) : List Nat :=
  let one := if r.here=0 then (if b.here=0 then [] else [f b.prev 7]) else [f b.here r.prev]
  let large := if b.here=0 then [] else [f b.prev r.here]
  let both := if r.here=0 then (if b.here<2 then [] else [f b.prev2 7])
              else if b.here=0 then [] else [f b.prev r.prev]
  one ++ large ++ both

def forward (f : Value) (b : Rows) (r : Cols) : List Nat :=
  if r.last then [f b.next 0, f b.next r.here, f b.next2 0]
  else [f b.here r.next, f b.next r.here, f b.next r.next]

/-- Each option list has size at most four. -/
def mex4 (xs : List Nat) := if !xs.contains 0 then 0 else if !xs.contains 1 then 1
  else if !xs.contains 2 then 2 else if !xs.contains 3 then 3 else 4

def localCheck (b : Rows) (r : Cols) : Bool :=
  let g := ordinary b.here r.here
  let h := passed b.here r.here
  let e := extra b.here r.here
  let early := b.here<3 || (b.here==3 && r.here<5)
  let terminal := b.here==0 && r.here==0
  (mex4 (back ordinary b r) == g) &&
  (mex4 (forward ordinary b r) == g) &&
  (mex4 ((if terminal then [] else [g]) ++ back passed b r) == h) &&
  (mex4 (g :: back extra b r) == e) &&
  (early || (mex4 (back passed b r) == h && mex4 (forward passed b r) == h)) &&
  (b.here<3 || (mex4 (back extra b r) == e && mex4 (forward extra b r) == e))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem samples : ∀ n : Fin 3, ∀ b : Fin 8, ∀ r : Fin 10,
    r.val < 2*(n.val+3) → localCheck (rowWindow b.val) (colWindow (n.val+3) r.val) = true := by
  decide +kernel

theorem all_blocks (n b r : Nat) (hn : 3 ≤ n) (hr : r < 2*n) :
    localCheck (rowWindow b) (colWindow n r) = true := by
  let m := min n 5
  have hm : 3 ≤ m ∧ m ≤ 5 := by simp [m]; omega
  have hb : rowRep b < 8 := by unfold rowRep; split <;> omega
  have hc : colRep n r < 2*m := by
    by_cases h : n < 5
    · simpa [colRep, h, m, Nat.min_eq_left (show n ≤ 5 by omega)] using hr
    · have eq : m=5 := Nat.min_eq_right (by omega)
      rw [eq]
      simp only [colRep, h, false_or]
      split
      · omega
      · split <;> omega
  rw [rows_reduce b, cols_reduce n r hn]
  have eq : m-3+3=m := by omega
  have h := samples ⟨m-3, by omega⟩ ⟨rowRep b, hb⟩ ⟨colRep n r, by omega⟩
  change colRep n r < 2*(m-3+3) → localCheck _ (colWindow (m-3+3) _) = true at h
  rw [eq] at h
  exact h hc

#print axioms all_blocks
end EvenBlocks
