import EvenBlocks

namespace EvenBlocks

def atHeap (n : Nat) (f : Value) (y : Nat) : Nat :=
  f (rowTag (y / (2*n))) (colTag (y % (2*n)))

private theorem at_block (n b r : Nat) (f : Value) (hn : 3 ≤ n) (hr : r < 2*n) :
    atHeap n f (2*n*b+r) = f (rowTag b) (colTag r) := by
  simp [atHeap, Nat.mul_add_div (show 0 < 2*n by omega),
    Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]

private theorem row_zero (b : Nat) : rowTag b = 0 ↔ b = 0 := by
  unfold rowTag; split <;> omega

private theorem row_small (b : Nat) : rowTag b < 2 ↔ b < 2 := by
  unfold rowTag; split <;> omega

private theorem col_zero (r : Nat) : colTag r = 0 ↔ r = 0 := by
  unfold colTag; split <;> omega

private theorem final_tag (n : Nat) (hn : 3 ≤ n) : colTag (2*n-1) = 7 := by
  unfold colTag; split <;> omega

def legalBack (L y : Nat) (s : Nat → Nat) : List Nat :=
  (if 1 ≤ y then [s (y-1)] else []) ++
  (if L ≤ y then [s (y-L)] else []) ++
  (if L+1 ≤ y then [s (y-(L+1))] else [])

def legalForward (L y : Nat) (s : Nat → Nat) : List Nat := [s (y+1),s (y+L),s (y+(L+1))]

theorem back_at (n b r : Nat) (f : Value) (hn : 3 ≤ n) (hr : r < 2*n) :
    back f (rowWindow b) (colWindow n r) =
      legalBack (2*n) (2*n*b+r) (atHeap n f) := by
  have hlast : 2*n-1 < 2*n := by omega
  simp only [back, rowWindow, colWindow, row_zero, row_small, col_zero, legalBack]
  cases b with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, ↓reduceIte, Nat.zero_lt_succ,
      show ¬ 2*n ≤ r by omega, show ¬ 2*n+1 ≤ r by omega, List.append_nil]
    by_cases z : r=0
    · subst r; simp
    · have he := at_block n 0 (r-1) f hn (by omega)
      simp at he
      simp [z, show 1 ≤ r by omega, he]
  | succ b =>
    rw [Nat.mul_succ]
    by_cases z : r=0
    · subst r
      have atLast := at_block n b (2*n-1) f hn hlast
      rw [final_tag n hn] at atLast
      have atZero := at_block n b 0 f hn (by omega)
      simp at atZero
      simp only [Nat.add_zero, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel,
        Nat.succ_sub_one, show 1 ≤ 2*n*b+2*n by omega, show 2*n ≤ 2*n*b+2*n by omega]
      rw [show 2*n*b+2*n-1=2*n*b+(2*n-1) by omega, atLast, atZero]
      cases b with
      | zero => simp
      | succ b =>
        rw [Nat.mul_succ]
        have tail := at_block n b (2*n-1) f hn hlast
        rw [final_tag n hn] at tail
        simp [show 2*n+1 ≤ 2*n*b+2*n+2*n by omega,
          show 2*n*b+2*n+2*n-(2*n+1)=2*n*b+(2*n-1) by omega, tail]
    · have atOne := at_block n (b+1) (r-1) f hn (by omega)
      rw [Nat.mul_succ] at atOne
      have atL := at_block n b r f hn hr
      have atBoth := at_block n b (r-1) f hn (by omega)
      simp [z, show 1 ≤ 2*n*b+2*n+r by omega, show 2*n ≤ 2*n*b+2*n+r by omega,
        show 2*n+1 ≤ 2*n*b+2*n+r by omega,
        show 2*n*b+2*n+r-1=2*n*b+2*n+(r-1) by omega,
        show 2*n*b+2*n+r-2*n=2*n*b+r by omega,
        show 2*n*b+2*n+r-(2*n+1)=2*n*b+(r-1) by omega, atOne, atL, atBoth]

theorem forward_at (n b r : Nat) (f : Value) (hn : 3 ≤ n) (hr : r < 2*n) :
    forward f (rowWindow b) (colWindow n r) =
      legalForward (2*n) (2*n*b+r) (atHeap n f) := by
  have atL := at_block n (b+1) r f hn hr
  rw [Nat.mul_succ] at atL
  have eL : 2*n*b+r+2*n=2*n*b+2*n+r := by omega
  simp only [forward, rowWindow, colWindow, legalForward, decide_eq_true_eq, eL, atL]
  by_cases last : r+1=2*n
  · rw [ite_eq_left last]
    have e1 := at_block n (b+1) 0 f hn (by omega)
    have e2 := at_block n (b+2) 0 f hn (by omega)
    simp only [Nat.mul_succ, Nat.add_zero] at e1 e2
    rw [show 2*n*b+r+1=2*n*b+2*n by omega, e1,
        show 2*n*b+r+(2*n+1)=2*n*b+2*n+2*n by omega, e2]
    rfl
  · rw [ite_eq_right last]
    have hlt : r+1<2*n := by omega
    have e1 := at_block n b (r+1) f hn hlt
    have e2 := at_block n (b+1) (r+1) f hn hlt
    rw [Nat.mul_succ] at e2
    rw [show 2*n*b+r+1=2*n*b+(r+1) by omega, e1,
        show 2*n*b+r+(2*n+1)=2*n*b+2*n+(r+1) by omega, e2]

/-- The explicit values satisfy both game recurrences and the reverse and
    pass-omission rules at the stated thresholds, on the actual heap indices. -/
theorem heap_laws (n y : Nat) (hn : 3 ≤ n) :
    let L := 2*n
    let g := atHeap n ordinary
    let h := atHeap n passed
    let e := atHeap n extra
    (mex4 (legalBack L y g) = g y) ∧
    (mex4 (legalForward L y g) = g y) ∧
    (mex4 ((if y=0 then [] else [g y]) ++ legalBack L y h) = h y) ∧
    (mex4 (g y :: legalBack L y e) = e y) ∧
    (6*n+5 ≤ y → mex4 (legalBack L y h) = h y ∧ mex4 (legalForward L y h) = h y) ∧
    (6*n ≤ y → mex4 (legalBack L y e) = e y ∧ mex4 (legalForward L y e) = e y) := by
  dsimp only
  let b := y / (2*n)
  let r := y % (2*n)
  have hr : r < 2*n := Nat.mod_lt y (by omega)
  have decomp : 2*n*b+r=y := Nat.div_add_mod y (2*n)
  have low (hb : b<3) : y<6*n := by
    have := Nat.mul_le_mul_left (2*n) (show b≤2 by omega)
    omega
  have zero : (rowTag b=0 ∧ colTag r=0) ↔ y=0 := by
    rw [row_zero, col_zero]
    constructor
    · rintro ⟨hb,hr⟩; simpa [hb,hr] using decomp.symm
    · intro hy; simp [b,r,hy]
  have early (h : 6*n+5≤y) : ¬(rowTag b<3 ∨ rowTag b=3 ∧ colTag r<5) := by
    by_cases hb : b<3
    · have := low hb; omega
    · by_cases eq : b=3
      · have : 5 ≤ r := by rw [eq] at decomp; omega
        simp [eq,rowTag,colTag,show ¬r<5 by omega] <;> omega
      · unfold rowTag; split <;> omega
  have later (hy : 6*n≤y) : ¬rowTag b<3 := by
    have hb : ¬ b<3 := fun h => (Nat.not_lt_of_ge hy) (low h)
    unfold rowTag; split <;> omega
  have law := all_blocks n b r hn hr
  unfold localCheck at law
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at law
  obtain ⟨⟨⟨⟨⟨g1,g2⟩,h0⟩,e0⟩,h1⟩,e1⟩ := law
  have bk (f : Value) := back_at n b r f hn hr
  have fw (f : Value) := forward_at n b r f hn hr
  rw [decomp] at bk fw
  constructor
  · simpa only [← bk, atHeap, rowWindow, colWindow, b, r] using g1
  constructor
  · simpa only [← fw, atHeap, rowWindow, colWindow, b, r] using g2
  constructor
  · simp only [rowWindow, colWindow, zero] at h0
    simpa only [← bk, atHeap, rowWindow, colWindow, b, r] using h0
  constructor
  · simpa only [← bk, atHeap, rowWindow, colWindow, b, r] using e0
  constructor
  · intro hy
    have v := h1.resolve_left (early hy)
    simpa only [← bk, ← fw, atHeap, rowWindow, colWindow, b, r] using v
  · intro hy
    have v := e1.resolve_left (later hy)
    simpa only [← bk, ← fw, atHeap, rowWindow, colWindow, b, r] using v

theorem last_four (n : Nat) (hn : 3 ≤ n) : atHeap n passed (6*n+4)=4 := by
  have h := at_block n 3 4 passed hn (by omega)
  rw [show 2*n*3+4=6*n+4 by omega] at h
  exact h

#print axioms heap_laws
#print axioms last_four
#print axioms back_at
#print axioms forward_at
end EvenBlocks
