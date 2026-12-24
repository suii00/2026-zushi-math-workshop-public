import EvenGame

namespace EvenBlocks.Small

def smallPassed (n y : Nat) : Nat :=
  if n = 1 then
    if y < 4 then [0,2,1,4][y]! else [3,0,1,2][(y-4)%4]!
  else if y < 19 then [0,2,1,0,1,4,0,2,3,0,1,3,0,1,3,0,1,2,4][y]!
  else [2,3,0,1,0,1,2,3][(y-19)%8]!

def plain (n y : Nat) := 2*((y/(2*n))%2)+y%2
def bonus (n y : Nat) := 2*((y/(2*n))%2)+(1-y%2)

/-- Past and future are supplied by the exact legal heap transitions. -/
def check (n y : Nat) : Bool :=
  let L := 2*n
  let last := if n=1 then 4 else 19
  let g := plain n
  let h := smallPassed n
  let e := bonus n
  (mex4 (legalBack L y g) == g y) && (mex4 (legalForward L y g) == g y) &&
  (mex4 ((if y=0 then [] else [g y]) ++ legalBack L y h) == h y) &&
  (mex4 (g y :: legalBack L y e) == e y) &&
  (y ≤ last || (mex4 (legalBack L y h) == h y && mex4 (legalForward L y h) == h y)) &&
  (y < last || (mex4 (legalBack L y e) == e y && mex4 (legalForward L y e) == e y))

private theorem bound1 : ∀ i : Fin 11, check 1 i = true := by decide +kernel
private theorem bound2 : ∀ i : Fin 32, check 2 i = true := by decide +kernel

private theorem period1 (y : Nat) (hy : 4 ≤ y) :
    plain 1 (y+4) = plain 1 y ∧ smallPassed 1 (y+4) = smallPassed 1 y ∧
    bonus 1 (y+4) = bonus 1 y := by
  simp [plain,smallPassed,bonus,show ¬y<4 by omega,show ¬y+4<4 by omega,
    show y+4-4=y by omega, show (y-4)%4=y%4 by omega]
  omega

private theorem period2 (y : Nat) (hy : 19 ≤ y) :
    plain 2 (y+8) = plain 2 y ∧ smallPassed 2 (y+8) = smallPassed 2 y ∧
    bonus 2 (y+8) = bonus 2 y := by
  simp [plain,smallPassed,bonus,show ¬y<19 by omega,show ¬y+8<19 by omega,
    show (y-11)%8=(y-19)%8 by omega]
  omega

private theorem check_period {n y P offset last : Nat}
    (threshold : (if n=1 then 4 else 19) = last)
    (late : offset+2*n+1 ≤ y) (past : last<y)
    (period : ∀ x, offset ≤ x → plain n (x+P) = plain n x ∧
      smallPassed n (x+P) = smallPassed n x ∧ bonus n (x+P) = bonus n x) :
    check n (y+P) = check n y := by
  have shifted (d : Nat) (hd : d ≤ 2*n+1) : y+P-d = y-d+P := by omega
  have next (d : Nat) : y+P+d = y+d+P := by omega
  have g (z : Nat) (h : offset ≤ z) := (period z h).1
  have h (z : Nat) (u : offset ≤ z) := (period z u).2.1
  have e (z : Nat) (u : offset ≤ z) := (period z u).2.2
  simp only [check, legalBack, legalForward, threshold]
  simp only [show 1 ≤ y by omega, show 2*n ≤ y by omega, show 2*n+1 ≤ y by omega,
    show 1 ≤ y+P by omega, show 2*n ≤ y+P by omega, show 2*n+1 ≤ y+P by omega,
    show y ≠ 0 by omega, show y+P ≠ 0 by omega, show ¬y ≤ last by omega,
    show ¬y+P ≤ last by omega,show ¬y<last by omega,show ¬y+P<last by omega,
    ↓reduceIte, decide_false, Bool.false_or]
  rw [shifted 1 (by omega), shifted (2*n) (by omega), shifted (2*n+1) (by omega),
    next 1, next (2*n), next (2*n+1)]
  simp only [g _ (show offset ≤ y by omega), h _ (show offset ≤ y by omega),
    e _ (show offset ≤ y by omega),
    g _ (show offset ≤ y-1 by omega), g _ (show offset ≤ y-2*n by omega),
    g _ (show offset ≤ y-(2*n+1) by omega), g _ (show offset ≤ y+1 by omega),
    g _ (show offset ≤ y+2*n by omega), g _ (show offset ≤ y+(2*n+1) by omega),
    h _ (show offset ≤ y-1 by omega), h _ (show offset ≤ y-2*n by omega),
    h _ (show offset ≤ y-(2*n+1) by omega), h _ (show offset ≤ y+1 by omega),
    h _ (show offset ≤ y+2*n by omega), h _ (show offset ≤ y+(2*n+1) by omega),
    e _ (show offset ≤ y-1 by omega), e _ (show offset ≤ y-2*n by omega),
    e _ (show offset ≤ y-(2*n+1) by omega), e _ (show offset ≤ y+1 by omega),
    e _ (show offset ≤ y+2*n by omega), e _ (show offset ≤ y+(2*n+1) by omega)]

theorem all1 (y : Nat) : check 1 y = true := by
  if small : y<11 then exact bound1 ⟨y,small⟩ else
    have step := check_period (n:=1) (y:=y-4) (P:=4) (offset:=4) (last:=4)
      rfl (by omega) (by omega) period1
    rw [show y-4+4=y by omega] at step
    exact step.trans (all1 (y-4))
termination_by y

theorem all2 (y : Nat) : check 2 y = true := by
  if small : y<32 then exact bound2 ⟨y,small⟩ else
    have step := check_period (n:=2) (y:=y-8) (P:=8) (offset:=19) (last:=19)
      rfl (by omega) (by omega) period2
    rw [show y-8+8=y by omega] at step
    exact step.trans (all2 (y-8))
termination_by y

theorem lastFailures :
    mex4 (legalBack 2 4 (smallPassed 1)) ≠ smallPassed 1 4 ∧
    mex4 (legalBack 4 19 (smallPassed 2)) ≠ smallPassed 2 19 := by decide +kernel

#print axioms all1
#print axioms all2
#print axioms lastFailures
end EvenBlocks.Small
