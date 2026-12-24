import FreeEnds
namespace EndRuns

def rot4 (a b s t : Nat) :=
  let p := a+b
  p + min p (b+min a s+min a t+1-p)

theorem four_one_blocks (a b s t : Nat) (ha : 0<a) (hb : 0<b) (hs : 0<s) (ht : 0<t) :
    (3*a+4*b+s+t)/4+1 ≤ rot4 a b s t + unary a b s t := by
  unfold rot4 unary; dsimp only; omega

/-- Adding two periods adds the full mixed family for length 2p and
shifts every old mixed factor length by 2p; the unary counts stay valid. -/
theorem add_even_periods (n bound u : Nat) (h : n/4+1≤bound) :
    (n+2*u)/4+1 ≤ bound+u := by omega

/-- Lower count of distinct mixed squares after k extra periods, relative
to the base of three one-runs. Two new periods preserve every old phase
at shifted square lengths and introduce all a+b phases of length 2(a+b). -/
def mixedLower (a b s t : Nat) : Nat → Nat
  | 0 => rot3 a b s t
  | 1 => rot4 a b s t
  | k+2 => mixedLower a b s t k + (a+b)

theorem all_run_bounds (a b s t : Nat) (ha : 0<a) (hb : 0<b) (hs : 0<s) (ht : 0<t)
    (k : Nat) :
    (2*a+3*b+s+t+k*(a+b))/4+1 ≤ mixedLower a b s t k + unary a b s t := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simpa [mixedLower] using free_ends a b s t ha hb hs ht
    | 1 =>
      have base := four_one_blocks a b s t ha hb hs ht
      simp only [mixedLower, Nat.one_mul]
      omega
    | j+2 =>
      have prior := ih j (by omega)
      have larger := add_even_periods _ _ (a+b) prior
      rw [mixedLower, Nat.add_mul]
      omega

#print axioms four_one_blocks
#print axioms add_even_periods
#print axioms all_run_bounds
end EndRuns
