import Std

namespace SubtractionParity

private theorem backwards {row : Nat → Bool} (endIndex : Nat)
    (last : row endIndex = false)
    (step : ∀ i < endIndex, row i = !row (i + 1)) (i : Nat) (hi : i ≤ endIndex) :
    row i = decide ((endIndex - i) % 2 = 1) := by
  by_cases he : i = endIndex
  · subst i
    simpa using last
  · have hlt : i < endIndex := by omega
    have next := backwards endIndex last step (i + 1) (by omega)
    rw [step i hlt, next]
    by_cases parity : (endIndex - i) % 2 = 1
    · have nextParity : (endIndex - (i + 1)) % 2 ≠ 1 := by omega
      simp [parity, nextParity]
    · have nextParity : (endIndex - (i + 1)) % 2 = 1 := by omega
      simp [parity, nextParity]
termination_by endIndex - i

/-- The zero bit of a periodic forward mex word lifted from its cycle to ℤ.
The predecessor gaps before `w - d*a` may wrap around the cycle. -/
theorem additive_parity (a b w : Int) (d : Nat) (z : Int → Bool)
    (kernel : ∀ x, z x = (!(z (x - a)) && !(z (x - b)) && !(z (x - (a + b)))))
    (zero : z w = true) (older : z (w - (d : Int) * a) = true)
    (interior : ∀ k : Nat, 0 < k → k < d → z (w - (k : Int) * a) = false)
    (hd : 4 ≤ d) :
    z (w + b) = false ∧ z (w + b - 2 * a) = decide (d % 2 = 0) := by
  let row (k : Nat) := z (w + b - (k : Int) * a)
  have shifts (k : Nat) :
      row k = (!(row (k+1)) && !(z (w - (k : Int) * a)) &&
        !(z (w - ((k+1 : Nat) : Int) * a))) := by
    change z (w + b - (k : Int) * a) = _
    rw [kernel (w + b - (k : Int) * a)]
    have left : w + b - (k : Int) * a - a = w + b - ((k+1 : Nat) : Int) * a := by
      simp [Int.add_mul]
      omega
    have middle : w + b - (k : Int) * a - b = w - (k : Int) * a := by omega
    have right : w + b - (k : Int) * a - (a + b) = w - ((k+1 : Nat) : Int) * a := by
      simp [Int.add_mul]
      omega
    rw [left, middle, right]
  have base : row (d-1) = false := by
    have h : d - 1 + 1 = d := by omega
    rw [shifts, h, older]
    simp
  have flip (i : Nat) (hi : i < d-3) : row (i+2) = !row (i+1+2) := by
    have h : i + 2 + 1 = i + 1 + 2 := by omega
    rw [shifts (i+2), h, interior (i+2) (by omega) (by omega),
      interior (i+1+2) (by omega) (by omega)]
    simp
  have hk : d - 3 + 2 = d - 1 := by omega
  have hr := backwards (row := fun i => row (i+2)) (d-3) (by simpa [hk] using base) flip 0 (by omega)
  constructor
  · have h := shifts 0
    simpa [row, zero] using h
  · have parity : ((d - 3) % 2 = 1) ↔ d % 2 = 0 := by omega
    simpa [row, parity] using hr

#print axioms additive_parity

end SubtractionParity
