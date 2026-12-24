import Workshop17.Spectrum
import Workshop17.Zeckendorf34

/-! Every large winning take in all 49 ordered rows. -/
namespace Workshop17.Zeckendorf

open Workshop17.Nim

variable {a b x n d : Nat}

/-- A noninitial peak's exact threshold differs from the lowest digit
by at most 17, simultaneously for every row that has a complement. -/
theorem height_error (ha : a ≤ 6) (hb : b ≤ 6) (hx : Z 14 x) (hp : 0 < x) :
    let p := peak (position a b)
    let v := p x - p (parent x)
    v ≤ F (index x) + 17 ∧ F (index x) ≤ v + 17 := by
  have h := (verified.valid a b ha hb).spread
  have t := parent_mem hx hp
  have := h hx t
  have := h t hx
  have := (first_of_pos hp).eq
  dsimp only
  omega

/-- For d ≥ 128 all three-heap wins have an exact description from
the marked destinations. A zero source digit denotes the initial peak. -/
theorem large_rows (ha : a ≤ 6) (hb : b ≤ 6) (hd : 128 ≤ d) :
    let p := peak (position a b)
    Win 2 a b n d ↔ active a b = true ∧ ∃ x, Z 14 x ∧ n = p x + d ∧
      (x = 0 ∨ 2*d < p x - p (parent x)) := by
  dsimp only
  constructor
  · intro w
    obtain ⟨dn,l⟩ := third w (by omega)
    obtain ⟨x,c⟩ := covering (n-d)
    have h := (classify ha hb c (2*d)).mp l
    have bnd := verified.bounded ha hb c
    unfold Entry at h
    split at h
    · rename_i marked
      have eq := (verified.peak_cell ha hb c).mp marked
      exact ⟨eq.1,x,c.1,by have := eq.2; omega,h⟩
    · omega
  · rintro ⟨on,x,hx,rfl,limit⟩
    refine ⟨by omega,.inr (.inr ⟨by omega,?_⟩)⟩
    rw [Nat.add_sub_cancel,verified.classification ha hb,verified.at_peak ha hb on hx]
    exact limit

/-- In the sole exceptional unordered row the only winning move from the
third heap has size one. It occurs exactly when n-1 begins with F2,F4. -/
theorem three_four_third (n d : Nat) :
    ThirdWin 2 3 4 n d ↔
    d = 1 ∧ 0 < n ∧ index (n-1) = 2 ∧ index (parent (n-1)) = 4 := by
  unfold ThirdWin
  rw [three_four]
  unfold threshold34
  by_cases e : d = 1
  · subst d; split <;> (try split) <;> omega
  · split <;> (try split) <;> omega

end Workshop17.Zeckendorf
