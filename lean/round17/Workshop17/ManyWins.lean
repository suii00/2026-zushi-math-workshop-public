import Workshop17.Spectrum

/-! An explicit family with a prescribed number of winning take sizes. -/
namespace Workshop17.Nim
open Workshop17.Zeckendorf

/-- s j adds j Fibonacci numbers at intervals of three indices. -/
def s : Nat → Nat
  | 0 => 0
  | j+1 => s j + F (14+3*j)

theorem s_next (j : Nat) : s (j+1) = s j + F (14+3*j) := rfl

theorem s_mono {i j : Nat} (h : i ≤ j) : s i ≤ s j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [s_next]; omega

theorem s_growth {i j : Nat} (h : i < j) : s i + 377 ≤ s j := by
  have l := s_mono h
  rw [s_next] at l
  have := fib_mono (i := 14) (j := 14+3*i) (by omega)
  rw [fib14] at this
  omega

private theorem triple (j : Nat) : 3*F j ≤ F (j+3) ∧ F (j+3) ≤ 5*F j ∨ j = 0 := by
  by_cases h : j = 0
  · exact .inr h
  have l := fib_step j
  have u := fib_prev (j := j) (by omega)
  have := fib_mono (i := j-1) (j := j) (by omega)
  have a := fib_rec j
  have b := fib_rec (j+1)
  change F (j+3) = F (j+1) + F (j+2) at b
  left; omega

theorem s_gap (i : Nat) : 2*s i + 8 < F (14+3*i) := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h := (triple (14+3*i)).resolve_right (by omega)
    rw [s_next,show 14+3*(i+1) = 14+3*i+3 by omega]
    omega

theorem s_upper (i : Nat) : s (i+2) ≤ 6*s (i+1) := by
  have h := (triple (14+3*i)).resolve_right (by omega)
  rw [s_next (i+1), s_next i,show 14+3*(i+1) = 14+3*i+3 by omega]
  omega

theorem s_tail {i m : Nat} (lt : i < m) :
    First (s m - s i) (14+3*i) (s m - s (i+1)) := by
  have h := s_mono lt
  refine ⟨by omega, ?_, ?_⟩
  · by_cases eq : m = i+1
    · rw [eq,Nat.sub_self]; exact .zero _
    · exact (s_tail (i := i+1) (m := m) (by omega)).mem.weaken (by omega)
  · rw [s_next] at h ⊢; omega
termination_by m-i
decreasing_by omega

theorem s_win {i m : Nat} (p : 0 < i) (lt : i < m) :
    Win 2 6 6 (s m - 8) (s i) := by
  have hp := s_growth p
  rw [show s 0 = 0 from rfl] at hp
  have h := s_growth lt
  have a := s_gap i
  have b := s_mono lt
  rw [s_next] at b
  apply (six_large (by omega) (by omega)).mpr
  rw [show s m - 8 - s i + 8 = s m - s i by omega]
  exact ⟨by omega,14+3*i,by omega,(s_tail lt).mem,by omega⟩

private theorem s_no_small {m d : Nat} (p : 0 < m) (w : Win 2 6 6 (s m - 8) d) :
    6 < d := by
  have f := s_tail p
  rw [show s 0 = 0 from rfl,Nat.sub_zero] at f
  have l := s_growth p
  rw [show s 0 = 0 from rfl] at l
  have h := six_peak_loss (r := 6) (f.mem.weaken (by decide)) (by omega)
  rw [f.index_eq] at h
  have lose := h.mpr ⟨by omega,by decide⟩
  exact Nat.lt_of_not_ge fun le => lose_iff.mp lose d le w

/-- There are no intervening moves. Consecutive candidates grow by at most
six, whereas two strict separations would require growth by more than nine. -/
theorem prescribed {m : Nat} (p : 0 < m) (d : Nat) :
    Win 2 6 6 (s m-8) d ↔ d = s m-8 ∨ ∃ i, 0 < i ∧ i < m ∧ d = s i := by
  have low := s_growth p
  rw [show s 0 = 0 from rfl] at low
  have last : Win 2 6 6 (s m-8) (s m-8) := jump (equal_zero (by decide) _) (by omega)
  constructor
  · intro w
    have big := s_no_small p w
    have dn := (third w (by omega)).1
    have below : ∀ j, j ≤ m → d ≤ s j → d = s m-8 ∨ ∃ i, 0 < i ∧ i < m ∧ d = s i := by
      intro j
      induction j with
      | zero => simp [s]; omega
      | succ j ih =>
        intro le upper
        by_cases h : d ≤ s j
        · exact ih (by omega) h
        let v := if j+1 = m then s m-8 else s (j+1)
        have next : Win 2 6 6 (s m-8) v := by
          unfold v; split
          · exact last
          · exact s_win (by omega) (by omega)
        by_cases eq : d = v
        · unfold v at eq
          split at eq
          · exact .inl eq
          · exact .inr ⟨j+1,by omega,by omega,eq⟩
        have lt : d < v := by
          apply Nat.lt_of_le_of_ne _ eq
          unfold v
          split
          · exact dn
          · exact upper
        have high := separated w next big lt
        have uv : v ≤ s (j+1) := by
          unfold v
          split
          · rename_i c; rw [c]; omega
          · exact Nat.le_refl _
        cases j with
        | zero =>
          change v ≤ s 1 at uv
          have hv := (third next (by omega)).1
          have f := s_tail p
          rw [show s 0 = 0 from rfl, Nat.sub_zero] at f
          have l := six_peak_loss (r := d) (f.mem.weaken (by decide)) (by omega)
          rw [f.index_eq] at l
          have val : F (14+3*0) = s 1 := by decide
          exact False.elim (lose_iff.mp (l.mpr ⟨by omega,by omega⟩) d (Nat.le_refl _) w)
        | succ j =>
          have prev := s_win (i := j+1) (m := m) (by omega) (by omega)
          have small := separated prev w (s_no_small p prev) (by omega)
          change v ≤ s (j+2) at uv
          have := s_upper j
          omega
    exact below m (Nat.le_refl _) (by omega)
  · rintro (rfl | ⟨i,ip,im,rfl⟩)
    · exact last
    · exact s_win ip im

end Workshop17.Nim
