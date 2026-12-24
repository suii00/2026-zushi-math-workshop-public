import PassWords

namespace PassNim

structure Witnesses where
  code : Nat → Nat
  mask : Nat → Nat

def witnessCheck (t : Certificate) (w : Witnesses) (count i : Nat) : Bool :=
  prefixBound (w.code i) && (signature t (w.code i) == w.mask i) &&
    (i+1 >= count || w.mask i < w.mask (i+1))

theorem masks_increasing {t : Certificate} {w : Witnesses} {count i j : Nat}
    (verified : Checked (witnessCheck t w count) 0 count) (hi : i<j) (hj : j<count) :
    w.mask i < w.mask j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := verified j (Nat.zero_le _) (by omega)
    simp only [witnessCheck,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      decide_eq_true_eq] at h
    have final := h.2.resolve_left (by omega)
    by_cases e : i=j
    · simpa [e] using final
    · exact Nat.lt_trans (ih (by omega) (by omega)) final

theorem prefix_state_injective {t : Certificate} {w : Witnesses} {count : Nat}
    (verified : Checked (witnessCheck t w count) 0 count) (valid : Valid t 332)
    (origin : t.value false 0 0 = 0) (m : Machine) (correct : Correct m) :
    ∀ {i j : Fin count}, m.run (encode 7 (unpackPrefix (w.code i))) =
      m.run (encode 7 (unpackPrefix (w.code j))) → i = j := by
  intro i j same
  have hi := verified i (Nat.zero_le _) i.isLt
  have hj := verified j (Nat.zero_le _) j.isLt
  simp only [witnessCheck,Bool.and_eq_true,beq_iff_eq] at hi hj
  have he := signature_eq_of_run_eq valid origin correct hi.1.1 hj.1.1 same
  rw [hi.1.2,hj.1.2] at he
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · have := masks_increasing verified h j.isLt; omega
  · exact h
  · have := masks_increasing verified h i.isLt; omega

end PassNim
