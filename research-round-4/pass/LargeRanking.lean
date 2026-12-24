import LargeWords

namespace PassNim.Large
open PassNim

structure Family where
  code : Nat → Nat
  short : Nat → Nat
  long : Nat → Nat
  split : Nat → Bool

def Family.rank (w : Family) (i : Nat) := w.short i * 2^512 + w.long i

def recordCheck (t : Certificate) (w : Family) (count i : Nat) : Bool :=
  let c := w.code i
  prefixFits 256 c && (shortProfile t c == w.short i) &&
    (if w.split (w.short i) then prefixFits 128 c && (profile t c 3 == w.long i)
     else w.long i == 0) &&
    (i+1 >= count || w.rank i < w.rank (i+1))

theorem increasing {t : Certificate} {w : Family} {count i j : Nat}
    (checked : Checked (recordCheck t w count) 0 count) (hi : i<j) (hj : j<count) :
    w.rank i < w.rank j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := checked j (Nat.zero_le _) (by omega)
    simp only [recordCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    have hn := h.2.resolve_left (by omega)
    by_cases e : i=j
    · simpa [e] using hn
    · exact Nat.lt_trans (ih (by omega) (by omega)) hn

theorem injective {t : Certificate} {w : Family} {count : Nat}
    (checked : Checked (recordCheck t w count) 0 count) (good : Valid t 1024)
    (origin : t.value false 0 0 = 0) (m : Machine) (correct : Correct m) :
    ∀ {i j : Fin count}, m.run (encode 8 (wordHead (w.code i))) =
      m.run (encode 8 (wordHead (w.code j))) → i=j := by
  intro i j same
  have hi := checked i (Nat.zero_le _) i.isLt
  have hj := checked j (Nat.zero_le _) j.isLt
  simp only [recordCheck,Bool.and_eq_true,beq_iff_eq] at hi hj
  have hs := short_eq good origin correct hi.1.1.1 hj.1.1.1 same
  rw [hi.1.1.2,hj.1.1.2] at hs
  have hr : w.long i = w.long j := by
    have li := hi.1.2
    have lj := hj.1.2
    by_cases split : w.split (w.short i)=true
    · have sj : w.split (w.short j)=true := hs ▸ split
      simp [split,sj] at li lj
      have hh := profile_eq good origin correct (d:=3) li.1 lj.1 (by decide) (by decide) same
      rwa [li.2,lj.2] at hh
    · have sj : ¬ w.split (w.short j)=true := hs ▸ split
      simp [split,sj] at li lj
      exact li.trans lj.symm
  have rankEq : w.rank i=w.rank j := by simp only [Family.rank,hs,hr]
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · have := increasing checked h j.isLt; omega
  · exact h
  · have := increasing checked h i.isLt; omega

end PassNim.Large
