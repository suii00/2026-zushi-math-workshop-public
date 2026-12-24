import CubeSemantics
import Short10Check
import Mathlib.Data.Fintype.Card

namespace PassNim.Large
open PassNim

theorem short10_profile_of_same
    {t : Certificate} (good : Valid t 4096) (origin : t.value false 0 0 = 0)
    {m : Machine} (correct : Correct m)
    {side x y d : Nat} (hx : head10Fits side x = true) (hy : head10Fits side y = true)
    (headBound : side ≤ 1024) (coverage : side * 2^d ≤ 4096)
    (same : m.run (encode 10 (head10 x)) = m.run (encode 10 (head10 y))) :
    short9Profile t (head10 x) d = short9Profile t (head10 y) d := by
  simp only [head10Fits, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  let r := 2^d
  have rpos : 0 < r := Nat.two_pow_pos _
  have coord {n low : Nat} (hn : n < side) (hl : low < r) : n*r+low < 4096 := by
    have mul := Nat.mul_le_mul_right r (show n+1 ≤ side by omega)
    rw [Nat.add_mul, Nat.one_mul] at mul
    change side*r ≤ 4096 at coverage
    omega
  simp only [short9Profile, forceNat_eq]
  apply digits_congr
  intro i hi
  have iu : i/r < r := (Nat.div_lt_iff_lt_mul rpos).2 hi
  have iv : i%r < r := Nat.mod_lt _ rpos
  apply digit_congr
  intro k hk
  let suffix : Heaps := ⟨i/r, i%r, k⟩
  have tailFit : fits d suffix := ⟨iu, iv, hk⟩
  have answer {q : Nat}
      (ha : (head10 q).a < side) (hb : (head10 q).b < side) (hc : (head10 q).c < side) :
      m.accept (m.run (encode 10 (head10 q) ++ encode d suffix)) ↔
        t.value true ((head10 q).a*r+i/r) ((head10 q).b*r+i%r) = (head10 q).c*r+k := by
    have headFit : fits 10 (head10 q) := by
      change (head10 q).a < 1024 ∧ (head10 q).b < 1024 ∧ (head10 q).c < 1024
      omega
    exact append_accept_iff_completion good origin correct (by decide) headFit tailFit
      (coord ha iu) (coord hb iv)
  have sameRun :
      m.run (encode 10 (head10 x) ++ encode d suffix) =
        m.run (encode 10 (head10 y) ++ encode d suffix) := by
    simpa only [Machine.run, List.foldl_append] using
      congrArg (fun s => (encode d suffix).foldl m.step s) same
  exact (answer hx.1.1 hx.1.2 hx.2).symm.trans
    ((congrArg m.accept sameRun).to_iff.trans (answer hy.1.1 hy.1.2 hy.2))

theorem short10_key_of_same
    {t : Certificate} (good : Valid t 4096) (origin : t.value false 0 0 = 0)
    {m : Machine} (correct : Correct m)
    {x y : Nat} (hx : head10Fits 1024 x = true) (hy : head10Fits 1024 y = true)
    (same : m.run (encode 10 (head10 x)) = m.run (encode 10 (head10 y))) :
    short10Key t x = short10Key t y := by
  simp only [short10Key,
    short10_profile_of_same good origin correct hx hy (d := 0) (by decide) (by decide) same,
    short10_profile_of_same good origin correct hx hy (d := 1) (by decide) (by decide) same,
    short10_profile_of_same good origin correct hx hy (d := 2) (by decide) (by decide) same]

theorem short10_increasing {t : Certificate} {entries : Nat → Nat} {total count i j : Nat}
    (all : Checked (short10Check t entries total) 0 count) (cap : count ≤ total)
    (hi : i < j) (hj : j < count) : short10Rank (entries i) < short10Rank (entries j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have prev := all j (Nat.zero_le _) (by omega)
    simp only [short10Check, forceNat_eq, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at prev
    have step := prev.2.resolve_left (by omega)
    by_cases eq : i = j
    · simpa [eq] using step
    · exact Nat.lt_trans (ih (by omega) (by omega)) step

theorem short10_injective {t : Certificate} (good : Valid t 4096)
    (origin : t.value false 0 0 = 0) {entries : Nat → Nat} {total count : Nat}
    (all : Checked (short10Check t entries total) 0 count) (cap : count ≤ total)
    (m : Machine) (correct : Correct m) :
    Function.Injective (fun i : Fin count => m.run (encode 10 (head10 (short10Code (entries i))))) := by
  intro i j equiv
  have left := all i (Nat.zero_le _) i.isLt
  have right := all j (Nat.zero_le _) j.isLt
  simp only [short10Check, forceNat_eq, Bool.and_eq_true, beq_iff_eq] at left right
  have ranks := short10_key_of_same good origin correct left.1.1 right.1.1 equiv
  rw [left.1.2, right.1.2] at ranks
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact False.elim ((Nat.ne_of_lt (short10_increasing all cap lt j.isLt)) ranks)
  · exact eq
  · exact False.elim ((Nat.ne_of_lt (short10_increasing all cap gt i.isLt)) ranks.symm)

theorem short10_bound {t : Certificate} (good : Valid t 4096)
    (origin : t.value false 0 0 = 0) {entries : Nat → Nat} {total count : Nat}
    (all : Checked (short10Check t entries total) 0 count) (cap : count ≤ total)
    (m : Machine) [Fintype m.State] (correct : Correct m) :
    count ≤ Fintype.card m.State := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective _ (short10_injective good origin all cap m correct)

#print axioms short10_bound
end PassNim.Large
