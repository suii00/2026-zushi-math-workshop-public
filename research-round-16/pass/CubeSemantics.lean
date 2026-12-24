import LargeWords

namespace PassNim.Large

open PassNim

/-- A completion table certified through the first two decoded heaps resolves a suffix
in the original coordinate order. The third decoded heap need not be a table index. -/
theorem append_accept_iff_completion {t : Certificate} {tableSide : Nat}
    (good : Valid t tableSide) (origin : t.value false 0 0 = 0)
    {m : Machine} (correct : Correct m)
    {prefixWidth suffixWidth : Nat} {head tail : Heaps}
    (nonempty : 0 < prefixWidth) (headFit : fits prefixWidth head)
    (tailFit : fits suffixWidth tail)
    (firstFit : (combine head suffixWidth tail).a < tableSide)
    (secondFit : (combine head suffixWidth tail).b < tableSide) :
    m.accept (m.run (encode prefixWidth head ++ encode suffixWidth tail)) ↔
      t.value true (combine head suffixWidth tail).a (combine head suffixWidth tail).b =
        (combine head suffixWidth tail).c := by
  have headNonempty : encode prefixWidth head ≠ [] := by
    cases prefixWidth with
    | zero => omega
    | succ w => simp [encode]
  have decoded :
      decode (encode prefixWidth head ++ encode suffixWidth tail) =
        combine head suffixWidth tail := by
    have initial : combine ⟨0, 0, 0⟩ prefixWidth head = head := by
      cases head
      simp [combine]
    unfold decode
    rw [List.foldl_append, read_encode _ _ _ headFit, initial, read_encode _ _ _ tailFit]
  have answer := correct (encode prefixWidth head ++ encode suffixWidth tail)
    (by simp [headNonempty])
  rw [decoded] at answer
  exact answer.trans (completion_correct good origin true _ _ _ firstFit secondFit)

/-- Equality of the internal states reached by two prefixes implies equality of the
profiles computed with a table covering their continuations. -/
theorem covered_profile_eq {t : Certificate} {tableSide : Nat}
    (good : Valid t tableSide) (origin : t.value false 0 0 = 0)
    {m : Machine} (correct : Correct m)
    {side x y d : Nat} (hx : prefixFits side x = true) (hy : prefixFits side y = true)
    (width : side ≤ 256) (coverage : side * 2^d ≤ tableSide)
    (same : m.run (encode 8 (wordHead x)) = m.run (encode 8 (wordHead y))) :
    profile t x d = profile t y d := by
  simp only [prefixFits, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  let r := 2^d
  have hr : 0 < r := Nat.two_pow_pos _
  have coord {q low : Nat} (hq : q < side) (hl : low < r) :
      q * r + low < tableSide := by
    have step := Nat.mul_le_mul_right r (show q + 1 ≤ side by omega)
    rw [Nat.add_mul, Nat.one_mul] at step
    change side * r ≤ tableSide at coverage
    omega
  apply digits_congr
  intro i hi
  have hu : i / r < r := (Nat.div_lt_iff_lt_mul hr).2 hi
  have hv : i % r < r := Nat.mod_lt _ hr
  apply digit_congr
  intro k hk
  let tail : Heaps := ⟨i / r, i % r, k⟩
  have tailFit : fits d tail := ⟨hu, hv, hk⟩
  have answer {q : Nat}
      (ha : (wordHead q).a < side) (hb : (wordHead q).b < side)
      (hc : (wordHead q).c < side) :
      m.accept (m.run (encode 8 (wordHead q) ++ encode d tail)) ↔
        t.value true ((wordHead q).a * r + i / r) ((wordHead q).b * r + i % r) =
          (wordHead q).c * r + k := by
    have headFit : fits 8 (wordHead q) := by
      change (wordHead q).a < 256 ∧ (wordHead q).b < 256 ∧ (wordHead q).c < 256
      omega
    exact append_accept_iff_completion good origin correct (by decide) headFit tailFit
      (coord ha hu) (coord hb hv)
  have sameRun :
      m.run (encode 8 (wordHead x) ++ encode d tail) =
        m.run (encode 8 (wordHead y) ++ encode d tail) := by
    simpa only [Machine.run, List.foldl_append] using
      congrArg (fun state => (encode d tail).foldl m.step state) same
  exact (answer hx.1.1 hx.1.2 hx.2).symm.trans
    ((congrArg m.accept sameRun).to_iff.trans (answer hy.1.1 hy.1.2 hy.2))

theorem cube_profile4_eq {t : Certificate}
    (good : Valid t 2048) (origin : t.value false 0 0 = 0)
    {m : Machine} (correct : Correct m)
    {x y : Nat} (hx : prefixFits 128 x = true) (hy : prefixFits 128 y = true)
    (same : m.run (encode 8 (wordHead x)) = m.run (encode 8 (wordHead y))) :
    profile t x 4 = profile t y 4 :=
  covered_profile_eq good origin correct hx hy (by decide) (by decide) same

end PassNim.Large
