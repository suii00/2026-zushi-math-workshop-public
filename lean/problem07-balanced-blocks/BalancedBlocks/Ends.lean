import BalancedBlocks.Alternating

namespace BalancedBlocks

private theorem twoSquaresAtEnd {l r s : List Bool} {a b : Bool} {k : Nat}
    (h : s <:+: l ++ word (List.replicate k a) ++ r)
    (hd : [b, b] <:+: s) (hs : IsAbelianSquare s) (hn : s.length = 6) :
    k + 1 ≤ theta (l ++ word (List.replicate k a) ++ r) := by
  let u := word (List.replicate k a)
  let w := l ++ u ++ r
  have hsub : u <:+: w := ⟨l, r, rfl⟩
  have h1 : [b, b] ∉ squareFactors u := fun ht =>
    no_double_word_replicate k a b ((squareFactors_spec _ _).mp ht).1
  have h2 : s ∉ squareFactors u := fun ht =>
    no_double_word_replicate k a b (hd.trans ((squareFactors_spec _ _).mp ht).1)
  have hne : [b, b] ≠ s := by rintro rfl; simp at hn
  have hb := gain hsub [[b, b], s] (by simp [hne]) (by
    intro t ht
    apply (squareFactors_spec _ _).mpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨hd.trans h, [b], [b], rfl, List.Perm.refl _, by simp⟩
    · exact ⟨h, hs⟩) (by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact h1
    · exact h2)
  change 2 + theta (word (List.replicate k a)) ≤ theta w at hb
  rw [theta_replicate] at hb
  change k + 1 ≤ theta w
  omega

private theorem word_replicate_succ (n : Nat) (a : Bool) :
    word (List.replicate (n + 1) a) =
      [a] ++ word (List.replicate n (!a)) ++ [!a] := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp_all [word, block, List.replicate_succ]
    cases a <;> simp_all

private theorem endsList (a : Bool) {l : List Bool} (hl : l.length ≤ 1) :
    l = [a] ∨ l = [] ∨ l = [!a] := by
  match l with
  | [] => exact Or.inr (Or.inl rfl)
  | [b] => cases a <;> cases b <;> simp
  | _ :: _ :: _ => simp at hl

/-- A break in alternation at either endpoint gives new squares of lengths 2 and 6. -/
theorem constantInterior {l r : List Bool} (a : Bool) (k : Nat) (hk : 4 ≤ k)
    (hl : l.length ≤ 1) (hr : r.length ≤ 1) :
    (∃ b : Bool, l ++ word (List.replicate k a) ++ r =
      alt b (l ++ word (List.replicate k a) ++ r).length) ∨
      k + 1 ≤ theta (l ++ word (List.replicate k a) ++ r) := by
  rcases endsList a hl with rfl | hleft
  · right
    refine twoSquaresAtEnd (s := [a, a, !a, a, !a, a]) (b := a) ?_
      ⟨[], [!a, a, !a, a], rfl⟩ ⟨[a, a, !a], [a, !a, a], rfl, ?_, by simp⟩ rfl
    · refine ⟨[], [!a] ++ word (List.replicate (k - 3) a) ++ r, ?_⟩
      conv => rhs; rw [show k = 3 + (k - 3) by omega, ← List.replicate_append_replicate, word_append]
      simp [List.replicate_succ, word, block]
    · cases a <;> decide +kernel
  rcases endsList (!a) hr with rfl | hright
  · right
    refine twoSquaresAtEnd (s := [!a, a, !a, a, !a, !a]) (b := !a) ?_
      ⟨[!a, a, !a, a], [], rfl⟩ ⟨[!a, a, !a], [a, !a, !a], rfl, ?_, by simp⟩ rfl
    · refine ⟨l ++ word (List.replicate (k - 3) a) ++ [a], [], ?_⟩
      conv => rhs; rw [show k = (k - 3) + 3 by omega, ← List.replicate_append_replicate, word_append]
      simp [List.replicate_succ, word, block]
    · cases a <;> decide +kernel
  left
  rw [Bool.not_not] at hright
  apply factor_alt (b := !a) (N := 2 * (k + 1))
  rw [← word_replicate_eq_alt, word_replicate_succ, Bool.not_not]
  rcases hleft with rfl | rfl <;> rcases hright with rfl | rfl
  · exact ⟨[!a], [a], by simp⟩
  · exact ⟨[!a], [], by simp⟩
  · exact ⟨[], [a], by simp⟩
  · exact ⟨[], [], by simp⟩

end BalancedBlocks
