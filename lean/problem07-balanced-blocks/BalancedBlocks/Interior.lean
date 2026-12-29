import BalancedBlocks.Alternating

namespace BalancedBlocks

theorem count_word (bs : List Bool) (q : Bool) : (word bs).count q = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> cases q <;> simp [word, block, ih]

theorem word_perm_of_length_eq {xs ys : List Bool} (h : xs.length = ys.length) :
    (word xs).Perm (word ys) := by
  rw [List.perm_iff_count]
  intro q
  rw [count_word, count_word, h]

theorem isSquare_word_of_length (bs : List Bool) (k : Nat)
    (hlen : bs.length = 2 * k) (hk : 0 < k) : IsAbelianSquare (word bs) := by
  let xs := bs.take k
  let ys := bs.drop k
  have hk_le : k ≤ bs.length := by omega
  have hxs : xs.length = k := by simp [xs, List.length_take, Nat.min_eq_left hk_le]
  have hys : ys.length = k := by simp [ys, List.length_drop, hlen]; omega
  have hperm : (word xs).Perm (word ys) := word_perm_of_length_eq (hxs.trans hys.symm)
  have hword : word bs = word xs ++ word ys := by
    rw [← word_append]
    congr 1
    exact (List.take_append_drop k bs).symm
  refine ⟨word xs, word ys, hword, hperm, ?_⟩
  rw [length_word, hxs]
  omega

theorem shift_eq {cs : List Bool} {a b : Bool} (h : cs ++ [b] = a :: cs) :
    (∀ c ∈ cs, c = a) ∧ b = a := by
  induction cs generalizing a with
  | nil => simp_all
  | cons c cs ih =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨hca, htail⟩ := h
    obtain ⟨hcs, hb⟩ := ih (a := c) htail
    subst a
    refine ⟨?_, hb⟩
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact rfl
    · exact hcs d hd

private theorem word_inj {xs ys : List Bool} (h : word xs = word ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [word, block]
  | cons x xs ih =>
    cases ys with
    | nil => simp [word, block] at h
    | cons y ys =>
      simp only [word, block, List.cons_append, List.nil_append, List.cons.injEq] at h
      rw [h.1, ih h.2.2]

/-- The longest suffix containing an even number of blocks is new unless
the prefix and the suffix are identical, forcing every block to agree. -/
private theorem extend {cs : List Bool} (b : Bool)
    (hn : 4 ≤ cs.length) (hne : ¬∃ a, cs = List.replicate cs.length a) :
    1 + theta (word cs) ≤ theta (word (cs ++ [b])) := by
  have step (s : List Bool) (hf : s <:+: word (cs ++ [b])) (hq : IsAbelianSquare s)
      (fresh : ¬ s <:+: word cs) : 1 + theta (word cs) ≤ theta (word (cs ++ [b])) := by
    apply gain (u := word cs) (extra := [s]) ⟨[], word [b], by simp [word_append]⟩ (by simp)
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact (squareFactors_spec _ _).mpr ⟨hf, hq⟩
    · intro x hx hm
      obtain rfl := List.mem_singleton.mp hx
      exact fresh ((squareFactors_spec _ _).mp hm).1
  by_cases hp : cs.length % 2 = 0
  · obtain ⟨a, ds, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < cs.length))
    apply step (word (ds ++ [b])) ⟨block a, [], by simp [word]⟩
    · apply isSquare_word_of_length _ ((ds.length + 1) / 2)
      all_goals simp only [List.length_cons, List.length_append, List.length_nil] at *; omega
    · intro hf
      have h := word_inj (hf.eq_of_length (by simp [length_word]))
      have hh := (shift_eq h).1
      exact hne ⟨a, List.eq_replicate_of_mem (by
        intro x hx
        exact (List.mem_cons.mp hx).elim id (hh x))⟩
  · apply step (word (cs ++ [b])) ⟨[], [], by simp⟩
    · apply isSquare_word_of_length _ ((cs.length + 1) / 2)
      · simp; omega
      · omega
    · intro hf
      have := hf.length_le
      simp [length_word] at this
      omega

/-- At the first switch after at least three identical blocks, the double
letter and both aligned suffixes of lengths four and eight are new. -/
private theorem firstSwitch (k : Nat) (a : Bool) (hk : 3 ≤ k) :
    k + 2 ≤ theta (word (List.replicate k a ++ [!a])) := by
  let u := word (List.replicate k a)
  let v := word [a, a, a, !a]
  let w := word (List.replicate k a ++ [!a])
  let extra := [[!a, !a], word [a, !a], v]
  have hu : u <:+: w := ⟨[], word [!a], by simp [u, w, word_append]⟩
  have hv : v <:+: w := by
    refine ⟨word (List.replicate (k - 3) a), [], ?_⟩
    have cut : List.replicate k a = List.replicate (k - 3) a ++ List.replicate 3 a := by
      rw [List.replicate_append_replicate, show k - 3 + 3 = k by omega]
    simp only [w, cut, List.append_assoc, word_append, List.append_nil]
    rfl
  have found : extra ⊆ squareFactors v := by
    intro s hs
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> dsimp [v] <;> cases a <;> decide +kernel
  have fresh : ∀ s ∈ extra, s ∉ squareFactors u := by
    intro s hs hm
    apply no_double_word_replicate k a (!a)
    apply List.IsInfix.trans _ ((squareFactors_spec u s).mp hm).1
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨[], [], rfl⟩
    · exact ⟨[a], [!!a], rfl⟩
    · exact ⟨[a, !a, a, !a, a], [!!a], rfl⟩
  have h := gain hu extra (by dsimp [extra, v]; cases a <;> decide +kernel)
    (fun {_} ht => squares_mono hv (found ht)) fresh
  change 3 + theta (word (List.replicate k a)) ≤ theta w at h
  rw [theta_replicate] at h
  change k + 2 ≤ theta w
  omega

private theorem four (a b c d : Bool) :
    (b = a ∧ c = a ∧ d = a) ∨ 5 ≤ theta (word [a, b, c, d]) := by
  decide +revert +kernel

theorem interior (cs : List Bool) (hn : 4 ≤ cs.length) :
    (∃ a, cs = List.replicate cs.length a) ∨ cs.length + 1 ≤ theta (word cs) := by
  suffices aux : ∀ ds : List Bool, 4 ≤ ds.reverse.length →
      (∃ a, ds.reverse = List.replicate ds.reverse.length a) ∨
        ds.reverse.length + 1 ≤ theta (word ds.reverse) by
    simpa using aux cs.reverse (by simpa)
  intro ds
  induction ds with
  | nil => simp
  | cons b ds ih =>
    rw [List.reverse_cons]
    intro h
    simp only [List.length_append, List.length_singleton] at h ⊢
    by_cases hlen : 4 ≤ ds.reverse.length
    · by_cases hc : ∃ a, ds.reverse = List.replicate ds.reverse.length a
      · obtain ⟨a, ha⟩ := hc
        by_cases hb : b = a
        · exact Or.inl ⟨a, by rw [List.replicate_succ', ← ha, hb]⟩
        · have hba : b = !a := by cases a <;> cases b <;> simp at hb ⊢
          exact Or.inr (by simpa only [← ha, ← hba] using firstSwitch ds.reverse.length a (by omega))
      · have hstep := extend b hlen hc
        have hprev := (ih hlen).resolve_left hc
        right
        omega
    · have he : ds.reverse.length = 3 := by omega
      generalize ds.reverse = xs at he ⊢
      match xs with
      | [x, y, z] =>
        rcases four x y z b with ⟨hy, hz, hb⟩ | h4
        · exact Or.inl ⟨x, by rw [hy, hz, hb]; rfl⟩
        · exact Or.inr h4
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at he

end BalancedBlocks
