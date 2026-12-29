import BalancedBlocks.Basic

namespace BalancedBlocks

theorem length_alt (b : Bool) (n : Nat) : (alt b n).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [alt, ih]

theorem word_replicate_eq_alt (n : Nat) (b : Bool) :
    word (List.replicate n b) = alt b (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, word, ih]
    simp [alt, block, Nat.mul_add]

theorem alt_take (b : Bool) (n k : Nat) (h : k ≤ n) :
    (alt b n).take k = alt b k := by
  induction n generalizing b k with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp [alt]
      rw [ih (b := !b) (k := k) (by omega)]

theorem alt_drop (b : Bool) (n i : Nat) (h : i ≤ n) :
    (alt b n).drop i = alt (if i % 2 = 0 then b else !b) (n - i) := by
  induction i generalizing n b with
  | zero => simp
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp [alt]
      rw [ih (b := !b) (n := n) (by omega)]
      by_cases hi : i % 2 = 0
      · have hi1 : (i + 1) % 2 = 1 := by omega
        simp [hi, hi1]
      · have hi1 : i % 2 = 1 := by omega
        have hi0 : (i + 1) % 2 = 0 := by omega
        simp [hi0, hi1]

theorem eq_drop_take_of_infix {w W : List Bool} (h : w <:+: W) :
    ∃ i : Nat, w = (W.drop i).take w.length ∧ i + w.length ≤ W.length := by
  obtain ⟨pre, post, hw⟩ := h
  refine ⟨pre.length, ?_, ?_⟩
  · rw [← hw]
    simp
  · have hl := congrArg List.length hw
    simp only [List.length_append] at hl
    omega

theorem factor_alt {b : Bool} {N : Nat} {s : List Bool} (h : s <:+: alt b N) :
    ∃ c : Bool, s = alt c s.length := by
  obtain ⟨i, hi, hin⟩ := eq_drop_take_of_infix h
  rw [length_alt] at hin
  have hiN : i ≤ N := by omega
  have hlen : s.length ≤ N - i := by omega
  refine ⟨if i % 2 = 0 then b else !b, ?_⟩
  exact hi.trans (by rw [alt_drop b N i hiN, alt_take _ _ _ hlen])

theorem no_double_alt (b : Bool) (N : Nat) (c : Bool) : ¬ [c, c] <:+: alt b N := by
  intro h
  obtain ⟨d, hd⟩ := factor_alt h
  have hd' : alt d 2 = [c, c] := by simpa using hd.symm
  cases d <;> cases c <;> simp [alt] at hd'

theorem no_double_word_replicate (n : Nat) (a c : Bool) :
    ¬ [c, c] <:+: word (List.replicate n a) := by
  rw [word_replicate_eq_alt]
  exact no_double_alt a (2 * n) c

theorem count_alt (b q : Bool) (n : Nat) :
    (alt b n).count q = if b = q then (n + 1) / 2 else n / 2 := by
  induction n generalizing b with
  | zero => cases b <;> cases q <;> simp [alt]
  | succ n ih =>
    cases b <;> cases q <;> simp [alt, ih] <;> omega

theorem isSquare_alt_of_even (b : Bool) (h : Nat) (hh : h % 2 = 0) (hp : 0 < h) :
    IsAbelianSquare (alt b (2 * h)) := by
  refine ⟨alt b h, alt b h, ?_, List.Perm.refl _, by rw [length_alt]; exact hp⟩
  have hsplit := List.take_append_drop h (alt b (2 * h))
  rw [alt_take b (2 * h) h (by omega), alt_drop b (2 * h) h (by omega)] at hsplit
  have hsub : 2 * h - h = h := by omega
  simp [hh, hsub] at hsplit
  exact hsplit.symm

theorem alt_isSquare_iff (b : Bool) (h : Nat) :
    IsAbelianSquare (alt b (2 * h)) ↔ 0 < h ∧ h % 2 = 0 := by
  constructor
  · rintro ⟨x, y, hw, hp, hx⟩
    have htotal : x.length + y.length = 2 * h := by
      have hl := congrArg List.length hw
      simp only [List.length_append, length_alt] at hl
      exact hl.symm
    have hxy := hp.length_eq
    have hxlen : x.length = h := by omega
    have hylen : y.length = h := by omega
    have hxpos : 0 < h := by omega
    have hc := List.perm_iff_count.mp hp b
    have hprefix : x = alt b h := by
      have ht := congrArg (List.take h) hw
      rw [alt_take b (2 * h) h (by omega)] at ht
      simpa [hxlen] using ht.symm
    have hsuffix : y = alt (if h % 2 = 0 then b else !b) h := by
      have hd := congrArg (List.drop h) hw
      rw [alt_drop b (2 * h) h (by omega)] at hd
      have hsub : 2 * h - h = h := by omega
      rw [hsub] at hd
      simpa [hxlen] using hd.symm
    by_cases hh : h % 2 = 0
    · exact ⟨hxpos, hh⟩
    · have hh1 : h % 2 = 1 := by omega
      simp [hh1] at hsuffix
      rw [hprefix, hsuffix, count_alt, count_alt] at hc
      cases b <;> simp at hc <;> omega
  · rintro ⟨hp, hh⟩
    exact isSquare_alt_of_even b h hh hp

/-- All the candidates with a given first letter. -/
private def phase (b : Bool) (n : Nat) :=
  (List.range (n / 4)).map fun i => alt b (4 * (i + 1))

private theorem mem_phase {b : Bool} {s : List Bool} {n : Nat} :
    s ∈ phase b n ↔ ∃ i, i < n / 4 ∧ alt b (4 * (i + 1)) = s := by
  simp [phase]

private theorem phase_nodup (b : Bool) (n : Nat) : (phase b n).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ List.nodup_range
  intro i j hij h
  have he := congrArg List.length h
  simp only [length_alt] at he
  exact hij (by omega)

/-- Every shorter alternating factor has two possible starts. At full length
only the phase starting with the first letter is available. -/
private theorem phase_spec (b : Bool) (n : Nat) (s : List Bool) :
    s ∈ squareFactors (alt b n) ↔ s ∈ phase b n ++ phase (!b) (n - 1) := by
  rw [squareFactors_spec, List.mem_append]
  constructor
  · rintro ⟨hf, hsq⟩
    obtain ⟨c, hc⟩ := factor_alt hf
    obtain ⟨x, y, hxy, hp, hx⟩ := hsq
    have hlen : s.length = 2 * x.length := by
      rw [hxy, List.length_append, hp.length_eq, Nat.two_mul]
    have he : 0 < x.length ∧ x.length % 2 = 0 := by
      apply (alt_isSquare_iff c x.length).mp
      rw [← hlen, ← hc]
      exact ⟨x, y, hxy, hp, hx⟩
    have hle := hf.length_le
    rw [length_alt] at hle
    let i := x.length / 2 - 1
    have h4 : s.length = 4 * (i + 1) := by dsimp [i]; omega
    by_cases ht : s.length = n
    · left
      apply mem_phase.mpr
      exact ⟨i, by omega, by rw [← h4, ht]; exact (hf.eq_of_length (by rw [length_alt, ht])).symm⟩
    · by_cases hcb : c = b
      · exact Or.inl (mem_phase.mpr ⟨i, by omega, by rw [← hcb, ← h4]; exact hc.symm⟩)
      · have h' : c = !b := by cases b <;> cases c <;> simp at hcb ⊢
        exact Or.inr (mem_phase.mpr ⟨i, by omega, by rw [← h', ← h4]; exact hc.symm⟩)
  · have first (c : Bool) (m : Nat) (hs : s ∈ phase c m) :
        s <:+: alt c m ∧ IsAbelianSquare s := by
      obtain ⟨i, hi, rfl⟩ := mem_phase.mp hs
      constructor
      · rw [← alt_take c m (4 * (i + 1)) (by omega)]
        exact (List.take_prefix _ _).isInfix
      · rw [show 4 * (i + 1) = 2 * (2 * (i + 1)) by omega]
        exact isSquare_alt_of_even _ _ (by omega) (by omega)
    rintro (hs | hs)
    · exact first b n hs
    · obtain ⟨hf, hq⟩ := first (!b) (n - 1) hs
      refine ⟨hf.trans ?_, hq⟩
      cases n with
      | zero => exact ⟨[], [], rfl⟩
      | succ n => exact ⟨[b], [], by simp [alt]⟩

theorem altExact (n : Nat) (b : Bool) :
    InLanguage (alt b n) ∧ theta (alt b n) = altMinimum n := by
  constructor
  · refine ⟨List.replicate n b, ?_⟩
    rw [word_replicate_eq_alt, ← alt_take b (2 * n) n (by omega)]
    exact (List.take_prefix _ _).isInfix
  · have hd : (phase b n ++ phase (!b) (n - 1)).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨phase_nodup _ _, phase_nodup _ _, ?_⟩
      intro s hs t ht
      obtain ⟨i, _, rfl⟩ := mem_phase.mp hs
      obtain ⟨j, _, rfl⟩ := mem_phase.mp ht
      intro h
      have he := congrArg List.head? h
      rw [Nat.mul_succ, Nat.mul_succ] at he
      cases b <;> simp [alt] at he
    have he : theta (alt b n) = (phase b n ++ phase (!b) (n - 1)).length :=
      Nat.le_antisymm
        ((nodup_squareFactors _).length_le_of_subset (fun {_} h => (phase_spec b n _).mp h))
        (hd.length_le_of_subset (fun {_} h => (phase_spec b n _).mpr h))
    simpa [phase, altMinimum] using he

theorem theta_replicate (k : Nat) (b : Bool) :
    theta (word (List.replicate k b)) = k - 1 := by
  rw [word_replicate_eq_alt, (altExact _ _).2, altMinimum]
  omega

end BalancedBlocks
