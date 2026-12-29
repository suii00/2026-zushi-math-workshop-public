import Std

namespace BalancedBlocks

/-- A two-letter block with one occurrence of each Boolean letter. -/
def block (b : Bool) : List Bool := [b, !b]

/-- The word obtained by concatenating the blocks selected by `bs`. -/
def word : List Bool → List Bool
  | [] => []
  | b :: bs => block b ++ word bs

/-- A nonempty word split into two anagrammatic halves. -/
def IsAbelianSquare (w : List Bool) : Prop :=
  ∃ x y : List Bool, w = x ++ y ∧ x.Perm y ∧ 0 < x.length

/-- All distinct nonempty abelian-square factors, computed by enumeration. -/
def squareFactors (w : List Bool) : List (List Bool) :=
  ((List.range w.length).flatMap fun i =>
    (List.range ((w.length - i) / 2)).filterMap fun k =>
      let h := k + 1
      let x := (w.drop i).take h
      let y := (w.drop (i + h)).take h
      if x.Perm y then some (x ++ y) else none).eraseDups

/-- The alternating word of length `n`, starting with `b`. -/
def alt : Bool → Nat → List Bool
  | _, 0 => []
  | b, n + 1 => b :: alt (!b) n

/-- The number of distinct nonempty abelian-square factors. -/
def theta (w : List Bool) : Nat := (squareFactors w).length

/-- The language contains all contiguous factors, including the empty word. -/
def InLanguage (w : List Bool) : Prop := ∃ bs, w <:+: word bs

/-- Natural subtraction gives the correct value also for the empty word. -/
def altMinimum (n : Nat) : Nat := n / 4 + (n - 1) / 4

theorem word_append (xs ys : List Bool) : word (xs ++ ys) = word xs ++ word ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, word, ih, List.append_assoc]

theorem length_word (bs : List Bool) : (word bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [word, block, ih, Nat.mul_add]

private theorem mem_squareFactors (w s : List Bool) :
    s ∈ squareFactors w ↔
    ∃ i k : Nat, i < w.length ∧ k < (w.length - i) / 2 ∧
      let x := (w.drop i).take (k + 1)
      let y := (w.drop (i + (k + 1))).take (k + 1)
      x.Perm y ∧ s = x ++ y := by
  simp only [squareFactors, List.mem_eraseDups, List.mem_flatMap,
    List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, k, hk, h⟩
    refine ⟨i, k, hi, hk, ?_⟩
    split at h <;> simp_all
  · rintro ⟨i, k, hi, hk, hp, hs⟩
    exact ⟨i, hi, k, hk, by simp [hp, hs]⟩

private theorem mem_of_factor (w pre x y post : List Bool)
    (hw : w = pre ++ (x ++ y) ++ post) (hp : x.Perm y) (hx : 0 < x.length) :
    x ++ y ∈ squareFactors w := by
  obtain rfl := hw
  have he := hp.length_eq
  have hk : x.length - 1 + 1 = x.length := by omega
  apply (mem_squareFactors _ _).mpr
  refine ⟨pre.length, x.length - 1, ?_, ?_, ?_⟩
  · simp; omega
  · simp; omega
  · simp only [hk, List.append_assoc, List.drop_length_add_append,
      List.drop_left, List.take_left]
    simpa [he] using hp

theorem squareFactors_spec (w s : List Bool) :
    s ∈ squareFactors w ↔ s <:+: w ∧ IsAbelianSquare s := by
  constructor
  · intro hs
    obtain ⟨i, k, hi, hk, h⟩ := (mem_squareFactors w s).mp hs
    dsimp only at h
    obtain ⟨hp, rfl⟩ := h
    have hbound : i + 2 * (k + 1) ≤ w.length := by omega
    have hxlen : ((w.drop i).take (k + 1)).length = k + 1 := by
      rw [List.length_take, List.length_drop]
      have hle : k + 1 ≤ w.length - i := by omega
      exact Nat.min_eq_left hle
    have hdrop : w.drop (i + (k + 1)) = (w.drop i).drop (k + 1) := by
      symm
      exact List.drop_drop
    have hcat : (w.drop i).take (k + 1) ++ (w.drop (i + (k + 1))).take (k + 1) =
        (w.drop i).take (2 * (k + 1)) := by
      have htake := (List.take_add (l := w.drop i) (i := k + 1) (j := k + 1)).symm
      rw [← hdrop] at htake
      simpa [Nat.two_mul] using htake
    have hfactor : (w.drop i).take (k + 1) ++ (w.drop (i + (k + 1))).take (k + 1) <:+: w := by
      rw [hcat]
      exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
    exact ⟨hfactor, ⟨_, _, rfl, hp, by omega⟩⟩
  · rintro ⟨hfactor, x, y, rfl, hp, hx⟩
    obtain ⟨pre, post, hw⟩ := hfactor
    exact mem_of_factor w pre x y post hw.symm hp hx

private theorem deduplicated {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | x :: tail =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨by simp, deduplicated _⟩
  termination_by xs.length
  decreasing_by
    have h := List.length_filter_le (fun b => !(b == x)) tail
    simp
    omega

theorem nodup_squareFactors (w : List Bool) : (squareFactors w).Nodup := by
  exact deduplicated _

theorem squares_mono {u w : List Bool} (h : u <:+: w) :
    squareFactors u ⊆ squareFactors w := by
  intro s hs
  obtain ⟨hf, hq⟩ := (squareFactors_spec u s).mp hs
  exact (squareFactors_spec w s).mpr ⟨hf.trans h, hq⟩

theorem theta_mono_factor {u w : List Bool} (h : u <:+: w) : theta u ≤ theta w :=
  (nodup_squareFactors u).length_le_of_subset (squares_mono h)

/-- Count new square factors on top of all the old ones. -/
theorem gain {u w : List Bool} (h : u <:+: w) (extra : List (List Bool))
    (hd : extra.Nodup) (hs : extra ⊆ squareFactors w)
    (fresh : ∀ s ∈ extra, s ∉ squareFactors u) :
    extra.length + theta u ≤ theta w := by
  have hn : (extra ++ squareFactors u).Nodup :=
    List.nodup_append.mpr ⟨hd, nodup_squareFactors u, by
      intro s h₁ t h₂ he
      exact fresh s h₁ (he.symm ▸ h₂)⟩
  have sub : extra ++ squareFactors u ⊆ squareFactors w := by
    intro t ht
    exact (List.mem_append.mp ht).elim (fun e => hs e) (fun e => squares_mono h e)
  simpa only [List.length_append, theta] using hn.length_le_of_subset sub

private theorem drop_blocks (bs : List Bool) (n : Nat) :
    ∃ l cs : List Bool, (word bs).drop n = l ++ word cs ∧ l.length ≤ 1 := by
  induction bs generalizing n with
  | nil => exact ⟨[], [], by simp [word], by simp⟩
  | cons b bs ih =>
    match n with
    | 0 => exact ⟨[], b :: bs, rfl, by simp⟩
    | 1 => exact ⟨[!b], bs, rfl, by simp⟩
    | m + 2 => exact ih m

private theorem take_blocks (bs : List Bool) (n : Nat) :
    ∃ cs r : List Bool, (word bs).take n = word cs ++ r ∧ r.length ≤ 1 := by
  induction bs generalizing n with
  | nil => exact ⟨[], [], by simp [word], by simp⟩
  | cons b bs ih =>
    match n with
    | 0 => exact ⟨[], [], rfl, by simp⟩
    | 1 => exact ⟨[], [b], rfl, by simp⟩
    | m + 2 =>
      obtain ⟨cs, r, h, hr⟩ := ih m
      exact ⟨b :: cs, r, congrArg (fun t => b :: (!b) :: t) h, hr⟩

/-- Cut on either parity at either end. No assumption about the alignment is needed. -/
theorem factor_block_decompose {bs w : List Bool} (hw : w <:+: word bs) :
    ∃ l cs r : List Bool, w = l ++ word cs ++ r ∧ l.length ≤ 1 ∧ r.length ≤ 1 := by
  obtain ⟨pre, post, h⟩ := hw
  have hw' : w = ((word bs).drop pre.length).take w.length := by rw [← h]; simp
  obtain ⟨l, ds, hd, hl⟩ := drop_blocks bs pre.length
  obtain ⟨cs, r, ht, hr⟩ := take_blocks ds (w.length - l.length)
  refine ⟨l.take w.length, cs, r, ?_, by simp only [List.length_take]; omega, hr⟩
  rw [List.append_assoc, ← ht, ← List.take_append, ← hd]
  exact hw'

end BalancedBlocks
