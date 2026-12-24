import Core

namespace CircularNim.Regular

private def six (a b c d e f : Nat) : Position 6 :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases e (Fin.cases f Fin.elim0)))))

private theorem fin_six_cases (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  omega

private theorem six_eta (p : Position 6) : six (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) = p := by
  funext i
  rcases fin_six_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def next (i : Fin 6) : Fin 6 := ⟨(i.val + 1) % 6, by omega⟩

private theorem next_ne (i : Fin 6) : next i ≠ i := by
  intro eq
  have := congrArg Fin.val eq
  change (i.val + 1) % 6 = i.val at this
  omega

private def reducePair (p : Position 6) (i : Fin 6) (a b : Nat) : Position 6 :=
  fun k => if k = i then a else if k = next i then b else p k

private def moves (p : Position 6) : List (Position 6) :=
  (List.finRange 6).flatMap fun i =>
    (List.range (p i + 1)).flatMap fun a =>
      (List.range (p (next i) + 1)).flatMap fun b =>
        if a < p i ∨ b < p (next i) then [reducePair p i a b] else []

private theorem mem_moves (p q : Position 6) : q ∈ moves p ↔ (cycle 6).Move p q := by
  simp only [moves, List.mem_flatMap, List.mem_finRange, true_and, List.mem_range]
  change _ ↔ EdgeMove AdjCycle p q
  constructor
  · rintro ⟨i, a, ha, b, hb, hq⟩
    split at hq
    next h =>
      simp only [List.mem_singleton] at hq
      subst q
      have ni : next i ≠ i := next_ne i
      refine ⟨?_, ?_, i, next i, rfl, ?_⟩
      · intro k
        simp only [reducePair]
        split
        next eq => subst k; omega
        split
        next eq => subst k; omega
        exact Nat.le_refl _
      · rcases h with hl | hr
        · exact ⟨i, by simpa [reducePair] using hl⟩
        · exact ⟨next i, by simpa [reducePair, ni] using hr⟩
      · intro k hki hkj
        simp [reducePair, hki, hkj]
    next => simp at hq
  · rintro ⟨le, ⟨k, lt⟩, i, j, adjacent, fixed⟩
    have eq : j = next i := Fin.ext adjacent
    subst j
    have strict : q i < p i ∨ q (next i) < p (next i) := by
      by_cases hki : k = i
      · exact Or.inl (hki ▸ lt)
      by_cases hkj : k = next i
      · exact Or.inr (hkj ▸ lt)
      · exact False.elim ((Nat.ne_of_lt lt) (fixed k hki hkj))
    refine ⟨i, q i, by have := le i; omega, q (next i), by have := le (next i); omega, ?_⟩
    simp only [strict, ite_true, List.mem_singleton]
    funext m
    by_cases hmi : m = i
    · simp [reducePair, hmi]
    by_cases hmj : m = next i
    · simp [reducePair, hmj, next_ne i]
    · simp [reducePair, hmi, hmj, fixed m hmi hmj]

private def positions (cap : Position 6) : List (Position 6) :=
  (List.range (cap 0 + 1)).flatMap fun a =>
  (List.range (cap 1 + 1)).flatMap fun b =>
  (List.range (cap 2 + 1)).flatMap fun c =>
  (List.range (cap 3 + 1)).flatMap fun d =>
  (List.range (cap 4 + 1)).flatMap fun e =>
  (List.range (cap 5 + 1)).map fun f => six a b c d e f

private theorem mem_positions {cap p : Position 6} (hp : ∀ i, p i ≤ cap i) :
    p ∈ positions cap := by
  simp only [positions, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨p 0, Nat.lt_succ_of_le (hp 0), p 1, Nat.lt_succ_of_le (hp 1), p 2,
    Nat.lt_succ_of_le (hp 2), p 3, Nat.lt_succ_of_le (hp 3), p 4, Nat.lt_succ_of_le (hp 4),
    p 5, Nat.lt_succ_of_le (hp 5), six_eta p⟩

private def packedIndex (cap p : Position 6) : Nat :=
  (List.finRange 6).foldl (fun s i => s * (cap i + 1) + p i) 0

private def marked (cap : Position 6) (data : Nat) (p : Position 6) : Bool :=
  data.testBit (packedIndex cap p)

private def checks (cap : Position 6) (data : Nat) : Bool :=
  (positions cap).all fun p => marked cap data p == !(moves p).any (marked cap data)

/-- All moves stay in the box, so a checked table agrees with the unrestricted game. -/
private theorem checked_table {cap : Position 6} {data : Nat} (verified : checks cap data = true)
    (p : Position 6) (hp : ∀ i, p i ≤ cap i) :
    (cycle 6).IsP p ↔ marked cap data p = true := by
  induction p using (measure (cycle 6).rank).wf.induction with
  | h p ih =>
    have verifiedAt := (List.all_eq_true.mp verified) p (mem_positions hp)
    have eq : marked cap data p = !(moves p).any (marked cap data) := by
      exact (beq_iff_eq.mp verifiedAt)
    have reaches : (moves p).any (marked cap data) = true ↔
        ∃ q, (cycle 6).Move p q ∧ (cycle 6).IsP q := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨q, hq, val⟩
        have move := (mem_moves p q).mp hq
        have within : ∀ i, q i ≤ cap i := fun i => Nat.le_trans (move.1 i) (hp i)
        exact ⟨q, move, (ih q ((cycle 6).decreases move) within).mpr val⟩
      · rintro ⟨q, move, val⟩
        have within : ∀ i, q i ≤ cap i := fun i => Nat.le_trans (move.1 i) (hp i)
        exact ⟨q, (mem_moves p q).mpr move, (ih q ((cycle 6).decreases move) within).mp val⟩
    rw [(cycle 6).p_iff_no_p_option, ← reaches, eq]
    simp

private def smallCap : Position 6 := six 2 2 2 2 2 2
private def largeCap : Position 6 := six 1 3 1 5 3 5

-- Each bit is the proposed P label at the corresponding mixed-radix index.
private def smallData : Nat :=
  0x100000010000001000000100401010400001040000100401010050001041000100000414000041100000500004010000041040001100404010040401040000100010014001041500000500000054100041400001500004050100401

private def largeData : Nat :=
  0x4000100000080002420084200000000000002000001000040001000040000000000020000000200008400000080002100000000000200000002000001000040001004040000000800000400000200000100000080040000000008000004000002000001000040001000000020000010000008000004000002000001000010000008000004000002000001000040000000000000000000000000000020084210010800420000000001000042001084042108000000000000000800000002000010042108000400010800000002000001000048001084000000000000000020000010000008001084000010000420000004000108000001000042000000000020000010000008000004000042000020000010000008000004000002000001

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem small_checked : checks smallCap smallData = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem large_checked : checks largeCap largeData = true := by decide +kernel

private def zeros : Position 6 := six 0 0 0 0 0 0
private def ones : Position 6 := six 1 1 1 1 1 1
private def shift (p z : Position 6) : Position 6 := fun i => p i + z i

private theorem zeros_eq : zeros = (fun _ => 0) := by
  exact six_eta (fun _ => 0)

private theorem ones_eq : ones = (fun _ => 1) := by
  exact six_eta (fun _ => 1)

private theorem smallCap_eq : smallCap = (fun _ => 2) := by
  exact six_eta (fun _ => 2)

private def same (p q : Position 6) : Bool :=
  (List.finRange 6).all fun i => p i == q i

private theorem same_iff (p q : Position 6) : same p q = true ↔ p = q := by
  simp [same, List.all_eq_true, funext_iff]

private def witnesses : List (Position 6) :=
  [zeros, six 0 0 0 1 0 1, six 0 0 1 0 1 0, six 0 1 0 1 0 0]

private theorem witnesses_binary {p : Position 6} (hp : p ∈ witnesses) : ∀ i, p i ≤ 1 := by
  have all : witnesses.all (fun q => (List.finRange 6).all fun i => q i ≤ 1) = true := by decide
  have atP := List.all_eq_true.mp all p hp
  intro i
  simpa using List.all_eq_true.mp atP i (List.mem_finRange i)

private def distinguishes (z p : Position 6) : Bool :=
  marked smallCap smallData p && !(marked smallCap smallData (shift p z))

private theorem witnesses_checked :
    (positions ones).all (fun z => same z zeros || same z ones ||
      witnesses.any (distinguishes z)) = true := by
  decide +kernel

private def uniformWitness : Position 6 := six 0 2 0 4 2 4

private theorem uniform_changes :
    (cycle 6).IsP uniformWitness ∧ ¬(cycle 6).IsP (shift uniformWitness ones) := by
  have within : ∀ i, uniformWitness i ≤ largeCap i := by decide
  have shiftWithin : ∀ i, shift uniformWitness ones i ≤ largeCap i := by decide
  exact ⟨(checked_table large_checked _ within).mpr (by decide),
    fun h => (by decide : ¬marked largeCap largeData (shift uniformWitness ones) = true)
      ((checked_table large_checked _ shiftWithin).mp h)⟩

/-- For every nonzero 0–1 vector, a P-position becomes an N-position after adding
that vector once. This refutes invariance in Definition 3.1 of Kadam, Dufour
and Heubach for the six-heap circular game. -/
theorem cycle_six_no_nonzero_binary_invariant (z : Position 6)
    (binary : ∀ i, z i ≤ 1) (nonzero : z ≠ (fun _ => 0)) :
    ∃ p, (cycle 6).IsP p ∧ ¬ (cycle 6).IsP (fun i => p i + z i) := by
  have within : ∀ i, z i ≤ ones i := by simpa only [ones_eq]
  have checked := List.all_eq_true.mp witnesses_checked z (mem_positions within)
  simp only [Bool.or_eq_true, same_iff, List.any_eq_true] at checked
  rcases checked with (hz | hz) | ⟨p, hp, distinct⟩
  · exact False.elim (nonzero (hz.trans zeros_eq))
  · subst z
    exact ⟨uniformWitness, uniform_changes⟩
  · have hb : ∀ i, p i ≤ 1 := witnesses_binary hp
    have withinP : ∀ i, p i ≤ smallCap i := by
      rw [smallCap_eq]
      exact fun i => Nat.le_trans (hb i) (Nat.le_succ 1)
    have withinShift : ∀ i, shift p z i ≤ smallCap i := by
      rw [smallCap_eq]
      exact fun i => Nat.add_le_add (hb i) (binary i)
    simp only [distinguishes, Bool.and_eq_true, Bool.not_eq_true'] at distinct
    refine ⟨p, (checked_table small_checked _ withinP).mpr distinct.1, ?_⟩
    intro h
    have hMark := (checked_table small_checked _ withinShift).mp h
    rw [distinct.2] at hMark
    contradiction

end CircularNim.Regular
