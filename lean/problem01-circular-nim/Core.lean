import Lean

namespace CircularNim.Regular

/-- A game in which every move strictly decreases a natural-valued rank. -/
structure Game (α : Type u) where
  Move : α → α → Prop
  rank : α → Nat
  decreases : ∀ {p q}, Move p q → rank q < rank p

namespace Game

variable {α : Type u} {β : Type v}

def Reaches (game : Game α) (f : α → Nat) (p : α) (v : Nat) : Prop :=
  ∃ q, game.Move p q ∧ f q = v

def IsSG (game : Game α) (f : α → Nat) : Prop :=
  ∀ p, ¬game.Reaches f p (f p) ∧ ∀ v < f p, game.Reaches f p v

/-- If a number is absent, there is a least absent number at or below it. -/
private theorem least_missing (P : Nat → Prop) (n : Nat) (hn : ¬P n) :
    ∃ v ≤ n, ¬P v ∧ ∀ w < v, P w := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ w < n, ¬P w
    · obtain ⟨w, hw, absent⟩ := h
      obtain ⟨v, hv, miss, cover⟩ := ih w hw absent
      exact ⟨v, by omega, miss, cover⟩
    · exact ⟨n, Nat.le_refl n, hn,
        fun w hw => Classical.byContradiction fun absent => h ⟨w, hw, absent⟩⟩

private abbrev Earlier (game : Game α) (p : α) :=
  ∀ q, game.rank q < game.rank p → Fin (game.rank q + 1)

private def EarlierReaches (game : Game α) (p : α) (f : game.Earlier p) (v : Nat) : Prop :=
  ∃ q, ∃ h : game.Move p q, (f q (game.decreases h)).val = v

private theorem step_exists (game : Game α) (p : α) (f : game.Earlier p) :
    ∃ x : Fin (game.rank p + 1), ¬game.EarlierReaches p f x.val ∧
      ∀ v < x.val, game.EarlierReaches p f v := by
  have missing : ¬game.EarlierReaches p f (game.rank p) := by
    rintro ⟨q, h, eq⟩
    have bound := (f q (game.decreases h)).isLt
    have strict := game.decreases h
    omega
  obtain ⟨v, hv, hm, cover⟩ := least_missing _ _ missing
  exact ⟨⟨v, by omega⟩, hm, cover⟩

private noncomputable def step (game : Game α) (p : α) (f : game.Earlier p) :
    Fin (game.rank p + 1) :=
  Classical.choose (game.step_exists p f)

private noncomputable def boundedSG (game : Game α) (p : α) : Fin (game.rank p + 1) :=
  (measure game.rank).wf.fix (C := fun q => Fin (game.rank q + 1)) game.step p

/-- The mex of the option values, defined by recursion on the rank. -/
noncomputable def sg (game : Game α) (p : α) : Nat := (game.boundedSG p).val

theorem sg_isSG (game : Game α) : game.IsSG game.sg := by
  intro p
  let prior : game.Earlier p := fun q _ => game.boundedSG q
  have e : game.boundedSG p = game.step p prior :=
    WellFounded.fix_eq (measure game.rank).wf game.step p
  have m : ¬game.EarlierReaches p prior (game.boundedSG p).val ∧
      ∀ v < (game.boundedSG p).val, game.EarlierReaches p prior v := by
    rw [e]
    exact Classical.choose_spec (game.step_exists p prior)
  have same (v : Nat) : game.EarlierReaches p prior v ↔ game.Reaches game.sg p v := by
    constructor <;> rintro ⟨q, hq, eq⟩ <;> exact ⟨q, hq, eq⟩
  exact ⟨fun bad => m.1 ((same _).mpr bad), fun v hv => (same v).mp (m.2 v hv)⟩

theorem sg_unique (game : Game α) {f : α → Nat} (hf : game.IsSG f) (p : α) :
    f p = game.sg p := by
  induction p using (measure game.rank).wf.induction with
  | h p ih =>
    have reaches (v : Nat) : game.Reaches f p v ↔ game.Reaches game.sg p v := by
      constructor
      · rintro ⟨q, h, eq⟩
        exact ⟨q, h, (ih q (game.decreases h)).symm.trans eq⟩
      · rintro ⟨q, h, eq⟩
        exact ⟨q, h, (ih q (game.decreases h)).trans eq⟩
    obtain ⟨fmiss, fcover⟩ := hf p
    obtain ⟨gmiss, gcover⟩ := game.sg_isSG p
    rcases Nat.lt_trichotomy (f p) (game.sg p) with h | h | h
    · exact False.elim (fmiss ((reaches _).mpr (gcover _ h)))
    · exact h
    · exact False.elim (gmiss ((reaches _).mp (fcover _ h)))

/-- A previous-player win in normal play, expressed as a zero Grundy value. -/
def IsP (game : Game α) (p : α) : Prop := game.sg p = 0

theorem p_iff_no_p_option (game : Game α) (p : α) :
    game.IsP p ↔ ¬∃ q, game.Move p q ∧ game.IsP q := by
  obtain ⟨miss, cover⟩ := game.sg_isSG p
  unfold IsP
  constructor
  · intro hp
    rw [hp] at miss
    exact miss
  · intro absent
    exact Classical.byContradiction fun hm => absent (cover 0 (Nat.pos_of_ne_zero hm))

/-- A set of positions is the set of P-positions if its internal moves are
impossible and every position outside it has a move into it. -/
theorem p_iff_of_kernel (game : Game α) (P : α → Prop)
    (independent : ∀ {p q}, game.Move p q → P p → ¬P q)
    (absorbs : ∀ p, ¬P p → ∃ q, game.Move p q ∧ P q) (p : α) :
    game.IsP p ↔ P p := by
  induction p using (measure game.rank).wf.induction with
  | h p ih =>
    rw [game.p_iff_no_p_option]
    constructor
    · intro absent
      apply Classical.byContradiction
      intro outside
      obtain ⟨q, move, hq⟩ := absorbs p outside
      exact absent ⟨q, move, (ih q (game.decreases move)).mpr hq⟩
    · intro hp
      rintro ⟨q, move, hq⟩
      exact independent move hp ((ih q (game.decreases move)).mp hq)

/-- An embedding that preserves and reflects all outgoing moves preserves SG. -/
theorem sg_eq_of_embedding (small : Game α) (large : Game β) (embed : α → β)
    (moves : ∀ p Q, large.Move (embed p) Q ↔ ∃ q, small.Move p q ∧ embed q = Q)
    (p : α) : large.sg (embed p) = small.sg p := by
  refine small.sg_unique (f := fun q => large.sg (embed q)) ?_ p
  intro p
  have reach (v : Nat) : small.Reaches (fun q => large.sg (embed q)) p v ↔
      large.Reaches large.sg (embed p) v := by
    constructor
    · rintro ⟨q, hq, hv⟩
      exact ⟨embed q, (moves p _).mpr ⟨q, hq, rfl⟩, hv⟩
    · rintro ⟨Q, hQ, hv⟩
      obtain ⟨q, hq, rfl⟩ := (moves p Q).mp hQ
      exact ⟨q, hq, hv⟩
  obtain ⟨miss, cover⟩ := large.sg_isSG (embed p)
  exact ⟨fun h => miss ((reach _).mp h), fun v hv => (reach v).mpr (cover v hv)⟩

end Game

abbrev Position (n : Nat) := Fin n → Nat

/-- Select an adjacent pair and decrease at least one of its piles.
All coordinates are nonincreasing, and those outside the pair are fixed. -/
def EdgeMove {n : Nat} (adj : Fin n → Fin n → Prop) (p q : Position n) : Prop :=
  (∀ i, q i ≤ p i) ∧ (∃ i, q i < p i) ∧
    ∃ i j, adj i j ∧ ∀ k, k ≠ i → k ≠ j → q k = p k

def stones {n : Nat} (p : Position n) : Nat := (List.ofFn p).sum

private theorem stones_lt {n : Nat} {p q : Position n} (hle : ∀ i, q i ≤ p i)
    (i : Fin n) (hi : q i < p i) : stones q < stones p := by
  have nonstrict : ∀ {n : Nat} {p q : Position n}, (∀ i, q i ≤ p i) → stones q ≤ stones p := by
    intro n
    induction n with
    | zero => simp [stones]
    | succ n ih =>
      intro p q h
      simpa only [stones, List.ofFn_succ, List.sum_cons] using
        Nat.add_le_add (h 0) (ih (fun i => h i.succ))
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i hi
    · intro h
      have tail := nonstrict (fun j : Fin n => hle j.succ)
      simpa only [stones, List.ofFn_succ, List.sum_cons] using Nat.add_lt_add_of_lt_of_le h tail
    · intro h
      have tail := ih (fun j => hle j.succ) j h
      simpa only [stones, List.ofFn_succ, List.sum_cons] using
        Nat.add_lt_add_of_le_of_lt (hle 0) tail

def edgeGame {n : Nat} (adj : Fin n → Fin n → Prop) : Game (Position n) where
  Move := EdgeMove adj
  rank := stones
  decreases := fun ⟨hle, ihi, _⟩ => match ihi with
    | ⟨i, hi⟩ => stones_lt hle i hi

def AdjPath {n : Nat} (i j : Fin n) : Prop := j.val = i.val + 1

def AdjCycle {n : Nat} (i j : Fin n) : Prop := j.val = (i.val + 1) % n

def path (n : Nat) : Game (Position n) := edgeGame AdjPath

def cycle (n : Nat) : Game (Position n) := edgeGame AdjCycle

end CircularNim.Regular
