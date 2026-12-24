import Std

namespace PassNim

/-- An unused pass is available only before the terminal position. -/
def Losing (p : Bool) (a b c : Nat) : Prop :=
  (∀ i < a, ¬ Losing p i b c) ∧
  (∀ j < b, ¬ Losing p a j c) ∧
  (∀ k < c, ¬ Losing p a b k) ∧
  (p = true → a+b+c ≠ 0 → ¬ Losing false a b c)
termination_by 2 * (a+b+c) + p.toNat
decreasing_by all_goals cases p <;> simp_all [Bool.toNat] <;> omega

abbrev Table := Bool → Nat → Nat → Nat

/-- A certificate gives a completion and a prefix bitset for each row. -/
structure Certificate where
  value : Table
  used : Table

def usedBefore (t : Certificate) (p : Bool) (a b : Nat) : Nat :=
  let fromPass := if p && (a != 0 || b != 0) then 2 ^ t.value false a b else 0
  t.used p a b ||| t.used p b a ||| fromPass

def localCheck (t : Certificate) (p : Bool) (a b : Nat) : Bool :=
  let x := t.value p a b
  let u := usedBefore t p a b
  (t.value p b a == x) &&
    (b != 0 || t.used p a b == 0) &&
    (t.used p a (b+1) == (t.used p a b ||| 2^x)) &&
    (!u.testBit x) && ((u % 2^x) == 2^x-1)

def Valid (t : Certificate) (n : Nat) : Prop :=
  ∀ p a b, a < n → b < n → localCheck t p a b = true

private theorem checks {t : Certificate} {n : Nat} (good : Valid t n)
    (p : Bool) {a b : Nat} (ha : a<n) (hb : b<n) :
    t.value p b a = t.value p a b ∧
    (b=0 → t.used p a b=0) ∧
    t.used p a (b+1) = (t.used p a b ||| 2^t.value p a b) ∧
    (usedBefore t p a b).testBit (t.value p a b) = false ∧
    (∀ k < t.value p a b, (usedBefore t p a b).testBit k = true) := by
  have h := good p a b ha hb
  simp only [localCheck, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
    beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hs, hzero⟩, hstep⟩, hblock⟩, hlower⟩ := h
  refine ⟨hs, fun hb => hzero.resolve_left (by simp [hb]), hstep, hblock, ?_⟩
  intro k hk
  have hh := congrArg (fun m : Nat => m.testBit k) hlower
  simpa [Nat.testBit_mod_two_pow, hk] using hh

private theorem used_iff {t : Certificate} {n : Nat} (good : Valid t n)
    {p : Bool} {a b : Nat} (ha : a<n) (hb : b<n) (k : Nat) :
    (t.used p a b).testBit k = true ↔ ∃ j < b, t.value p a j = k := by
  induction b with
  | zero =>
    simp [(checks good p ha hb).2.1 rfl]
  | succ b ih =>
    have hlt : b<n := by omega
    rw [(checks good p ha hlt).2.2.1, Nat.testBit_or, Bool.or_eq_true, ih hlt,
      Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨j,hj,h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨b, by omega, h⟩
    · rintro ⟨j,hj,h⟩
      by_cases he : j=b
      · exact Or.inr (he ▸ h)
      · exact Or.inl ⟨j, by omega, h⟩

private theorem blocked_iff {t : Certificate} {n : Nat} (good : Valid t n)
    {p : Bool} {a b : Nat} (ha : a<n) (hb : b<n) (k : Nat) :
    (usedBefore t p a b).testBit k = true ↔
    (∃ j < b, t.value p a j = k) ∨ (∃ i < a, t.value p i b = k) ∨
    (p = true ∧ (a ≠ 0 ∨ b ≠ 0) ∧ t.value false a b = k) := by
  unfold usedBefore
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true,
    used_iff good ha hb, used_iff good hb ha]
  have hs : (∃ i < a, t.value p b i = k) ↔ ∃ i < a, t.value p i b = k := by
    constructor <;> rintro ⟨i,hi,h⟩ <;> refine ⟨i,hi,?_⟩
    · rwa [(checks good p hb (by omega : i<n)).1]
    · rwa [← (checks good p hb (by omega : i<n)).1]
  rw [hs]
  split <;> rename_i h <;> simp_all [Nat.testBit_two_pow, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne] <;> grind

/-- In the certified rectangle of the first two heaps, all third heaps are covered. -/
theorem completion_correct {t : Certificate} {n : Nat} (good : Valid t n)
    (origin : t.value false 0 0 = 0) (p : Bool) (a b c : Nat)
    (ha : a<n) (hb : b<n) : Losing p a b c ↔ t.value p a b = c := by
  rw [Losing]
  constructor
  · intro ⟨left, middle, right, pass⟩
    apply Classical.byContradiction
    intro diff
    rcases Nat.lt_or_gt_of_ne diff with hlt | hgt
    · exact right _ hlt ((completion_correct good origin p a b _ ha hb).2 rfl)
    · rcases (blocked_iff good ha hb c).1 ((checks good p ha hb).2.2.2.2 c hgt) with
        ⟨j,hj,h⟩ | ⟨i,hi,h⟩ | ⟨hp,hab,h⟩
      · exact middle _ hj ((completion_correct good origin p a j c ha (by omega)).2 h)
      · exact left _ hi ((completion_correct good origin p i b c (by omega) hb).2 h)
      · exact pass hp (by omega) ((completion_correct good origin false a b c ha hb).2 h)
  · intro eqv
    have no := (checks good p ha hb).2.2.2.1
    rw [eqv] at no
    have bad : ¬ ((∃ j < b, t.value p a j = c) ∨ (∃ i < a, t.value p i b = c) ∨
        (p = true ∧ (a ≠ 0 ∨ b ≠ 0) ∧ t.value false a b = c)) := by
      intro h
      have := (blocked_iff good ha hb c).2 h
      simp_all
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi h
      exact bad (Or.inr (Or.inl ⟨i, hi, (completion_correct good origin p i b c (by omega) hb).1 h⟩))
    · intro j hj h
      exact bad (Or.inl ⟨j, hj, (completion_correct good origin p a j c ha (by omega)).1 h⟩)
    · intro k hk h
      have := (completion_correct good origin p a b k ha hb).1 h
      omega
    · intro hp nonzero h
      have hv := (completion_correct good origin false a b c ha hb).1 h
      by_cases ho : a=0 ∧ b=0
      · obtain ⟨rfl,rfl⟩ := ho
        omega
      · exact bad (Or.inr (Or.inr ⟨hp,by omega,hv⟩))
termination_by 2 * (a+b+c) + p.toNat
decreasing_by all_goals cases p <;> simp_all [Bool.toNat] <;> omega

#print axioms completion_correct
end PassNim
