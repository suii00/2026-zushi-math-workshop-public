import Core

namespace CircularNim.Regular

private theorem xor_cancel_right (a b : Nat) : (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem xor_right_injective {a b c : Nat} (h : a ^^^ c = b ^^^ c) : a = b := by
  have hh := congrArg (· ^^^ c) h
  simpa only [xor_cancel_right] using hh

theorem xor_eq_zero_iff {a b : Nat} : (a ^^^ b) = 0 ↔ a = b := by
  constructor
  · intro h
    apply xor_right_injective (c := b)
    rw [h, Nat.xor_self]
  · rintro rfl
    exact Nat.xor_self _

/-- A smaller target xor can be reached by reducing one input. -/
private theorem lt_xor_cases {a b target : Nat} (h : target < a ^^^ b) :
    target ^^^ b < a ∨ target ^^^ a < b := by
  have main (total : Nat) : ∀ a b target : Nat, a + b = total → target < a ^^^ b →
      target ^^^ b < a ∨ target ^^^ a < b := by
    induction total using Nat.strongRecOn with
    | ind total ih =>
      intro a b target htotal h
      have hpos : 0 < total := by
        apply Classical.byContradiction
        intro hzero
        have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        simp [ha, hb] at h
      have hd : target / 2 ≤ (a ^^^ b) / 2 := by omega
      obtain heq | hlt := Nat.eq_or_lt_of_le hd
      · have htarget : target % 2 = 0 := by omega
        have hxor : (a ^^^ b) % 2 = 1 := by omega
        rw [Nat.xor_div_two] at heq
        have hleft : (target ^^^ b) / 2 = a / 2 := by
          rw [Nat.xor_div_two, heq, xor_cancel_right]
        have hright : (target ^^^ a) / 2 = b / 2 := by
          rw [Nat.xor_div_two, heq, Nat.xor_comm (a / 2), xor_cancel_right]
        have hparity := Nat.xor_mod_two_eq_one.mp hxor
        by_cases ha : a % 2 = 1
        · have hb : b % 2 = 0 := by
            have : b % 2 ≠ 1 := fun h => hparity (iff_of_true ha h)
            omega
          have hnew : (target ^^^ b) % 2 = 0 := by
            have : (target ^^^ b) % 2 ≠ 1 := by
              simp [Nat.xor_mod_two_eq_one, htarget, hb]
            omega
          exact Or.inl (by omega)
        · have hb : b % 2 = 1 := by
            apply Classical.byContradiction
            intro hb
            exact hparity (iff_of_false ha hb)
          have hnew : (target ^^^ a) % 2 = 0 := by
            have : (target ^^^ a) % 2 ≠ 1 := by
              simp [Nat.xor_mod_two_eq_one, htarget, ha]
            omega
          exact Or.inr (by omega)
      · rw [Nat.xor_div_two] at hlt
        rcases ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) (target / 2) rfl hlt with hleft | hright
        · rw [← Nat.xor_div_two] at hleft
          exact Or.inl (by omega)
        · rw [← Nat.xor_div_two] at hright
          exact Or.inr (by omega)
  exact main (a + b) a b target rfl h

namespace Game

variable {α : Type u} {β : Type v}

/-- In a disjunctive sum, a move plays exactly one of the two components. -/
def sum (left : Game α) (right : Game β) : Game (α × β) where
  Move p q := (left.Move p.1 q.1 ∧ q.2 = p.2) ∨ (right.Move p.2 q.2 ∧ q.1 = p.1)
  rank p := left.rank p.1 + right.rank p.2
  decreases := by
    intro p q h
    rcases h with ⟨hmove, hfixed⟩ | ⟨hmove, hfixed⟩
    · rw [hfixed]
      exact Nat.add_lt_add_right (left.decreases hmove) _
    · rw [hfixed]
      exact Nat.add_lt_add_left (right.decreases hmove) _

/-- The Sprague–Grundy function of a disjunctive sum is the xor of the two
Sprague–Grundy functions. -/
theorem sum_sg (left : Game α) (right : Game β) (p : α × β) :
    (left.sum right).sg p = left.sg p.1 ^^^ right.sg p.2 := by
  symm
  apply (left.sum right).sg_unique (f := fun q => left.sg q.1 ^^^ right.sg q.2) _ p
  intro q
  obtain ⟨leftMissing, leftCovered⟩ := left.sg_isSG q.1
  obtain ⟨rightMissing, rightCovered⟩ := right.sg_isSG q.2
  constructor
  · rintro ⟨s, (⟨hmove, hfixed⟩ | ⟨hmove, hfixed⟩), hvalue⟩ <;> dsimp only at hvalue
    · rw [hfixed] at hvalue
      exact leftMissing ⟨s.1, hmove, xor_right_injective hvalue⟩
    · rw [hfixed, Nat.xor_comm (left.sg q.1) (right.sg s.2),
        Nat.xor_comm (left.sg q.1) (right.sg q.2)] at hvalue
      exact rightMissing ⟨s.2, hmove, xor_right_injective hvalue⟩
  · intro target htarget
    rcases lt_xor_cases htarget with hleft | hright
    · obtain ⟨s, hmove, hvalue⟩ := leftCovered _ hleft
      exact ⟨(s, q.2), Or.inl ⟨hmove, rfl⟩, by simp [hvalue, xor_cancel_right]⟩
    · obtain ⟨s, hmove, hvalue⟩ := rightCovered _ hright
      exact ⟨(q.1, s), Or.inr ⟨hmove, rfl⟩,
        by simp [hvalue, Nat.xor_comm (left.sg q.1), xor_cancel_right]⟩

end Game

/-- A single Nim heap can move to any smaller heap. -/
def nim : Game Nat where
  Move a b := b < a
  rank := id
  decreases := fun h => h

@[simp] theorem nim_sg (a : Nat) : nim.sg a = a := by
  symm
  apply nim.sg_unique (f := id) _ a
  intro n
  constructor
  · rintro ⟨_, h, rfl⟩
    exact Nat.lt_irrefl _ h
  · intro v h
    exact ⟨v, h, rfl⟩

end CircularNim.Regular
