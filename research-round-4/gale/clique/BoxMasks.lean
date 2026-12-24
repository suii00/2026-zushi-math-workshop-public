import GaleLowerBound
import MaskCheck

namespace Gale.BoxMasks

def value (r : Rows) (x : Pos) := (r x.a x.b x.c).testBit x.d

theorem bit_union (f : Nat → Nat) (n d : Nat) :
    (union f n).testBit d = true ↔ ∃ i < n, (f i).testBit d = true := by
  induction n with
  | zero => simp [union]
  | succ n ih => simp only [union, Nat.testBit_or, Bool.or_eq_true, ih]; exact ⟨by
                      rintro (⟨i,hi,h⟩ | h)
                      · exact ⟨i,by omega,h⟩
                      · exact ⟨n,by omega,h⟩, by
                      rintro ⟨i,hi,h⟩
                      by_cases he : i=n
                      · exact Or.inr (he ▸ h)
                      · exact Or.inl ⟨i,by omega,h⟩⟩

private theorem shifted (row s d : Nat) (hd : d < s) :
    (union (fun t => row <<< (t+1)) s).testBit d = true ↔ ∃ i < d, row.testBit i = true := by
  rw [bit_union]
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨t, _, ht, h⟩; exact ⟨d-(t+1),by omega,h⟩
  · rintro ⟨i,hi,h⟩
    refine ⟨d-i-1,by omega,by omega,?_⟩
    simpa only [show d-(d-i-1+1)=i by omega] using h

private theorem available (r : Rows) (s a b c d : Nat) (hd : d<s) :
    (options r s a b c).testBit d = true ↔ ∃ y, RawDecrease ⟨a,b,c,d⟩ y ∧ value r y = true := by
  simp only [options, Nat.testBit_or, Bool.or_eq_true, shifted _ _ _ hd, bit_union]
  constructor
  · rintro (((⟨i,hi,h⟩ | ⟨j,hj,h⟩) | ⟨k,hk,h⟩) | ⟨l,hl,h⟩)
    · exact ⟨_, Or.inl ⟨i,hi,rfl⟩,h⟩
    · exact ⟨_, Or.inr (Or.inl ⟨j,hj,rfl⟩),h⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl ⟨k,hk,rfl⟩)),h⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨l,hl,rfl⟩)),h⟩
  · rintro ⟨y,(⟨i,hi,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨k,hk,rfl⟩ | ⟨l,hl,rfl⟩),h⟩
    · exact Or.inl (Or.inl (Or.inl ⟨i,hi,h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨j,hj,h⟩))
    · exact Or.inl (Or.inr ⟨k,hk,h⟩)
    · exact Or.inr ⟨l,hl,h⟩

private theorem terminal_bits (s a b c d : Nat) (hd : d<s) :
    (terminalMask s a b c).testBit d = terminal ⟨a,b,c,d⟩ := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [terminalMask,terminal,piles]
  all_goals exact Nat.testBit_two_pow_of_ne (n:=0) (by omega)

/-- A bitmask verifies all fourth heights simultaneously. Each bit represents the
union of exactly the legal one-pile options unless the position is terminal. -/
theorem game {r : Rows} {B : Nat} (cert : ∀ a b c, a≤B → b≤B → c≤B → valid r (B+1) a b c = true)
    (x : Pos) (hx : InBox B x) : value r x = true ↔ Losing x := by
  apply value_correct_of_follows _ (mass x) x rfl hx
  intro y hy
  obtain ⟨a,b,c,d⟩ := y
  obtain ⟨ha,hb,hc,hd⟩ := hy
  have bound : d<B+1 := Nat.lt_succ_of_le hd
  have e := beq_iff_eq.mp (cert a b c ha hb hc)
  have bits := congrArg (fun v : Nat => v.testBit d) e
  change (r a b c).testBit d = _ at bits
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    bound, decide_true, Bool.and_true, Bool.true_xor, terminal_bits _ _ _ _ _ bound] at bits
  change (r a b c).testBit d = _
  rw [bits]
  by_cases t : terminal ⟨a,b,c,d⟩ = true
  · simp [t]
  · have nt := Bool.eq_false_iff.mpr t
    simp only [nt, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', List.all_eq_true, mem_moves_iff]
    have av := available r _ a b c d bound
    constructor
    · intro no y hm
      apply Bool.eq_false_iff.mpr
      intro yes
      have reachable := av.mpr ⟨y,hm,yes⟩
      simp [no] at reachable
    · intro all
      apply Bool.eq_false_iff.mpr
      rintro bit
      obtain ⟨y,hm,hv⟩ := av.mp bit
      have := all y hm
      simp_all

end Gale.BoxMasks
