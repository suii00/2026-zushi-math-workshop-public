import PassCertificate

namespace PassNim

private theorem xor_one_lt (a : Nat) (low : a.testBit 0 = true) : a ^^^ 1 < a := by
  have h1 := Nat.mod_two_eq_one_iff_testBit_zero.2 low
  have h0 : (a ^^^ 1) % 2 = 0 := by
    rw [Nat.mod_two_eq_zero_iff_testBit_zero, Nat.testBit_xor, low]
    rfl
  have hdiv : (a ^^^ 1) / 2 = a / 2 := by
    simpa [Nat.shiftRight_eq_div_pow] using (Nat.shiftRight_xor_distrib (a := a) (b := 1) (i := 1))
  have f := Nat.mod_add_div a 2
  have g := Nat.mod_add_div (a ^^^ 1) 2
  omega

private theorem reduce_by_xor (a n : Nat) (nonzero : n ≠ 0) (bit : a.testBit n.log2 = true) :
    a ^^^ n < a := by
  let j := n.log2
  have hn : n >>> j = 1 := by
    rw [Nat.shiftRight_eq_div_pow]
    have hj := Nat.two_pow_pos j
    have lower := Nat.log2_self_le nonzero
    have upper : n < 2^j * 2 := by simpa [j, Nat.pow_succ] using (Nat.lt_log2_self (n := n))
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hj).2 (by simpa [Nat.mul_comm] using upper))
    · exact (Nat.le_div_iff_mul_le hj).2 (by simpa [j] using lower)
  have low : (a >>> j).testBit 0 = true := by simpa [j] using bit
  have ds : (a ^^^ n) >>> j < a >>> j := by
    rw [Nat.shiftRight_xor_distrib, hn]
    exact xor_one_lt _ low
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at ds
  exact Nat.lt_of_not_ge fun h => Nat.not_le_of_gt ds (Nat.div_le_div_right h)

private theorem cover_by_move (a b c : Nat) (h : (a ^^^ b) ^^^ c ≠ 0) :
    (∃ x < a, (x ^^^ b) ^^^ c = 0) ∨
    (∃ y < b, (a ^^^ y) ^^^ c = 0) ∨
    (∃ z < c, (a ^^^ b) ^^^ z = 0) := by
  let t := (a ^^^ b) ^^^ c
  have ht := Nat.testBit_log2 h
  rw [Nat.testBit_xor, Nat.testBit_xor] at ht
  suffices ha : a.testBit t.log2 = true ∨ b.testBit t.log2 = true ∨ c.testBit t.log2 = true by
    rcases ha with ha | hb | hc
    · refine Or.inl ⟨a ^^^ t, reduce_by_xor a t h ha, ?_⟩
      calc
        ((a ^^^ t) ^^^ b) ^^^ c = (a ^^^ a) ^^^ ((b ^^^ b) ^^^ (c ^^^ c)) := by dsimp [t]; ac_rfl
        _ = 0 := by simp
    · refine Or.inr (Or.inl ⟨b ^^^ t, reduce_by_xor b t h hb, ?_⟩)
      calc
        (a ^^^ (b ^^^ t)) ^^^ c = (a ^^^ a) ^^^ ((b ^^^ b) ^^^ (c ^^^ c)) := by dsimp [t]; ac_rfl
        _ = 0 := by simp
    · refine Or.inr (Or.inr ⟨c ^^^ t, reduce_by_xor c t h hc, ?_⟩)
      calc
        (a ^^^ b) ^^^ (c ^^^ t) = (a ^^^ a) ^^^ ((b ^^^ b) ^^^ (c ^^^ c)) := by dsimp [t]; ac_rfl
        _ = 0 := by simp
  change (a.testBit t.log2 ^^ b.testBit t.log2) ^^ c.testBit t.log2 = true at ht
  cases ha : a.testBit t.log2 <;> cases hb : b.testBit t.log2 <;>
    cases hc : c.testBit t.log2 <;> simp [ha, hb, hc] at ht ⊢

private theorem xor3_cancel_left {a b c : Nat} (h : (a ^^^ b) ^^^ c = 0) : a = b ^^^ c := by
  have same := congrArg (fun z => z ^^^ (b ^^^ c)) h
  rw [Nat.xor_assoc a b c, Nat.xor_assoc a (b ^^^ c) (b ^^^ c),
    Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at same
  exact same

theorem plain_losing_xor (a b c : Nat) : Losing false a b c ↔ (a ^^^ b) ^^^ c = 0 := by
  rw [Losing]
  constructor
  · intro hl
    by_cases nonzero : (a ^^^ b) ^^^ c = 0
    · exact nonzero
    exfalso
    rcases cover_by_move a b c nonzero with ⟨x,hx,he⟩ | ⟨y,hy,he⟩ | ⟨z,hz,he⟩
    · exact hl.1 x hx ((plain_losing_xor x b c).2 he)
    · exact hl.2.1 y hy ((plain_losing_xor a y c).2 he)
    · exact hl.2.2.1 z hz ((plain_losing_xor a b z).2 he)
  · intro h
    refine ⟨?_, ?_, ?_, by simp⟩
    · intro x hx hl
      have he := (plain_losing_xor x b c).1 hl
      have ha := xor3_cancel_left h
      have he' := xor3_cancel_left he
      omega
    · intro y hy hl
      have he := (plain_losing_xor a y c).1 hl
      rw [Nat.xor_comm a y] at he
      rw [Nat.xor_comm a b] at h
      have hb := xor3_cancel_left h
      have he' := xor3_cancel_left he
      omega
    · intro z hz hl
      have he := (plain_losing_xor a b z).1 hl
      rw [Nat.xor_comm (a ^^^ b) c, ← Nat.xor_assoc] at h
      rw [Nat.xor_comm (a ^^^ b) z, ← Nat.xor_assoc] at he
      have hc := xor3_cancel_left h
      have he' := xor3_cancel_left he
      omega
termination_by a+b+c
decreasing_by all_goals omega

theorem plain_losing_completion (a b c : Nat) : Losing false a b c ↔ a ^^^ b = c := by
  rw [plain_losing_xor]
  constructor
  · intro h
    rw [Nat.xor_comm (a ^^^ b) c, ← Nat.xor_assoc] at h
    exact (xor3_cancel_left h).symm
  · intro h
    rw [h, Nat.xor_self]

private def xorUsed (a b : Nat) := advance (fun j => a ^^^ j) 0 0 b

private theorem xorUsed_bit (a b k : Nat) :
    (xorUsed a b).testBit k = true ↔ ∃ j < b, a ^^^ j = k := by
  induction b with
  | zero => simp [xorUsed, advance]
  | succ b ih =>
    change ((xorUsed a b) ||| 2^(a ^^^ (0+b))).testBit k = true ↔ _
    simp only [Nat.zero_add, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih]
    constructor
    · rintro (⟨j,hj,he⟩ | he)
      · exact ⟨j, by omega, he⟩
      · exact ⟨b, by omega, he⟩
    · rintro ⟨j,hj,he⟩
      by_cases e : j=b
      · exact Or.inr (e ▸ he)
      · exact Or.inl ⟨j, by omega, he⟩

private theorem xorUsed_union_bit (a b k : Nat) :
    ((xorUsed a b) ||| (xorUsed b a)).testBit k = true ↔
      (∃ j < b, a ^^^ j = k) ∨ (∃ i < a, i ^^^ b = k) := by
  simp only [Nat.testBit_or, Bool.or_eq_true, xorUsed_bit]
  rw [or_congr Iff.rfl]
  simp [Nat.xor_comm]

/-- For the no-pass branch use the XOR value and its synthetically defined row prefixes. -/
def withPlainXor (t : Certificate) : Certificate :=
  ⟨fun p a b => if p then t.value true a b else a ^^^ b,
   fun p a b => if p then t.used true a b else xorUsed a b⟩

theorem withPlainXor_value {t : Certificate} (plain : ∀ a b, t.value false a b = a ^^^ b) :
    (withPlainXor t).value = t.value := by
  funext p a b
  cases p <;> simp [withPlainXor, plain]

private theorem withPlainXor_plain (t : Certificate) (a b : Nat) :
    localCheck (withPlainXor t) false a b = true := by
  let x := a ^^^ b
  let block := (xorUsed a b) ||| (xorUsed b a)
  have no : block.testBit x = false := by
    apply Bool.eq_false_iff.2
    intro h
    have hl := (plain_losing_completion a b x).2 rfl
    rw [Losing] at hl
    rcases (xorUsed_union_bit a b x).1 h with ⟨j,hj,he⟩ | ⟨i,hi,he⟩
    · exact hl.2.1 j hj ((plain_losing_completion a j x).2 he)
    · exact hl.1 i hi ((plain_losing_completion i b x).2 he)
  have low (k : Nat) (hk : k < x) : block.testBit k = true := by
    apply (xorUsed_union_bit a b k).2
    have ne : (a ^^^ b) ^^^ k ≠ 0 := by
      intro he
      have e := (plain_losing_completion a b k).1 ((plain_losing_xor a b k).2 he)
      omega
    rcases cover_by_move a b k ne with ⟨i,hi,he⟩ | ⟨j,hj,he⟩ | ⟨z,hz,he⟩
    · exact Or.inr ⟨i,hi,(plain_losing_completion i b k).1 ((plain_losing_xor i b k).2 he)⟩
    · exact Or.inl ⟨j,hj,(plain_losing_completion a j k).1 ((plain_losing_xor a j k).2 he)⟩
    · have e := (plain_losing_completion a b z).1 ((plain_losing_xor a b z).2 he)
      omega
  have allLow : block % 2^x = 2^x - 1 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases h : k < x
    · simp [h, low k h]
    · simp [h]
  have step : xorUsed a (b+1) = (xorUsed a b ||| 2^x) := by simp [xorUsed, advance, x]
  unfold localCheck usedBefore
  simp only [withPlainXor, Bool.false_eq_true, ite_false, Bool.false_and, Nat.or_zero, Bool.and_eq_true,
    beq_iff_eq, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true']
  refine ⟨⟨⟨⟨Nat.xor_comm b a, ?_⟩, step⟩, no⟩, allLow⟩
  by_cases hb : b = 0
  · exact Or.inr (by simp [hb, xorUsed, advance])
  · exact Or.inl hb

/-- Only the pass-available local checks are needed when the plain completion is XOR. -/
theorem valid_of_only_pass {t : Certificate} {side : Nat}
    (plain : ∀ a b, t.value false a b = a ^^^ b)
    (pass : ∀ a b, a < side → b < side → localCheck t true a b = true) :
    Valid (withPlainXor t) side := by
  intro p a b ha hb
  cases p
  · exact withPlainXor_plain t a b
  · simpa only [localCheck, usedBefore, withPlainXor, ↓reduceIte, Bool.false_eq_true, ite_false, plain] using pass a b ha hb

#print axioms plain_losing_completion
#print axioms valid_of_only_pass
end PassNim
