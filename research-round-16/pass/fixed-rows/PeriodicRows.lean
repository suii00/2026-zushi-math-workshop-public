import PlainNim

namespace PassNim.FixedRows

abbrev Values := Nat → Nat → Nat

def Blocked (f : Values) (a b c : Nat) : Prop :=
  (a+b ≠ 0 ∧ a ^^^ b = c) ∨ ∃ i < a, f i b = c

structure Law (f : Values) (a : Nat) : Prop where
  invol : ∀ b, f a (f a b) = b
  free : ∀ b, ¬ Blocked f a b (f a b)
  cover : ∀ b c, c < f a b → b < f a c → Blocked f a b c

/-- A completion and its involution suffice to test both large-heap moves. -/
theorem losing_iff_value {f : Values} {top : Nat} (laws : ∀ a ≤ top, Law f a)
    (a b c : Nat) (ha : a ≤ top) : Losing true a b c ↔ f a b = c := by
  have law := laws a ha
  rw [Losing]
  constructor
  · intro ⟨left, middle, right, pass⟩
    apply Classical.byContradiction
    intro diff
    rcases Nat.lt_or_gt_of_ne diff with h | h
    · exact right _ h ((losing_iff_value laws a b _ ha).2 rfl)
    · by_cases earlier : f a c < b
      · exact middle _ earlier ((losing_iff_value laws a _ c ha).2 (law.invol c))
      have different : f a c ≠ b := fun eq => diff (eq ▸ law.invol c)
      rcases law.cover b c h (by omega) with ⟨nz, eq⟩ | ⟨i, hi, eq⟩
      · exact pass rfl (by omega) ((plain_losing_completion a b c).2 eq)
      · exact left i hi ((losing_iff_value laws i b c (by omega)).2 eq)
  · intro eq
    have free : ¬ Blocked f a b c := eq ▸ law.free b
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi h
      exact free (Or.inr ⟨i, hi, (losing_iff_value laws i b c (by omega)).1 h⟩)
    · intro j hj h
      have ej := (losing_iff_value laws a j c ha).1 h
      have hb := law.invol b
      have hj' := law.invol j
      rw [eq] at hb
      rw [ej] at hj'
      omega
    · intro z hz h
      have := (losing_iff_value laws a b z ha).1 h
      omega
    · intro _ nz h
      have x := (plain_losing_completion a b c).1 h
      apply free
      refine Or.inl ⟨?_, x⟩
      rintro zero
      obtain ⟨rfl,rfl⟩ : a = 0 ∧ b = 0 := by omega
      simp at x
      omega
termination_by a+b+c
decreasing_by all_goals omega

structure Row where
  start : Nat
  period : Nat
  word : Nat

/-- Six bits store signed displacements in [-32,31], with bias 32. -/
def Row.index (r : Row) (b : Nat) : Nat :=
  if b < r.start then b else r.start + (b-r.start) % r.period

def Row.atHeap (r : Row) (b : Nat) : Nat :=
  (b + (r.word >>> (6 * r.index b)) % 64) - 32

theorem Row.shift (r : Row) {b p : Nat} (hb : r.start ≤ b) (bias : 32 ≤ b)
    (hd : r.period ∣ p) : r.atHeap (b+p) = r.atHeap b + p := by
  obtain ⟨q, rfl⟩ := hd
  have e : b+r.period*q-r.start = (b-r.start)+q*r.period := by
    rw [Nat.mul_comm q]; omega
  have idx : r.index (b+r.period*q) = r.index b := by
    simp [Row.index, Nat.not_lt.mpr hb, show ¬ b+r.period*q < r.start by omega, e]
  unfold Row.atHeap
  rw [idx]
  omega

theorem xor_shift {a p h : Nat} (size : a < 2^h) (dvd : 2^h ∣ p) (b : Nat) :
    a ^^^ (b+p) = (a ^^^ b)+p := by
  obtain ⟨q, rfl⟩ := dvd
  rw [Nat.mul_comm (2^h) q]
  have pos := Nat.two_pow_pos h
  have lo : (a ^^^ (b + q * 2^h)) % 2^h = ((a ^^^ b)+q*2^h) % 2^h := by
    simp [Nat.xor_mod_two_pow]
  have hi : (a ^^^ (b + q * 2^h)) / 2^h = ((a ^^^ b)+q*2^h) / 2^h := by
    simp [Nat.xor_div_two_pow, Nat.div_eq_of_lt size, Nat.add_mul_div_right _ _ pos]
  have h1 := Nat.mod_add_div (a ^^^ (b+q*2^h)) (2^h)
  have h2 := Nat.mod_add_div ((a ^^^ b)+q*2^h) (2^h)
  rw [lo, hi] at h1
  omega

structure Column (f : Values) (a b r : Nat) : Prop where
  low : b ≤ f a b + r
  high : f a b ≤ b+r
  invol : f a (f a b) = b
  free : ¬ Blocked f a b (f a b)
  cover : ∀ c, b ≤ c+r → c < f a b → b < f a c → Blocked f a b c

def mark (base x bits : Nat) : Nat :=
  if base ≤ x then bits ||| 2^(x-base) else bits

private theorem mark_bit (base x bits c : Nat) (above : base ≤ c) :
    (mark base x bits).testBit (c-base) = true ↔
      bits.testBit (c-base) = true ∨ x=c := by
  unfold mark
  split <;> rename_i h
  · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
    have eq : (x-base = c-base) ↔ x=c := by omega
    rw [eq]
  · simp [show x≠c by omega]

def prior (f : Values) (b base : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => mark base (f n b) (prior f b base n)

private theorem prior_bit (f : Values) (b base a c : Nat) (above : base ≤ c) :
    (prior f b base a).testBit (c-base) = true ↔ ∃ i < a, f i b=c := by
  induction a with
  | zero => simp [prior]
  | succ a ih =>
    rw [prior, mark_bit _ _ _ _ above, ih]
    constructor
    · rintro (⟨i,hi,h⟩ | h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨a,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases e : i=a
      · exact Or.inr (e ▸ h)
      · exact Or.inl ⟨i,by omega,h⟩

def blockMask (f : Values) (a b base : Nat) : Nat :=
  let bits := prior f b base a
  if a+b=0 then bits else mark base (a ^^^ b) bits

private theorem mask_bit (f : Values) (a b base c : Nat) (above : base ≤ c) :
    (blockMask f a b base).testBit (c-base) = true ↔ Blocked f a b c := by
  unfold blockMask Blocked
  dsimp only
  split <;> rename_i h
  · simp [h, prior_bit _ _ _ _ _ above]
  · rw [mark_bit _ _ _ _ above, prior_bit _ _ _ _ _ above]
    exact ⟨fun z => z.elim Or.inr (fun x => Or.inl ⟨h,x⟩),
      fun z => z.elim (fun x => Or.inr x.2) Or.inl⟩

def test (f : Values) (a r b : Nat) : Bool :=
  let d := f a b
  let base := b-r
  let bits := blockMask f a b base
  decide (base ≤ d) && decide (d ≤ b+r) && (f a d == b) && !(bits.testBit (d-base)) &&
    (List.range (d-base)).all fun j => decide (f a (base+j) ≤ b) || bits.testBit j

theorem test_sound {f : Values} {a r b : Nat} (h : test f a r b = true) :
    Column f a b r := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨lo,hi⟩,inv⟩,free⟩,all⟩ := h
  refine ⟨by omega, hi, inv, ?_, ?_⟩
  · intro bad
    have := (mask_bit f a b _ _ lo).2 bad
    simp_all
  · intro c above less larger
    have H := List.all_eq_true.1 all (c-(b-r)) (List.mem_range.2 (by omega))
    have E : b-r+(c-(b-r))=c := by omega
    simp [E, Nat.not_le_of_lt larger] at H
    exact (mask_bit f a b _ _ (by omega)).1 H

private theorem blocked_shift {f : Values} {a b c p : Nat}
    (pos : 0 < b) (hs : ∀ i ≤ a, f i (b+p) = f i b+p)
    (hx : a ^^^ (b+p) = (a ^^^ b)+p) :
    Blocked f a (b+p) (c+p) ↔ Blocked f a b c := by
  unfold Blocked
  simp only [hx, Nat.add_right_cancel_iff]
  constructor
  · rintro (⟨_,hx⟩ | ⟨i,hi,he⟩)
    · exact Or.inl ⟨by omega,hx⟩
    · rw [hs i (by omega)] at he
      exact Or.inr ⟨i,hi,by omega⟩
  · rintro (⟨_,hx⟩ | ⟨i,hi,he⟩)
    · exact Or.inl ⟨by omega,hx⟩
    · exact Or.inr ⟨i,hi,by rw [hs i (by omega), he]⟩

theorem columns_extend {f : Values} {a cut p r : Nat} (pos : 0 < p) (nz : 0 < cut)
    (hs : ∀ i ≤ a, ∀ b ≥ cut, f i (b+p) = f i b+p)
    (hx : ∀ b, a ^^^ (b+p) = (a ^^^ b)+p)
    (small : ∀ b < cut+r+p, Column f a b r) (b : Nat) : Column f a b r := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases hb : b < cut+r+p
    · exact small b hb
    let j := b-p
    have jl : j < b := by dsimp [j]; omega
    have jbig : cut+r ≤ j := by dsimp [j]; omega
    have back : b=j+p := by dsimp [j]; omega
    have prev := ih j jl
    rw [back]
    have eqj := hs a (by omega) j (by omega)
    have low := prev.low
    have high := prev.high
    refine ⟨by omega,by omega,?_,?_,?_⟩
    · rw [eqj, hs a (by omega) (f a j) (by omega), prev.invol]
    · rw [eqj, blocked_shift (by omega) (fun i hi => hs i hi j (by omega)) (hx j)]
      exact prev.free
    · intro c near lt above
      let d := c-p
      have dbig : cut ≤ d := by dsimp [d]; omega
      have eqc : c=d+p := by dsimp [d]; omega
      rw [eqc, hs a (by omega) d dbig] at above
      rw [eqc, eqj] at lt
      rw [eqc, blocked_shift (by omega) (fun i hi => hs i hi j (by omega)) (hx j)]
      exact prev.cover d (by omega) (by omega) (by omega)

theorem law_of_checks {f : Values} {a cut p r : Nat} (pos : 0 < p) (nz : 0 < cut)
    (hs : ∀ i ≤ a, ∀ b ≥ cut, f i (b+p) = f i b+p)
    (hx : ∀ b, a ^^^ (b+p) = (a ^^^ b)+p)
    (small : Checked (test f a r) 0 (cut+r+p)) : Law f a := by
  have cols := columns_extend pos nz hs hx (fun b hb => test_sound (small b (by omega) hb))
  refine ⟨fun b => (cols b).invol, fun b => (cols b).free, ?_⟩
  intro b c lt above
  have := (cols c).high
  exact (cols b).cover c (by omega) lt above

theorem shifts_of_rows {rows : Nat → Row} {a cut p : Nat} (bias : 32 ≤ cut)
    (h : (List.range (a+1)).all (fun i =>
      decide ((rows i).start ≤ cut) && decide ((rows i).period ∣ p)) = true)
    (i : Nat) (hi : i ≤ a) (b : Nat) (hb : cut ≤ b) :
    (rows i).atHeap (b+p) = (rows i).atHeap b+p := by
  have hh := List.all_eq_true.1 h i (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  exact (rows i).shift (Nat.le_trans hh.1 hb) (by omega) hh.2

def chunk (f : Nat → Bool) (lo len : Nat) : Bool :=
  (List.range len).all (fun j => f (lo+j))

theorem checked_chunk {f : Nat → Bool} (lo len : Nat) (h : chunk f lo len = true) :
    Checked f lo (lo+len) := by
  intro b low high
  have v := List.all_eq_true.1 h (b-lo) (List.mem_range.2 (by omega))
  simpa [Nat.add_sub_of_le low] using v

#print axioms losing_iff_value
#print axioms law_of_checks
end PassNim.FixedRows
