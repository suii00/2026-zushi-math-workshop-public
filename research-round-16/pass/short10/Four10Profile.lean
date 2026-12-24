import Short10Bound
import LosingSymmetry

namespace PassNim.Large
open PassNim

inductive TableArm where
  | ab | ac | bc

def tableArm (h : Heaps) : TableArm :=
  if h.a < 256 && h.b < 256 then .ab else
    if h.a < 256 then .ac else .bc

def toTable (arm : TableArm) (h : Heaps) : Heaps :=
  match arm with
  | .ab => h
  | .ac => ⟨h.a, h.c, h.b⟩
  | .bc => ⟨h.b, h.c, h.a⟩

def fromTable (arm : TableArm) (h : Heaps) : Heaps :=
  match arm with
  | .ab => h
  | .ac => ⟨h.a, h.c, h.b⟩
  | .bc => ⟨h.c, h.a, h.b⟩

@[simp] theorem to_from_table (arm : TableArm) (h : Heaps) :
    toTable arm (fromTable arm h) = h := by cases arm <;> cases h <;> rfl

@[simp] theorem from_to_table (arm : TableArm) (h : Heaps) :
    fromTable arm (toTable arm h) = h := by cases arm <;> cases h <;> rfl

theorem toTable_fits {arm : TableArm} {h : Heaps} {n : Nat} (hf : fits n h) :
    fits n (toTable arm h) := by
  cases arm <;> cases h <;> simp [fits, toTable] at * <;> omega

theorem fromTable_fits {arm : TableArm} {h : Heaps} {n : Nat} (hf : fits n h) :
    fits n (fromTable arm h) := by
  cases arm <;> cases h <;> simp [fits, fromTable] at * <;> omega

def quadFits (q : Nat) : Bool :=
  let h := head10 q
  let h' := toTable (tableArm h) h
  head10Fits 512 q && h'.a < 256 && h'.b < 256

def quadIndex (lo : Heaps) : Nat := (255 - (lo.a * 16 + lo.b))*16 + lo.c

def quadTail (bit : Nat) : Heaps :=
  ⟨(255-bit/16)/16, (255-bit/16)%16, bit%16⟩

private theorem quadIndex_bound {lo : Heaps} (hf : fits 4 lo) : quadIndex lo < 4096 := by
  simp only [fits, quadIndex] at hf ⊢
  omega

private theorem quadTail_fits {bit : Nat} (h : bit < 4096) : fits 4 (quadTail bit) := by
  simp only [fits, quadTail]
  omega

private theorem quadTail_index {bit : Nat} (h : bit < 4096) : quadIndex (quadTail bit) = bit := by
  simp only [quadIndex, quadTail]
  omega

private theorem quadIndex_injective {lo other : Heaps}
    (hl : fits 4 lo) (hr : fits 4 other) (he : quadIndex lo = quadIndex other) : lo = other := by
  cases lo
  cases other
  simp only [fits, quadIndex] at hl hr he
  simp only [Heaps.mk.injEq]
  omega

private def quadHit (t : Certificate) (arm : TableArm) (h : Heaps) (i : Nat) : Nat :=
  let h' := toTable arm h
  let u := i/16
  let v := i%16
  forceNat (t.value true (h'.a*16+u) (h'.b*16+v)) fun c =>
    if c/16 = h'.c then 2^quadIndex (fromTable arm ⟨u, v, c%16⟩) else 0

/-- Bits always refer to the original suffix, whichever table arm is used.
Only 256 table calls are needed, one per bounded low-coordinate pair. -/
def quadProfile (t : Certificate) (q : Nat) : Nat :=
  let h := head10 q
  let arm := tableArm h
  (List.range 256).foldr (fun i rest => quadHit t arm h i ||| rest) 0

private theorem quadHit_bit {t : Certificate} {arm : TableArm} {h : Heaps} {i bit : Nat} :
    (quadHit t arm h i).testBit bit = true ↔
      let h' := toTable arm h
      let c := t.value true (h'.a*16+i/16) (h'.b*16+i%16)
      c/16 = h'.c ∧ quadIndex (fromTable arm ⟨i/16, i%16, c%16⟩) = bit := by
  simp only [quadHit, forceNat_eq]
  split <;> rename_i h
  · simp [h, Nat.testBit_two_pow]
  · simp [h]

private theorem merged_bit (f : Nat → Nat) (items : List Nat) (bit : Nat) :
    (items.foldr (fun i rest => f i ||| rest) 0).testBit bit = true ↔
      ∃ i ∈ items, (f i).testBit bit = true := by
  induction items with
  | nil => simp
  | cons i items ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (hi | ⟨j, hm, hb⟩)
      · exact ⟨i, Or.inl rfl, hi⟩
      · exact ⟨j, Or.inr hm, hb⟩
    · rintro ⟨j, he | hm, hb⟩
      · exact Or.inl (he ▸ hb)
      · exact Or.inr ⟨j, hm, hb⟩

private theorem quadProfile_bit {t : Certificate} {q bit : Nat} :
    (quadProfile t q).testBit bit = true ↔
      let h := head10 q
      let arm := tableArm h
      ∃ i < 256, (quadHit t arm h i).testBit bit = true := by
  simp only [quadProfile, merged_bit, List.mem_range]

private theorem hit_fits (arm : TableArm) (i c : Nat) (hi : i < 256) :
    fits 4 (fromTable arm ⟨i/16, i%16, c%16⟩) := by
  apply fromTable_fits
  change i/16 < 16 ∧ i%16 < 16 ∧ c%16 < 16
  omega

private theorem quadProfile_no_bit {t : Certificate} {q bit : Nat} (large : 4096 ≤ bit) :
    (quadProfile t q).testBit bit = false := by
  apply Bool.eq_false_iff.2
  rintro h
  obtain ⟨i, hi, hb⟩ := quadProfile_bit.1 h
  obtain ⟨_, pos⟩ := quadHit_bit.1 hb
  let arm := tableArm (head10 q)
  let a := toTable arm (head10 q)
  let c := t.value true (a.a*16+i/16) (a.b*16+i%16)
  change quadIndex (fromTable arm ⟨i/16, i%16, c%16⟩) = bit at pos
  have small := quadIndex_bound (hit_fits arm i c hi)
  rw [pos] at small
  omega

private theorem quadProfile_at {t : Certificate} {q : Nat} {lo : Heaps} (hl : fits 4 lo) :
    (quadProfile t q).testBit (quadIndex lo) = true ↔
      let h := head10 q
      let arm := tableArm h
      let head := toTable arm h
      let tail := toTable arm lo
      t.value true (head.a*16+tail.a) (head.b*16+tail.b) = head.c*16+tail.c := by
  let h := head10 q
  let arm := tableArm h
  let a := toTable arm h
  let b := toTable arm lo
  have bf := toTable_fits (arm := arm) hl
  change b.a < 16 ∧ b.b < 16 ∧ b.c < 16 at bf
  change _ ↔ t.value true (a.a*16+b.a) (a.b*16+b.b) = a.c*16+b.c
  rw [quadProfile_bit]
  constructor
  · rintro ⟨i, hi, hit⟩
    let c := t.value true (a.a*16+i/16) (a.b*16+i%16)
    obtain ⟨hc, location⟩ := quadHit_bit.1 hit
    change c/16 = a.c at hc
    have eq := quadIndex_injective (hit_fits arm i c hi) hl location
    have limbs : (⟨i/16, i%16, c%16⟩ : Heaps) = b := by
      simpa only [to_from_table] using congrArg (toTable arm) eq
    have ix : i/16 = b.a := congrArg Heaps.a limbs
    have iy : i%16 = b.b := congrArg Heaps.b limbs
    have iz : c%16 = b.c := congrArg Heaps.c limbs
    change _ = _ at ix iy iz
    have ans : c = a.c*16+b.c := by omega
    unfold c at ans
    rwa [ix, iy] at ans
  · intro hit
    let i := b.a*16 + b.b
    have hi : i < 256 := by dsimp [i]; omega
    have ix : i/16 = b.a := by dsimp [i]; omega
    have iy : i%16 = b.b := by dsimp [i]; omega
    refine ⟨i, hi, quadHit_bit.2 ?_⟩
    change t.value true (a.a*16+i/16) (a.b*16+i%16)/16 = a.c ∧
      quadIndex (fromTable arm ⟨i/16, i%16, t.value true (a.a*16+i/16) (a.b*16+i%16)%16⟩) =
        quadIndex lo
    rw [ix, iy, hit]
    refine ⟨by omega, ?_⟩
    have z : (a.c*16+b.c)%16 = b.c := by omega
    rw [z]
    change quadIndex (fromTable arm b) = quadIndex lo
    exact congrArg quadIndex (from_to_table arm lo)

private theorem toTable_losing (arm : TableArm) (h : Heaps) :
    Losing true h.a h.b h.c ↔
      Losing true (toTable arm h).a (toTable arm h).b (toTable arm h).c := by
  cases arm
  · rfl
  · exact losing_swap23 true h.a h.b h.c
  · exact losing_cycle true h.a h.b h.c

private theorem toTable_combine (arm : TableArm) (h l : Heaps) :
    toTable arm (combine h 4 l) = combine (toTable arm h) 4 (toTable arm l) := by
  cases arm <;> rfl

private theorem quad_answer {t : Certificate} (valid : Valid t 4096)
    (origin : t.value false 0 0 = 0) {m : Machine} (correct : Correct m)
    {q : Nat} (hq : quadFits q = true) {lo : Heaps} (hl : fits 4 lo) :
    m.accept (m.run (encode 10 (head10 q) ++ encode 4 lo)) ↔
      (quadProfile t q).testBit (quadIndex lo) = true := by
  let h := head10 q
  let arm := tableArm h
  let a := toTable arm h
  let b := toTable arm lo
  simp only [quadFits, Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨⟨hh, ha⟩, hb⟩ := hq
  have hfit : fits 10 h := by
    simp only [head10Fits, Bool.and_eq_true, decide_eq_true_eq] at hh
    change (h.a < 512 ∧ h.b < 512) ∧ h.c < 512 at hh
    change h.a < 1024 ∧ h.b < 1024 ∧ h.c < 1024
    omega
  have bfit := toTable_fits (arm := arm) hl
  change b.a < 16 ∧ b.b < 16 ∧ b.c < 16 at bfit
  have ba : (combine a 4 b).a < 4096 := by
    change a.a*16+b.a < 4096
    change a.a < 256 at ha
    omega
  have bb : (combine a 4 b).b < 4096 := by
    change a.b*16+b.b < 4096
    change a.b < 256 at hb
    omega
  have nonempty : encode 10 h ≠ [] := by simp [encode]
  have law := correct (encode 10 h ++ encode 4 lo) (by simp [nonempty])
  have decoded : decode (encode 10 h ++ encode 4 lo) = combine h 4 lo := by
    have zero : combine ⟨0, 0, 0⟩ 10 h = h := by cases h; simp [combine]
    unfold decode
    rw [List.foldl_append, read_encode _ _ _ hfit, zero, read_encode _ _ _ hl]
  rw [decoded] at law
  apply law.trans
  rw [toTable_losing arm (combine h 4 lo), toTable_combine]
  exact (completion_correct valid origin true _ _ _ ba bb).trans (quadProfile_at hl).symm

theorem quad_profile_of_same {t : Certificate} (valid : Valid t 4096)
    (origin : t.value false 0 0 = 0) {m : Machine} (correct : Correct m)
    {q r : Nat} (hq : quadFits q = true) (hr : quadFits r = true)
    (same : m.run (encode 10 (head10 q)) = m.run (encode 10 (head10 r))) :
    quadProfile t q = quadProfile t r := by
  apply Nat.eq_of_testBit_eq
  intro bit
  by_cases small : bit < 4096
  · let lo := quadTail bit
    have fit := quadTail_fits small
    have index : quadIndex lo = bit := quadTail_index small
    rw [← index]
    have sameRun :
        m.run (encode 10 (head10 q) ++ encode 4 lo) =
          m.run (encode 10 (head10 r) ++ encode 4 lo) := by
      simpa only [Machine.run, List.foldl_append] using
        congrArg (fun state => (encode 4 lo).foldl m.step state) same
    exact Bool.eq_iff_iff.2 ((quad_answer valid origin correct hq fit).symm.trans
      ((congrArg m.accept sameRun).to_iff.trans (quad_answer valid origin correct hr fit)))
  · rw [quadProfile_no_bit (by omega), quadProfile_no_bit (by omega)]

#print axioms quad_profile_of_same
end PassNim.Large
