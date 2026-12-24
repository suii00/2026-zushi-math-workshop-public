import WideArmCheck
import Four10Bound

namespace PassNim.Large
open PassNim

private structure ArmEvidence (t : Certificate) (base : Nat → Nat) (baseCount : Nat)
    (entries : Nat → Nat) (total i : Nat) : Prop where
  fits : wideFits (head11 (armRecordCode (entries i))) = true
  key : armKey t (shortArm (head11 (armRecordCode (entries i)))) (head11 (armRecordCode (entries i))) =
    armRecordRank (entries i)
  cut : armRecordCut (entries i) ≤ baseCount
  below : armRecordCut (entries i) ≠ 0 →
    short10Rank (base (armRecordCut (entries i)-1)) < armRecordRank (entries i)
  above : armRecordCut (entries i) < baseCount →
    armRecordRank (entries i) < short10Rank (base (armRecordCut (entries i)))
  next : i+1 < total → armRecordRank (entries i) < armRecordRank (entries (i+1))

private theorem evidence {t : Certificate} {base : Nat → Nat} {baseCount : Nat}
    {entries : Nat → Nat} {total count i : Nat}
    (checked : Checked (wideArmCheck t base baseCount entries total) 0 count) (hi : i < count) :
    ArmEvidence t base baseCount entries total i := by
  have valid := checked i (Nat.zero_le _) hi
  simp only [wideArmCheck, forceNat_eq, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨⟨hf,hk⟩,hc⟩,hl⟩,hr⟩,hn⟩ := valid
  exact ⟨hf, hk, hc, hl.resolve_left, fun h => hr.resolve_left (by omega), fun h => hn.resolve_left (by omega)⟩

private theorem armFits_iff (h : Heaps) :
    wideFits h = true ↔
      fits 11 h ∧ (toTable (shortArm h) h).a < 1024 ∧ (toTable (shortArm h) h).b < 1024 := by
  simp only [wideFits, fits, Bool.and_eq_true, decide_eq_true_eq]
  tauto

private theorem oldFits (q : Nat) (h : head10Fits 1024 q = true) : fits 10 (head10 q) := by
  simp only [head10Fits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

private theorem before_after_distinct
    {t : Certificate} {base : Nat → Nat} {baseCount : Nat}
    (baseChecked : Checked (short10Check t base baseCount) 0 baseCount)
    {entries : Nat → Nat} {total i : Nat} (e : ArmEvidence t base baseCount entries total i)
    (j : Fin baseCount) : armRecordRank (entries i) ≠ short10Rank (base j) := by
  have mono {x y : Nat} (bound : x ≤ y) (hy : y < baseCount) :
      short10Rank (base x) ≤ short10Rank (base y) := by
    rcases Nat.lt_or_eq_of_le bound with lt | eq
    · exact Nat.le_of_lt (short10_increasing baseChecked le_rfl lt hy)
    · simp [eq]
  let cut := armRecordCut (entries i)
  by_cases low : (j : Nat) < cut
  · have left := mono (x := j) (y := cut-1) (by omega) (by have := e.cut; change cut ≤ baseCount at this; omega)
    exact Nat.ne_of_gt (Nat.lt_of_le_of_lt left (e.below (by have := low; change cut ≠ 0; omega)))
  · have jc := j.isLt
    have right := mono (x := cut) (y := j) (by omega) jc
    have c : cut < baseCount := by omega
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (e.above c) right)

private theorem arm_increasing {t : Certificate} {base : Nat → Nat} {baseCount : Nat}
    {entries : Nat → Nat} {total count i j : Nat}
    (checked : Checked (wideArmCheck t base baseCount entries total) 0 count)
    (cap : count ≤ total) (lt : i < j) (hj : j < count) :
    armRecordRank (entries i) < armRecordRank (entries j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have e := evidence checked (show j < count by omega)
    by_cases eq : i = j
    · simpa [eq] using e.next (by omega)
    · exact Nat.lt_trans (ih (by omega) (by omega)) (e.next (by omega))

private def armState (m : Machine) (entries : Nat → Nat) (i : Nat) :=
  m.run (encode 11 (head11 (armRecordCode (entries i))))

private theorem arm_injective {t : Certificate} (valid : Valid t 4096)
    (origin : t.value false 0 0 = 0) {m : Machine} (correct : Correct m)
    {base : Nat → Nat} {baseCount : Nat} {entries : Nat → Nat} {total count : Nat}
    (checked : Checked (wideArmCheck t base baseCount entries total) 0 count) (cap : count ≤ total) :
    Function.Injective (fun i : Fin count => armState m entries i) := by
  intro i j same
  have a := evidence checked i.isLt
  have b := evidence checked j.isLt
  have af := (armFits_iff _).1 a.fits
  have bf := (armFits_iff _).1 b.fits
  have eq := armKey_of_same valid origin correct (by decide) (by decide) af.1 bf.1 af.2.1 af.2.2 bf.2.1 bf.2.2 same
  rw [a.key, b.key] at eq
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact False.elim (Nat.ne_of_lt (arm_increasing checked cap lt j.isLt) eq)
  · exact eq
  · exact False.elim (Nat.ne_of_lt (arm_increasing checked cap gt i.isLt) eq.symm)

private theorem arm_disjoint {t : Certificate} (valid : Valid t 4096)
    (origin : t.value false 0 0 = 0) {m : Machine} (correct : Correct m)
    {base : Nat → Nat} {baseCount : Nat}
    (baseChecked : Checked (short10Check t base baseCount) 0 baseCount)
    {entries : Nat → Nat} {total count : Nat}
    (checked : Checked (wideArmCheck t base baseCount entries total) 0 count)
    (i : Fin count) (q : Nat) (qFit : head10Fits 1024 q = true)
    (j : Fin baseCount) (key : short10Key t q = short10Rank (base j)) :
    armState m entries i ≠ m.run (encode 10 (head10 q)) := by
  intro same
  have e := evidence checked i.isLt
  have a := (armFits_iff _).1 e.fits
  have b := oldFits q qFit
  have eq := armKey_of_same (arm₂ := .ab) valid origin correct
    (by decide) (by decide) a.1 b a.2.1 a.2.2 b.1 b.2.1 same
  rw [e.key, armKey_ab, key] at eq
  exact before_after_distinct baseChecked e j eq

/-- New wider representatives augment every archived family because their short keys
lie in checked gaps in the old base list. -/
theorem wide_arm_bound {t : Certificate} (valid : Valid t 4096)
    (origin : t.value false 0 0 = 0) {m : Machine} [Fintype m.State] (correct : Correct m)
    {base : Nat → Nat} {baseCount : Nat}
    (baseChecked : Checked (short10Check t base baseCount) 0 baseCount)
    {three : Three10Family} {threeGroups threeCount : Nat}
    (threeChecked : Checked (three10Check t base baseCount three threeGroups threeCount) 0 threeCount)
    {used : Nat → Bool} (usedChecked : Checked (splitOwnerCheck three used) 0 threeGroups)
    {w : Four10Family} {fourGroups fourTotal fourCount : Nat}
    (fourChecked : Checked (four10Check t base baseCount three threeCount used w fourGroups fourTotal) 0 fourCount)
    (fourCap : fourCount ≤ fourTotal)
    {entries : Nat → Nat} {total count : Nat}
    (checked : Checked (wideArmCheck t base baseCount entries total) 0 count) (cap : count ≤ total) :
    baseCount + threeCount + fourCount + count ≤ Fintype.card m.State + threeGroups + fourGroups := by
  classical
  let reps (i : Fin count) := armState m entries i
  let excluded := Finset.univ.image reps
  have card : excluded.card = count := by
    have injective : Function.Injective reps := arm_injective valid origin correct checked cap
    change (Finset.univ.image reps).card = count
    rw [Finset.card_image_of_injective _ injective]
    simp
  have notMem (q : Nat) (qFit : head10Fits 1024 q = true) (j : Fin baseCount)
      (key : short10Key t q = short10Rank (base j)) : m.run (encode 10 (head10 q)) ∉ excluded := by
    intro member
    obtain ⟨i, _, same⟩ := Finset.mem_image.mp member
    exact arm_disjoint valid origin correct baseChecked checked i q qFit j key same
  have result := four10_bound_excluding valid origin correct baseChecked threeChecked usedChecked fourChecked
    fourCap excluded
    (fun i => by
      have h := baseChecked i (Nat.zero_le _) i.isLt
      simp only [short10Check, forceNat_eq, Bool.and_eq_true, beq_iff_eq] at h
      exact notMem _ h.1.1 i h.1.2)
    (fun i => by
      have h := three10_evidence threeChecked i.isLt
      exact notMem _ (head10Fits_widen h.fits (by decide)) ⟨_,h.owner⟩ h.key)
    (fun i => by
      obtain ⟨h,j,k⟩ := four10_base_key threeChecked fourChecked i
      exact notMem _ h j k)
  simpa [card] using result

#print axioms wide_arm_bound
end PassNim.Large
