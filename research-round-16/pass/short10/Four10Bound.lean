import Four10Check
import Three10Bound

namespace PassNim.Large
open PassNim

private structure ParentKey (t : Certificate) (base : Nat → Nat) (baseCount : Nat)
    (three : Three10Family) (threeCount : Nat) (used : Nat → Bool) (code parent : Nat) : Prop where
  fits : head10Fits 512 code = true
  bound : parent < baseCount+threeCount
  short : short10Key t code = short10Rank (base (parentOwner three baseCount parent))
  detail : if parent < baseCount then used parent = false
    else archiveRank512 (short9Profile t (head10 code) 3) = three.value (parent-baseCount)

private structure FourEvidence (t : Certificate) (base : Nat → Nat) (baseCount : Nat)
    (three : Three10Family) (threeCount : Nat) (used : Nat → Bool)
    (w : Four10Family) (groups total i : Nat) : Prop where
  group : w.group i < groups
  parent : ParentKey t base baseCount three threeCount used (w.code i) (w.parent i)
  fits : quadFits (w.code i) = true
  value : quadProfile t (w.code i) = w.value i
  increasing : i+1 < total → w.rank i < w.rank (i+1)

private theorem fourEvidence {t : Certificate} {base : Nat → Nat} {baseCount : Nat}
    {three : Three10Family} {threeCount : Nat} {used : Nat → Bool}
    {w : Four10Family} {groups total count i : Nat}
    (verified : Checked (four10Check t base baseCount three threeCount used w groups total) 0 count)
    (hi : i < count) : FourEvidence t base baseCount three threeCount used w groups total i := by
  have row := verified i (Nat.zero_le _) hi
  simp only [four10Check, forceNat_eq, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, decide_eq_true_eq] at row
  rcases row with ⟨⟨⟨⟨⟨⟨hg, hp⟩, fit⟩, hk⟩, hd⟩, hv⟩, hr⟩
  have sf := fit
  simp only [quadFits, Bool.and_eq_true, decide_eq_true_eq] at sf
  refine ⟨hg, ⟨sf.1.1, hp, hk, ?_⟩, fit, hv, fun next => hr.resolve_left (by omega)⟩
  change if w.parentIndex (w.group i) < baseCount then used (w.parentIndex (w.group i)) = false
    else archiveRank512 (short9Profile t (head10 (w.code i)) 3) =
      three.value (w.parentIndex (w.group i)-baseCount)
  by_cases low : w.parentIndex (w.group i) < baseCount <;> simpa [low] using hd

private theorem short_owner_eq {t : Certificate} (good : Valid t 4096)
    (origin : t.value false 0 0 = 0) {m : Machine} (correct : Correct m)
    {base : Nat → Nat} {baseCount : Nat}
    (baseChecked : Checked (short10Check t base baseCount) 0 baseCount)
    {x y k l : Nat} (hx : head10Fits 1024 x = true) (hy : head10Fits 1024 y = true)
    (hk : k < baseCount) (hl : l < baseCount)
    (kx : short10Key t x = short10Rank (base k)) (ly : short10Key t y = short10Rank (base l))
    (same : m.run (encode 10 (head10 x)) = m.run (encode 10 (head10 y))) : k = l := by
  have h := short10_key_of_same good origin correct hx hy same
  rw [kx, ly] at h
  exact congrArg Fin.val (base10_rank_injective baseChecked (a₁ := ⟨k,hk⟩) (a₂ := ⟨l,hl⟩) h)

private theorem parentOwner_bound {t : Certificate} {base : Nat → Nat} {baseCount : Nat}
    {three : Three10Family} {threeGroups threeCount p : Nat}
    (checked : Checked (three10Check t base baseCount three threeGroups threeCount) 0 threeCount)
    (hp : p < baseCount+threeCount) : parentOwner three baseCount p < baseCount := by
  by_cases low : p < baseCount
  · simp [parentOwner, low]
  · simpa [parentOwner, low] using (three10_evidence checked (i := p-baseCount) (by omega)).owner

private theorem same_parent {t : Certificate} (good : Valid t 4096)
    (origin : t.value false 0 0 = 0) {m : Machine} (correct : Correct m)
    {base : Nat → Nat} {baseCount : Nat}
    (baseChecked : Checked (short10Check t base baseCount) 0 baseCount)
    {three : Three10Family} {threeGroups threeCount : Nat}
    (threeChecked : Checked (three10Check t base baseCount three threeGroups threeCount) 0 threeCount)
    {used : Nat → Bool} (usedChecked : Checked (splitOwnerCheck three used) 0 threeGroups)
    {x y p q : Nat}
    (hx : ParentKey t base baseCount three threeCount used x p)
    (hy : ParentKey t base baseCount three threeCount used y q)
    (same : m.run (encode 10 (head10 x)) = m.run (encode 10 (head10 y))) :
    p = q := by
  have owners := short_owner_eq good origin correct baseChecked
    (head10Fits_widen hx.fits (by decide)) (head10Fits_widen hy.fits (by decide))
    (parentOwner_bound threeChecked hx.bound) (parentOwner_bound threeChecked hy.bound)
    hx.short hy.short same
  by_cases pbase : p < baseCount <;> by_cases qbase : q < baseCount
  · simpa [parentOwner, pbase, qbase] using owners
  · have fin : q-baseCount < threeCount := by have := hy.bound; omega
    have e := three10_evidence threeChecked fin
    have yes : used (three.owner (q-baseCount)) = true := usedChecked _ (Nat.zero_le _) e.group
    have no : used p = false := by simpa [pbase] using hx.detail
    have eq : p = three.owner (q-baseCount) := by simpa [parentOwner, pbase, qbase] using owners
    simp_all
  · have fin : p-baseCount < threeCount := by have := hx.bound; omega
    have e := three10_evidence threeChecked fin
    have yes : used (three.owner (p-baseCount)) = true := usedChecked _ (Nat.zero_le _) e.group
    have no : used q = false := by simpa [qbase] using hy.detail
    have eq : three.owner (p-baseCount) = q := by simpa [parentOwner, pbase, qbase] using owners
    simp_all
  · have words := short10_profile_of_same good origin correct hx.fits hy.fits (d := 3)
      (by decide) (by decide) same
    have hxlong : archiveRank512 (short9Profile t (head10 x) 3) = three.value (p-baseCount) := by
      simpa [pbase] using hx.detail
    have hylong : archiveRank512 (short9Profile t (head10 y) 3) = three.value (q-baseCount) := by
      simpa [qbase] using hy.detail
    have values := hxlong.symm.trans ((congrArg archiveRank512 words).trans hylong)
    have ids : three.owner (p-baseCount) = three.owner (q-baseCount) := by
      simpa [parentOwner, pbase, qbase] using owners
    have rank : three.rank (p-baseCount) = three.rank (q-baseCount) := by
      simp only [Three10Family.rank, ids, values]
    have ep : p-baseCount < threeCount := by have := hx.bound; omega
    have eq : q-baseCount < threeCount := by have := hy.bound; omega
    have sub : p-baseCount = q-baseCount := congrArg Fin.val
      (three10_rank_injective threeChecked le_rfl (a₁ := ⟨p-baseCount,ep⟩)
        (a₂ := ⟨q-baseCount,eq⟩) rank)
    omega

private theorem three_parentKey {t : Certificate} {base : Nat → Nat} {baseCount : Nat}
    {three : Three10Family} {threeGroups threeCount : Nat} {used : Nat → Bool}
    (checked : Checked (three10Check t base baseCount three threeGroups threeCount) 0 threeCount)
    (i : Fin threeCount) : ParentKey t base baseCount three threeCount used (three.code i) (baseCount+i) := by
  have e := three10_evidence checked i.isLt
  have hi : ¬ baseCount+(i : Nat) < baseCount := by omega
  have eq : baseCount+(i : Nat)-baseCount = i := by omega
  refine ⟨e.fits, by omega, ?_, ?_⟩
  · simpa [parentOwner, hi, eq] using e.key
  · simpa [hi, eq] using e.value

private theorem four_increasing {t : Certificate} {base : Nat → Nat} {baseCount : Nat}
    {three : Three10Family} {threeCount : Nat} {used : Nat → Bool}
    {w : Four10Family} {groups total count i j : Nat}
    (verified : Checked (four10Check t base baseCount three threeCount used w groups total) 0 count)
    (cap : count ≤ total) (hi : i < j) (hj : j < count) : w.rank i < w.rank j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step := (fourEvidence verified (show j < count by omega)).increasing (by omega)
    by_cases eq : i = j
    · simpa [eq] using step
    · exact Nat.lt_trans (ih (by omega) (by omega)) step

private theorem four_injective {t : Certificate} (good : Valid t 4096)
    (origin : t.value false 0 0 = 0) {m : Machine} (correct : Correct m)
    {base : Nat → Nat} {baseCount : Nat}
    (baseChecked : Checked (short10Check t base baseCount) 0 baseCount)
    {three : Three10Family} {threeGroups threeCount : Nat}
    (threeChecked : Checked (three10Check t base baseCount three threeGroups threeCount) 0 threeCount)
    {used : Nat → Bool} (usedChecked : Checked (splitOwnerCheck three used) 0 threeGroups)
    {w : Four10Family} {groups total count : Nat}
    (verified : Checked (four10Check t base baseCount three threeCount used w groups total) 0 count)
    (cap : count ≤ total) :
    Function.Injective (fun i : Fin count => m.run (encode 10 (head10 (w.code i)))) := by
  intro i j same
  have left := fourEvidence verified i.isLt
  have right := fourEvidence verified j.isLt
  have parents := same_parent good origin correct baseChecked threeChecked usedChecked left.parent right.parent same
  have profile := quad_profile_of_same good origin correct left.fits right.fits same
  rw [left.value, right.value] at profile
  have ranks : w.rank i = w.rank j := by simp only [Four10Family.rank, parents, profile]
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact False.elim ((Nat.ne_of_lt (four_increasing verified cap lt j.isLt)) ranks)
  · exact eq
  · exact False.elim ((Nat.ne_of_lt (four_increasing verified cap gt i.isLt)) ranks.symm)

theorem four10_base_key {t : Certificate} {base : Nat → Nat} {baseCount : Nat}
    {three : Three10Family} {threeGroups threeCount : Nat}
    (threeChecked : Checked (three10Check t base baseCount three threeGroups threeCount) 0 threeCount)
    {used : Nat → Bool} {w : Four10Family} {fourGroups fourTotal fourCount : Nat}
    (verified : Checked (four10Check t base baseCount three threeCount used w fourGroups fourTotal) 0 fourCount)
    (i : Fin fourCount) :
    head10Fits 1024 (w.code i) = true ∧ ∃ j : Fin baseCount,
      short10Key t (w.code i) = short10Rank (base j) := by
  have e := (fourEvidence verified i.isLt).parent
  exact ⟨head10Fits_widen e.fits (by decide),
    ⟨⟨_, parentOwner_bound threeChecked e.bound⟩, e.short⟩⟩

/-- The archived states avoid any set disjoint from each of the three families.
Remove old representatives of split groups before counting overlap with the four-column states. -/
theorem four10_bound_excluding {t : Certificate} (good : Valid t 4096)
    (origin : t.value false 0 0 = 0) {m : Machine} [Fintype m.State] (correct : Correct m)
    {base : Nat → Nat} {baseCount : Nat}
    (baseChecked : Checked (short10Check t base baseCount) 0 baseCount)
    {three : Three10Family} {threeGroups threeCount : Nat}
    (threeChecked : Checked (three10Check t base baseCount three threeGroups threeCount) 0 threeCount)
    {used : Nat → Bool} (usedChecked : Checked (splitOwnerCheck three used) 0 threeGroups)
    {w : Four10Family} {fourGroups fourTotal fourCount : Nat}
    (verified : Checked (four10Check t base baseCount three threeCount used w fourGroups fourTotal) 0 fourCount)
    (cap : fourCount ≤ fourTotal) (exclude : Finset m.State)
    (baseOutside : ∀ i : Fin baseCount, m.run (encode 10 (head10 (short10Code (base i)))) ∉ exclude)
    (threeOutside : ∀ i : Fin threeCount, m.run (encode 10 (head10 (three.code i))) ∉ exclude)
    (fourOutside : ∀ i : Fin fourCount, m.run (encode 10 (head10 (w.code i))) ∉ exclude) :
    baseCount + threeCount + fourCount + exclude.card ≤ Fintype.card m.State + threeGroups + fourGroups := by
  classical
  let state (q : Nat) := m.run (encode 10 (head10 q))
  let old (i : Fin baseCount) := state (short10Code (base i))
  let mid (j : Fin threeCount) := state (three.code j)
  let new (k : Fin fourCount) := state (w.code k)
  let removed (g : Fin threeGroups) := state (short10Code (base (three.oldIndex g)))
  let overlap (g : Fin fourGroups) := state (parentCode base three baseCount (w.parentIndex g))
  let allOld := Finset.univ.image old
  let removeSet := Finset.univ.image removed
  let unsplit := allOld \ removeSet
  let midSet := Finset.univ.image mid
  let parents := unsplit ∪ midSet
  let newSet := Finset.univ.image new
  let overlapSet := Finset.univ.image overlap
  have disjoint : Disjoint unsplit midSet := Finset.disjoint_left.mpr (by
    intro s ho hm
    obtain ⟨inOld, excluded⟩ := Finset.mem_sdiff.mp ho
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp inOld
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    have oldKey := baseChecked i (Nat.zero_le _) i.isLt
    simp only [short10Check, forceNat_eq, Bool.and_eq_true, beq_iff_eq] at oldKey
    have midKey := three10_evidence threeChecked j.isLt
    have ident : (i : Nat) = three.owner j := short_owner_eq good origin correct baseChecked
      oldKey.1.1 (head10Fits_widen midKey.fits (by decide)) i.isLt midKey.owner
      oldKey.1.2 midKey.key (hi.trans hj.symm)
    apply excluded
    refine Finset.mem_image.mpr ⟨⟨three.group j, midKey.group⟩, Finset.mem_univ _, ?_⟩
    change state (short10Code (base (three.owner j))) = s
    rw [← ident]
    exact hi)
  have covered : parents ∩ newSet ⊆ overlapSet := by
    intro s member
    obtain ⟨fromParent, fromNew⟩ := Finset.mem_inter.mp member
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp fromNew
    have kKey := fourEvidence verified k.isLt
    refine Finset.mem_image.mpr ⟨⟨w.group k, kKey.group⟩, Finset.mem_univ _, ?_⟩
    change state (parentCode base three baseCount (w.parent k)) = s
    rcases Finset.mem_union.mp fromParent with fromOld | fromMid
    · obtain ⟨inOld, excluded⟩ := Finset.mem_sdiff.mp fromOld
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp inOld
      have oldKey := baseChecked i (Nat.zero_le _) i.isLt
      simp only [short10Check, forceNat_eq, Bool.and_eq_true, beq_iff_eq] at oldKey
      have ids : (i : Nat) = parentOwner three baseCount (w.parent k) :=
        short_owner_eq good origin correct baseChecked oldKey.1.1
          (head10Fits_widen kKey.parent.fits (by decide)) i.isLt
          (parentOwner_bound threeChecked kKey.parent.bound) oldKey.1.2 kKey.parent.short
          (hi.trans hk.symm)
      by_cases low : w.parent k < baseCount
      · have eq : (i : Nat) = w.parent k := by simpa [parentOwner, low] using ids
        rw [parentCode, ite_eq_left low, ← eq]
        exact hi
      · have bound := kKey.parent.bound
        let j : Fin threeCount := ⟨w.parent k-baseCount, by omega⟩
        have midKey := three10_evidence threeChecked j.isLt
        have eq : (i : Nat) = three.owner j := by simpa [parentOwner, low, j] using ids
        exfalso
        apply excluded
        refine Finset.mem_image.mpr ⟨⟨three.group j, midKey.group⟩, Finset.mem_univ _, ?_⟩
        change state (short10Code (base (three.owner j))) = s
        rw [← eq]
        exact hi
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp fromMid
      have eq := same_parent good origin correct baseChecked threeChecked usedChecked
        kKey.parent (three_parentKey threeChecked j) (hk.trans hj.symm)
      rw [eq, parentCode, ite_eq_right (show ¬ baseCount+(j : Nat) < baseCount by omega)]
      rw [show baseCount+(j : Nat)-baseCount = j by omega]
      exact hj
  have old_inj : Function.Injective old := short10_injective good origin baseChecked le_rfl m correct
  have mid_inj : Function.Injective mid := three10_injective good origin baseChecked threeChecked le_rfl m correct
  have new_inj : Function.Injective new := four_injective good origin correct baseChecked threeChecked usedChecked verified cap
  have a : allOld.card = baseCount := by simp [allOld, Finset.card_image_of_injective _ old_inj]
  have b : midSet.card = threeCount := by simp [midSet, Finset.card_image_of_injective _ mid_inj]
  have c : newSet.card = fourCount := by simp [newSet, Finset.card_image_of_injective _ new_inj]
  have removedBound : removeSet.card ≤ threeGroups := by simpa [removeSet] using
    (Finset.card_image_le (s := Finset.univ) (f := removed))
  have overlapBound : overlapSet.card ≤ fourGroups := by simpa [overlapSet] using
    (Finset.card_image_le (s := Finset.univ) (f := overlap))
  have cut : unsplit.card + (allOld ∩ removeSet).card = allOld.card := Finset.card_sdiff_add_card_inter _ _
  have dropped := Finset.card_le_card (Finset.inter_subset_right (s₁ := allOld) (s₂ := removeSet))
  have p : parents.card = unsplit.card + midSet.card := Finset.card_union_of_disjoint disjoint
  have outside : Disjoint (parents ∪ newSet) exclude := Finset.disjoint_left.mpr (by
    intro s hs he
    rcases Finset.mem_union.mp hs with hp | hn
    · rcases Finset.mem_union.mp hp with ho | hm
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp ho).1
        apply baseOutside i
        change old i ∈ exclude
        rwa [hi]
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
        apply threeOutside i
        change mid i ∈ exclude
        rwa [hi]
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hn
      apply fourOutside i
      change new i ∈ exclude
      rwa [hi])
  have unionBound := ((parents ∪ newSet) ∪ exclude).card_le_univ
  rw [Finset.card_union_of_disjoint outside] at unionBound
  have interBound := Finset.card_le_card covered
  have unionCard := Finset.card_union_add_card_inter parents newSet
  omega

/-- The three archived families already give a bound without additional representatives. -/
theorem four10_bound {t : Certificate} (good : Valid t 4096)
    (origin : t.value false 0 0 = 0) {m : Machine} [Fintype m.State] (correct : Correct m)
    {base : Nat → Nat} {baseCount : Nat}
    (baseChecked : Checked (short10Check t base baseCount) 0 baseCount)
    {three : Three10Family} {threeGroups threeCount : Nat}
    (threeChecked : Checked (three10Check t base baseCount three threeGroups threeCount) 0 threeCount)
    {used : Nat → Bool} (usedChecked : Checked (splitOwnerCheck three used) 0 threeGroups)
    {w : Four10Family} {fourGroups fourTotal fourCount : Nat}
    (verified : Checked (four10Check t base baseCount three threeCount used w fourGroups fourTotal) 0 fourCount)
    (cap : fourCount ≤ fourTotal) :
    baseCount + threeCount + fourCount ≤ Fintype.card m.State + threeGroups + fourGroups := by
  simpa using four10_bound_excluding good origin correct baseChecked threeChecked usedChecked verified cap
    ∅ (by simp) (by simp) (by simp)

#print axioms four10_bound

end PassNim.Large
