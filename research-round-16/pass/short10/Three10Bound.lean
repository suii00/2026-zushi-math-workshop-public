import Short10Bound
import Three10Check
import Mathlib.Data.Finset.Card

namespace PassNim.Large
open PassNim

structure Three10Evidence (t : Certificate) (base : Nat → Nat) (baseCount : Nat)
    (w : Three10Family) (groups total i : Nat) : Prop where
  group : w.group i < groups
  owner : w.owner i < baseCount
  fits : head10Fits 512 (w.code i) = true
  key : short10Key t (w.code i) = short10Rank (base (w.owner i))
  value : archiveRank512 (short9Profile t (head10 (w.code i)) 3) = w.value i
  increasing : i+1 < total → w.rank i < w.rank (i+1)

theorem three10_evidence {t : Certificate} {base : Nat → Nat} {baseCount : Nat}
    {w : Three10Family} {groups total count i : Nat}
    (verified : Checked (three10Check t base baseCount w groups total) 0 count)
    (hi : i < count) : Three10Evidence t base baseCount w groups total i := by
  have h := verified i (Nat.zero_le _) hi
  simp only [three10Check, forceNat_eq, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hg, ho⟩, hf⟩, hk⟩, hv⟩, hr⟩
  exact ⟨hg, ho, hf, hk, hv, fun next => hr.resolve_left (by omega)⟩

theorem base10_rank_injective {t : Certificate} {base : Nat → Nat} {baseCount : Nat}
    (verified : Checked (short10Check t base baseCount) 0 baseCount) :
    Function.Injective (fun i : Fin baseCount => short10Rank (base i)) := by
  intro i j same
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact False.elim ((Nat.ne_of_lt (short10_increasing verified le_rfl lt j.isLt)) same)
  · exact eq
  · exact False.elim ((Nat.ne_of_lt (short10_increasing verified le_rfl gt i.isLt)) same.symm)

theorem head10Fits_widen {side more code : Nat} (fits : head10Fits side code = true)
    (le : side ≤ more) : head10Fits more code = true := by
  simp only [head10Fits, Bool.and_eq_true, decide_eq_true_eq] at fits ⊢
  omega

private theorem three10_increasing {t : Certificate} {base : Nat → Nat} {baseCount : Nat}
    {w : Three10Family} {groups total count i j : Nat}
    (verified : Checked (three10Check t base baseCount w groups total) 0 count)
    (cap : count ≤ total) (hi : i < j) (hj : j < count) : w.rank i < w.rank j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step := (three10_evidence verified (show j < count by omega)).increasing
      (by omega)
    by_cases eq : i = j
    · simpa [eq] using step
    · exact Nat.lt_trans (ih (by omega) (by omega)) step

theorem three10_rank_injective {t : Certificate} {base : Nat → Nat} {baseCount : Nat}
    {w : Three10Family} {groups total count : Nat}
    (verified : Checked (three10Check t base baseCount w groups total) 0 count)
    (cap : count ≤ total) : Function.Injective (fun i : Fin count => w.rank i) := by
  intro i j ranks
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact False.elim ((Nat.ne_of_lt (three10_increasing verified cap lt j.isLt)) ranks)
  · exact eq
  · exact False.elim ((Nat.ne_of_lt (three10_increasing verified cap gt i.isLt)) ranks.symm)

theorem three10_injective {t : Certificate} (good : Valid t 4096)
    (origin : t.value false 0 0 = 0) {base : Nat → Nat} {baseCount : Nat}
    (baseVerified : Checked (short10Check t base baseCount) 0 baseCount)
    {w : Three10Family} {groups total count : Nat}
    (verified : Checked (three10Check t base baseCount w groups total) 0 count)
    (cap : count ≤ total) (m : Machine) (correct : Correct m) :
    Function.Injective (fun i : Fin count => m.run (encode 10 (head10 (w.code i)))) := by
  intro i j same
  have left := three10_evidence verified i.isLt
  have right := three10_evidence verified j.isLt
  have parents := short10_key_of_same good origin correct
    (head10Fits_widen left.fits (by decide)) (head10Fits_widen right.fits (by decide)) same
  rw [left.key, right.key] at parents
  have ids : w.owner i = w.owner j := congrArg Fin.val (base10_rank_injective baseVerified
    (a₁ := ⟨w.owner i, left.owner⟩) (a₂ := ⟨w.owner j, right.owner⟩) parents)
  have words := short10_profile_of_same good origin correct
    left.fits right.fits (d := 3) (by decide) (by decide) same
  have values := left.value.symm.trans ((congrArg archiveRank512 words).trans right.value)
  have ranks : w.rank i = w.rank j := by simp only [Three10Family.rank, ids, values]
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact False.elim ((Nat.ne_of_lt (three10_increasing verified cap lt j.isLt)) ranks)
  · exact eq
  · exact False.elim ((Nat.ne_of_lt (three10_increasing verified cap gt i.isLt)) ranks.symm)

/-- Retain the checked base and add the verified distinct three-column states,
with at most one duplicate for each represented base group. -/
theorem three10_bound {t : Certificate} (good : Valid t 4096)
    (origin : t.value false 0 0 = 0) {base : Nat → Nat} {baseCount : Nat}
    (baseVerified : Checked (short10Check t base baseCount) 0 baseCount)
    {w : Three10Family} {groups total count : Nat}
    (verified : Checked (three10Check t base baseCount w groups total) 0 count)
    (cap : count ≤ total) (m : Machine) [Fintype m.State] (correct : Correct m) :
    baseCount + count ≤ Fintype.card m.State + groups := by
  classical
  let state (q : Nat) := m.run (encode 10 (head10 q))
  let old (i : Fin baseCount) := state (short10Code (base i))
  let new (i : Fin count) := state (w.code i)
  let representatives (g : Fin groups) := state (short10Code (base (w.oldIndex g)))
  let A := Finset.univ.image old
  let B := Finset.univ.image new
  let C := Finset.univ.image representatives
  have cover : A ∩ B ⊆ C := by
    intro s hs
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hs
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hb
    have left := baseVerified i (Nat.zero_le _) i.isLt
    simp only [short10Check, forceNat_eq, Bool.and_eq_true, beq_iff_eq] at left
    have right := three10_evidence verified j.isLt
    have ranks := short10_key_of_same good origin correct left.1.1
      (head10Fits_widen right.fits (by decide)) (hi.trans hj.symm)
    rw [left.1.2, right.key] at ranks
    have eq : (i : Nat) = w.owner j := congrArg Fin.val (base10_rank_injective baseVerified
      (a₁ := i) (a₂ := ⟨w.owner j, right.owner⟩) ranks)
    refine Finset.mem_image.mpr ⟨⟨w.group j, right.group⟩, Finset.mem_univ _, ?_⟩
    change state (short10Code (base (w.owner j))) = s
    rw [← eq]
    exact hi
  have iold : Function.Injective old := short10_injective good origin baseVerified le_rfl m correct
  have inew : Function.Injective new := three10_injective good origin baseVerified verified cap m correct
  have ha : A.card = baseCount := by simp [A, Finset.card_image_of_injective _ iold]
  have hb : B.card = count := by simp [B, Finset.card_image_of_injective _ inew]
  have hc : C.card ≤ groups := by simpa [C] using
    (Finset.card_image_le (s := Finset.univ) (f := representatives))
  have unionBound := (A ∪ B).card_le_univ
  have interBound := Finset.card_le_card cover
  have unionCard := Finset.card_union_add_card_inter A B
  omega

#print axioms three10_bound
end PassNim.Large
