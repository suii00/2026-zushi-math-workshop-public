import LargeBound
import LargeChecks
import Mathlib.Data.Fintype.Sum

namespace PassNim.Large
open PassNim

structure Fourth where
  code : Nat → Nat
  value : Nat → Nat

def fourthCheck (w : Fourth) (n i : Nat) : Bool :=
  forceNat (w.code i) fun q =>
  prefixFits 64 q && (fastProfile largeData q 0 == 0) &&
  (fastProfile largeData q 1 == 0) && (fastProfile largeData q 2 == 0) &&
  (fastProfile largeData q 3 == 0) && (fastProfile largeData q 4 == w.value i) &&
  (i+1 >= n || w.value i < w.value (i+1))

private theorem info {w : Fourth} {n i : Nat}
    (h : Checked (fourthCheck w n) 0 n) (hi : i<n) :
    prefixFits 64 (w.code i) = true ∧ shortProfile largeData (w.code i) = 0 ∧
    profile largeData (w.code i) 3 = 0 ∧ profile largeData (w.code i) 4 = w.value i ∧
    (i+1<n → w.value i < w.value (i+1)) := by
  have hh := h i (Nat.zero_le _) hi
  simp only [fourthCheck, forceNat_eq, fastProfile_eq, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
  rcases hh with ⟨⟨⟨⟨⟨⟨fit,h0⟩,h1⟩,h2⟩,h3⟩,h4⟩,hs⟩
  exact ⟨fit, by simp [shortProfile,h0,h1,h2],h3,h4,by omega⟩

private theorem extendFits {x lo hi : Nat} (h : prefixFits lo x = true) (bounds : lo ≤ hi) :
    prefixFits hi x = true := by
  simp only [prefixFits, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  omega

theorem refined_state_bound {w : Fourth} {n : Nat}
    (checked : Checked (fourthCheck w n) 0 n) (m : Machine) [Fintype m.State]
    (correct : Correct m) : 137115+n ≤ Fintype.card m.State := by
  let pos (q : Nat) := m.run (encode 8 (wordHead q))
  let old (i : Fin 137115) : Fin 137116 := ⟨i.val+1, by omega⟩
  let left (i : Fin 137115) := pos (family.code (old i))
  let right (j : Fin n) := pos (w.code j)
  have leftInj : Function.Injective left := by
    intro i j same
    have eq := injective completeFamily largeComplete largeOrigin m correct (i:=old i) (j:=old j) same
    apply Fin.ext
    have := congrArg Fin.val eq
    simpa [old] using this
  have inc (i j : Nat) (hij : i<j) (hj : j<n) : w.value i < w.value j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have step := (info checked (show j<n by omega)).2.2.2.2 hj
      by_cases h : i=j
      · simpa [h] using step
      · exact Nat.lt_trans (ih (by omega) (by omega)) step
  have rightInj : Function.Injective right := by
    intro i j same
    obtain ⟨fi,_,_,pi,_⟩ := info checked i.isLt
    obtain ⟨fj,_,_,pj,_⟩ := info checked j.isLt
    have eq := profile_eq largeComplete largeOrigin correct (d:=4) fi fj (by decide) (by decide) same
    rw [pi,pj] at eq
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with h|h|h
    · have := inc _ _ h j.isLt; omega
    · exact h
    · have := inc _ _ h i.isLt; omega
  have disjoint (i : Fin 137115) (j : Fin n) : left i ≠ right j := by
    intro same
    let k := (old i).val
    have hk : k<137116 := (old i).isLt
    have entry := completeFamily k (Nat.zero_le _) hk
    simp only [recordCheck,Bool.and_eq_true,beq_iff_eq] at entry
    obtain ⟨fj,sj,lj,_,_⟩ := info checked j.isLt
    have se := short_eq largeComplete largeOrigin correct entry.1.1.1 (extendFits fj (by decide)) same
    have zs : family.short k = 0 := entry.1.1.2.symm.trans (se.trans sj)
    have zl : family.long k = 0 := by
      have c := entry.1.2
      by_cases sp : family.split (family.short k) = true
      · simp [sp] at c
        have pe := profile_eq largeComplete largeOrigin correct (d:=3) c.1
          (extendFits (hi:=128) fj (by decide)) (by decide) (by decide) same
        exact c.2.symm.trans (pe.trans lj)
      · simpa [sp] using c
    have lt := increasing completeFamily (i:=0) (j:=k) (by simp [k, old]) hk
    have rz : family.rank k = 0 := by simp [Family.rank,zs,zl]
    rw [rz] at lt
    omega
  have inj : Function.Injective (Sum.elim left right) := by
    intro x y eq
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (leftInj eq)
      | inr j => exact False.elim (disjoint i j eq)
    | inr i =>
      cases y with
      | inl j => exact False.elim (disjoint j i eq.symm)
      | inr j => exact congrArg Sum.inr (rightInj eq)
  simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_le_of_injective _ inj

end PassNim.Large
