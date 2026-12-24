import MultiProfiles
import Mathlib.Data.Finset.Card

namespace PassNim.Large
open PassNim

private theorem fits_mono {q l h : Nat} (p : prefixFits l q = true) (b : l ≤ h) :
    prefixFits h q = true := by
  simp only [prefixFits, Bool.and_eq_true, decide_eq_true_eq] at p ⊢
  omega

/-- A prefix with the original adaptive short/long key numbered k. -/
structure Key (k q : Nat) : Prop where
  bound : prefixFits 256 q = true
  short : shortProfile largeData q = family.short k
  long : if family.split (family.short k) then
      prefixFits 128 q = true ∧ profile largeData q 3 = family.long k
    else family.long k = 0

private theorem oldKey {k : Nat} (hk : k<137116) : Key k (family.code k) := by
  have e := completeFamily k (Nat.zero_le _) hk
  simp only [recordCheck,Bool.and_eq_true,beq_iff_eq] at e
  refine ⟨e.1.1.1,e.1.1.2,?_⟩
  have l := e.1.2
  split <;> rename_i sp
  · simpa [sp] using l
  · simpa [sp] using l

private structure Evidence (w : Replacement) (g n i : Nat) : Prop where
  group : w.group i < g
  owner : w.owner i < 137116
  key : Key (w.owner i) (w.code i)
  fit : prefixFits 64 (w.code i) = true
  val : profile largeData (w.code i) 4 = w.value i
  sorted : i+1 < n → w.rank i < w.rank (i+1)

private theorem evidence {w : Replacement} {g n i : Nat}
    (all : Checked (replacementCheck w g n) 0 n) (hi : i<n) : Evidence w g n i := by
  have e := all i (Nat.zero_le _) hi
  simp only [replacementCheck,forceNat_eq,fastProfile_eq,Bool.and_eq_true,beq_iff_eq,
    Bool.or_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨hg,hk⟩,hf⟩,hs⟩,hl⟩,hv⟩,hm⟩ := e
  refine ⟨hg,hk,⟨fits_mono hf (by decide),hs,?_⟩,hf,hv,by omega⟩
  split <;> rename_i sp
  · exact ⟨fits_mono hf (by decide),by simpa [sp] using hl⟩
  · simpa [sp] using hl

private theorem same_owner {k l x y : Nat} (kx : Key k x) (ly : Key l y)
    (hk : k<137116) (hl : l<137116) {m : Machine} (correct : Correct m)
    (same : m.run (encode 8 (wordHead x)) = m.run (encode 8 (wordHead y))) : k=l := by
  have hs := short_eq largeComplete largeOrigin correct kx.bound ly.bound same
  rw [kx.short,ly.short] at hs
  have hlng : family.long k=family.long l := by
    have a := kx.long
    have b := ly.long
    rw [← hs] at b
    by_cases sp : family.split (family.short k) = true
    · simp [sp] at a b
      have e := profile_eq largeComplete largeOrigin correct (d:=3) a.1 b.1 (by decide) (by decide) same
      exact a.2.symm.trans (e.trans b.2)
    · simp [sp] at a b
      exact a.trans b.symm
  have r : family.rank k = family.rank l := by simp only [Family.rank,hs,hlng]
  rcases Nat.lt_trichotomy k l with h|h|h
  · have := increasing completeFamily h hl; omega
  · exact h
  · have := increasing completeFamily h hk; omega

/-- Retain the old states and add n verified states. At most g states can
belong to both images, since each new prefix has a certified old key. -/
theorem replacement_bound_of {w : Replacement} {g n : Nat}
    (m : Machine) [Fintype m.State] (correct : Correct m)
    (groups : ∀ i : Fin n, w.group i < g)
    (owners : ∀ i : Fin n, w.owner i < 137116)
    (keys : ∀ i : Fin n, Key (w.owner i) (w.code i))
    (strict : ∀ i, i+1 < n → w.rank i < w.rank (i+1))
    (values : ∀ i j : Fin n, m.run (encode 8 (wordHead (w.code i))) =
        m.run (encode 8 (wordHead (w.code j))) → w.value i = w.value j) : 137116+n ≤ Fintype.card m.State + g := by
  classical
  let state (q : Nat) := m.run (encode 8 (wordHead q))
  let old (i : Fin 137116) := state (family.code i)
  let fresh (j : Fin n) := state (w.code j)
  let target (j : Fin g) := state (family.code (w.oldIndex j))
  have old_inj : Function.Injective old := by
    intro i j e; exact injective completeFamily largeComplete largeOrigin m correct e
  have inc (i j : Nat) (lt : i<j) (hj : j<n) : w.rank i < w.rank j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have step := strict j hj
      by_cases h : i=j
      · simpa [h] using step
      · exact Nat.lt_trans (ih (by omega) (by omega)) step
  have new_inj : Function.Injective fresh := by
    intro i j e
    have ki := same_owner (keys i) (keys j) (owners i) (owners j) correct e
    have val := values i j e
    have r : w.rank i = w.rank j := by simp only [Replacement.rank,ki,val]
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with h|h|h
    · have := inc _ _ h j.isLt; omega
    · exact h
    · have := inc _ _ h i.isLt; omega
  let A := Finset.univ.image old
  let B := Finset.univ.image fresh
  let T := Finset.univ.image target
  have cover : A ∩ B ⊆ T := by
    intro s h
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hb
    have eq := same_owner (oldKey i.isLt) (keys j) i.isLt (owners j) correct (hi.trans hj.symm)
    refine Finset.mem_image.mpr ⟨⟨w.group j,groups j⟩,Finset.mem_univ _,?_⟩
    change state (family.code (w.owner j)) = s
    rw [←eq]
    exact hi
  have ha : A.card=137116 := by simp [A,Finset.card_image_of_injective _ old_inj]
  have hb : B.card=n := by simp [B,Finset.card_image_of_injective _ new_inj]
  have ht : T.card ≤ g := by simpa [T] using (Finset.card_image_le (s:=Finset.univ) (f:=target))
  have hu := (A ∪ B).card_le_univ
  have hi := Finset.card_le_card cover
  have hh := Finset.card_union_add_card_inter A B
  omega

theorem replacement_bound {w : Replacement} {g n : Nat}
    (all : Checked (replacementCheck w g n) 0 n) (m : Machine) [Fintype m.State]
    (correct : Correct m) : 137116+n ≤ Fintype.card m.State + g := by
  apply replacement_bound_of (w:=w) m correct
    (fun j => (evidence all j.isLt).group)
    (fun j => (evidence all j.isLt).owner)
    (fun j => (evidence all j.isLt).key)
    (fun i hi => (evidence all (show i<n by omega)).sorted hi)
  intro i j eq
  have a := evidence all i.isLt
  have b := evidence all j.isLt
  have h := profile_eq largeComplete largeOrigin correct (d:=4) a.fit b.fit (by decide) (by decide) eq
  rwa [a.val,b.val] at h

end PassNim.Large
