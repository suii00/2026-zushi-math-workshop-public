import MultiBound
import RectProfiles
namespace PassNim.Large
open PassNim

private theorem rect_short_fit {q : Nat} (h : rectFits q = true) :
    prefixFits 128 q = true ∧ prefixFits 256 q = true := by
  simp only [rectFits,prefixFits,Bool.and_eq_true,decide_eq_true_eq] at *
  omega

/-- In the table theorem c is a proposed completion, not a table index. -/
private theorem response4 {m : Machine} (hc : Correct m) {q u v k : Nat}
    (hq : rectFits q = true) (hu : u<16) (hv : v<16) (hk : k<16) :
    m.accept (m.run (encode 8 (wordHead q) ++ encode 4 ⟨u,v,k⟩)) ↔
      largeData.value true ((wordHead q).a*16+u) ((wordHead q).b*16+v) = (wordHead q).c*16+k := by
  simp only [rectFits,Bool.and_eq_true,decide_eq_true_eq] at hq
  have p : fits 8 (wordHead q) := by change _<256 ∧ _<256 ∧ _<256; omega
  have s : fits 4 ⟨u,v,k⟩ := ⟨hu,hv,hk⟩
  have hword : encode 8 (wordHead q) ≠ [] := by simp [encode]
  have h := hc (encode 8 (wordHead q) ++ encode 4 ⟨u,v,k⟩) (by simp [hword])
  unfold decode at h
  rw [List.foldl_append,read_encode _ _ _ p,read_encode _ _ _ s] at h
  simp only [combine,Nat.zero_mul,Nat.zero_add] at h
  exact h.trans (completion_correct largeComplete largeOrigin true _ _ _
    (show (wordHead q).a*16+u<1024 by omega) (show (wordHead q).b*16+v<1024 by omega))

theorem rect_profile_eq {x y : Nat} {m : Machine} (correct : Correct m)
    (hx : rectFits x = true) (hy : rectFits y = true)
    (e : m.run (encode 8 (wordHead x)) = m.run (encode 8 (wordHead y))) :
    profile largeData x 4 = profile largeData y 4 := by
  apply digits_congr
  intro i hi
  change i<256 at hi
  apply digit_congr
  intro k hk
  have hu : i/16<16 := by omega
  have hv : i%16<16 := Nat.mod_lt _ (by decide)
  let suffix := encode 4 ⟨i/16,i%16,k⟩
  have same : m.run (encode 8 (wordHead x) ++ suffix) =
      m.run (encode 8 (wordHead y) ++ suffix) := by
    simpa only [Machine.run,List.foldl_append] using congrArg (fun st => suffix.foldl m.step st) e
  exact (response4 correct hx hu hv hk).symm.trans
    ((congrArg m.accept same).to_iff.trans (response4 correct hy hu hv hk))

private structure RectEvidence (w : Replacement) (g n i : Nat) : Prop where
  group : w.group i < g
  owner : w.owner i < 137116
  key : Key (w.owner i) (w.code i)
  fit : rectFits (w.code i) = true
  val : profile largeData (w.code i) 4 = w.value i
  sorted : i+1 < n → w.rank i < w.rank (i+1)

private theorem rect_evidence {w : Replacement} {g n i : Nat}
    (all : Checked (rectCheck w g n) 0 n) (hi : i<n) : RectEvidence w g n i := by
  have e := all i (Nat.zero_le _) hi
  simp only [rectCheck,forceNat_eq,fastProfile_eq,Bool.and_eq_true,beq_iff_eq,
    Bool.or_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨hg,hk⟩,hf⟩,hs⟩,hl⟩,hv⟩,hm⟩ := e
  obtain ⟨small,big⟩ := rect_short_fit hf
  refine ⟨hg,hk,⟨big,hs,?_⟩,hf,hv,by omega⟩
  split <;> rename_i sp
  · exact ⟨small,by simpa [sp] using hl⟩
  · simpa [sp] using hl

theorem rectangle_bound {w : Replacement} {g n : Nat}
    (all : Checked (rectCheck w g n) 0 n) (m : Machine) [Fintype m.State]
    (correct : Correct m) : 137116+n ≤ Fintype.card m.State + g := by
  apply replacement_bound_of (w:=w) m correct
    (fun j => (rect_evidence all j.isLt).group)
    (fun j => (rect_evidence all j.isLt).owner)
    (fun j => (rect_evidence all j.isLt).key)
    (fun i hi => (rect_evidence all (show i<n by omega)).sorted hi)
  intro i j eq
  have a := rect_evidence all i.isLt
  have b := rect_evidence all j.isLt
  have h := rect_profile_eq correct a.fit b.fit eq
  rwa [a.val,b.val] at h

end PassNim.Large
