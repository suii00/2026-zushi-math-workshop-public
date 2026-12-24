import CubeProfiles
import CubeSemantics
import MultiBound

namespace PassNim.Large
open PassNim

private structure CubeEvidence (t : Certificate) (w : Replacement) (g n i : Nat) : Prop where
  group : w.group i < g
  owner : w.owner i < 137116
  key : Key (w.owner i) (w.code i)
  fit : prefixFits 128 (w.code i) = true
  response : profile t (w.code i) 4 = w.value i
  sorted : i+1 < n → w.rank i < w.rank (i+1)

private theorem cube_evidence {t : Certificate} {w : Replacement} {g n i : Nat}
    (all : Checked (cubeCheck t w.owner w.group w.code w.value g n) 0 n)
    (hi : i < n) : CubeEvidence t w g n i := by
  have h := all i (Nat.zero_le _) hi
  simp only [cubeCheck, forceNat_eq, fastProfile_eq, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hg, ho⟩, hf⟩, hs⟩, hl⟩, hv⟩, hm⟩ := h
  have big : prefixFits 256 (w.code i) = true := by
    simp only [prefixFits, Bool.and_eq_true, decide_eq_true_eq] at hf ⊢
    omega
  refine ⟨hg, ho, ⟨big, hs, ?_⟩, hf, hv, ?_⟩
  · split <;> rename_i sp
    · exact ⟨hf, by simpa [sp] using hl⟩
    · simpa [sp] using hl
  · intro next
    exact hm.resolve_left (by omega)

theorem cube_bound {t : Certificate} (good : Valid t 2048) (origin : t.value false 0 0 = 0)
    {w : Replacement} {g n : Nat}
    (all : Checked (cubeCheck t w.owner w.group w.code w.value g n) 0 n)
    (m : Machine) [Fintype m.State] (correct : Correct m) :
    137116 + n ≤ Fintype.card m.State + g := by
  apply replacement_bound_of (w := w) m correct
    (fun j => (cube_evidence all j.isLt).group)
    (fun j => (cube_evidence all j.isLt).owner)
    (fun j => (cube_evidence all j.isLt).key)
    (fun i hi => (cube_evidence all (show i < n by omega)).sorted hi)
  intro i j eq
  have a := cube_evidence all i.isLt
  have b := cube_evidence all j.isLt
  have h := cube_profile4_eq good origin correct a.fit b.fit eq
  rwa [a.response, b.response] at h

end PassNim.Large
