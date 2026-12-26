module
public import EdgeLoss.MatchNumber

@[expose] public section

/-! Matching exchange and conditional numerical bounds for Active.md.
The rooted tree construction, score tables and projection are separate. -/

namespace EdgeLoss.Active

open SimpleGraph Finset Delivery

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {k l : ℕ} {z : V}

private theorem peel (p : Paired G T l) (hz : z ∈ T) :
    ∃ (y : V) (U : Finset V) (j : ℕ), T = insert z (insert y U) ∧ l = j+1 ∧
      G.Adj z y ∧ z ∉ U ∧ y ∉ U ∧ Paired G U j := by
  induction p with
  | empty => simp at hz
  | @step A n a b r ab ha hb ih =>
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨b,A,n,rfl,rfl,ab,ha,hb,r⟩
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨a,A,n,insert_comm ..,rfl,ab.symm,hb,ha,r⟩
    obtain ⟨y,U,j,rfl,rfl,e,hz',hy,q⟩ := ih hz
    simp only [mem_insert, not_or] at ha hb
    refine ⟨y,insert a (insert b U),j+1,?_,rfl,e,?_,?_,q.step ab ha.2.2 hb.2.2⟩
    · ext
      simp only [mem_insert]
      tauto
    · simp [Ne.symm ha.1,Ne.symm hb.1,hz']
    · simp [Ne.symm ha.2.1,Ne.symm hb.2.1,hy]

/-- Start with an edge of the second matching at z. Either transfer the
uncovered vertex to another endpoint or enlarge the first matching. -/
theorem transfer (p : Paired G S k) (q : Paired G T l) (hs : z ∉ S) (ht : z ∈ T) :
    (∃ w ∈ S, w ∉ T ∧ Paired G (insert w (T.erase z)) l) ∨
    (∃ w ∈ T, w ∉ S ∧ w ≠ z ∧ Paired G (insert z (insert w S)) (k+1)) := by
  generalize bound : k+l = n
  induction n using Nat.strong_induction_on generalizing S T k l z with
  | ind n ih =>
    obtain ⟨y,U,j,rfl,rfl,e,hz,hy,r⟩ := peel q ht
    by_cases h : y ∈ S
    · rcases ih (j+k) (by omega) r p hy h rfl with ⟨w,hw,hn,f⟩ | ⟨w,hw,hn,ne,f⟩
      · have wz : w ≠ z := fun he => hz (he ▸ hw)
        have yw : y ≠ w := fun he => hn (he ▸ h)
        right
        refine ⟨w,by simp [hw],hn,wz,?_⟩
        have a := f.step e (by simp [Ne.symm wz,hs]) (by simp [yw])
        rw [insert_comm y w,insert_erase h] at a
        exact a
      · have wz : w ≠ z := fun he => hs (he ▸ hw)
        left
        refine ⟨w,hw,by simp [ne,wz,hn],?_⟩
        rw [erase_insert (by simp [e.ne,hz]), insert_comm w y]
        exact f
    · exact Or.inr ⟨y,by simp,h,e.ne',p.step e hs h⟩

/-- A common neighbour of two simultaneously uncovered vertices
is covered by every maximum matching. -/
theorem common [Fintype V] {a b : V}
    (p : Paired G S (matchNum G univ)) (q : Paired G T (matchNum G univ))
    (ha : a ∉ T) (hb : b ∉ T) (ab : a ≠ b) (za : G.Adj z a) (zb : G.Adj z b) :
    z ∈ S := by
  have full {U : Finset V} (h : Paired G U (matchNum G univ)) (hu : z ∉ U)
      {x : V} (zx : G.Adj z x) : x ∈ U := by
    by_contra hx
    have := (h.step zx hu hx).le_match (subset_univ _)
    omega
  by_contra hs
  have ht : z ∈ T := by
    by_contra hz
    exact ha (full q hz za)
  rcases transfer p q hs ht with ⟨w,hw,_,h⟩ | ⟨_,_,_,_,h⟩
  · have hz : z ∉ insert w (T.erase z) := by
      simp [show z ≠ w from fun e => hs (e ▸ hw)]
    have a' := full h hz za
    have b' := full h hz zb
    simp [ha] at a'
    simp [hb] at b'
    exact ab (a'.trans b'.symm)
  · have := h.le_match (subset_univ _)
    omega

theorem ratio {α τ ν d c : ℤ} (third : 3*d ≤ 2*α)
    (previous : 12*d ≤ 9*τ-ν) (score : 6*d ≤ 4*τ+c) (blocks : 4*c ≤ 2*ν-τ) :
    16*d ≤ 11*τ ∧ 65*d ≤ 22*(α+τ) ∧ (c ≤ 3 → 3*d ≤ α+τ) := by
  omega

theorem finite {α τ ν D c : ℤ} (third : 3*D ≤ 2*α)
    (previous : 12*D ≤ 9*τ-ν-3) (score : 6*D ≤ 4*τ+c-2) (blocks : 4*c ≤ 2*ν-τ) :
    16*D ≤ 11*τ ∧ 65*D+10 ≤ 22*(α+τ) ∧ (c ≤ 5 → 3*D ≤ α+τ) := by
  omega

end EdgeLoss.Active
