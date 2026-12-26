import SolitaireGain.Game

namespace EdgeLoss.TargetRepair
open SimpleGraph Finset Relation
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {Z P : Finset (Fin n)}

/-- Each occupied vertex has an empty neighbour. -/
def OpenAt (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) : Prop :=
  ∀ x ∈ P, ∃ y, G.Adj x y ∧ y ∉ P

/-- An occupied edge always touches the set Z. -/
def Hit (G : SimpleGraph (Fin n)) (P Z : Finset (Fin n)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, G.Adj x y → x ∈ Z ∨ y ∈ Z

private theorem step (op : OpenAt G P) (hit : Hit G P Z)
    {x u : Fin n} (xp : x ∈ P) (up : u ∈ P) (xu : G.Adj x u) :
    ∃ R, ReflTransGen (Jump G) P R ∧ OpenAt G R ∧ Hit G R (Z.erase x) ∧
      P.card ≤ R.card + 2 := by
  obtain ⟨t,ut,te⟩ := op u up
  let R := insert t ((P.erase x).erase u)
  have j : Jump G P R := jump_fin.mpr ⟨x,u,t,xu,ut,xp,up,te,rfl⟩
  have ne := xu.ne
  have tu := ut.ne
  have cx := card_erase_add_one xp
  have cu := card_erase_add_one (show u ∈ P.erase x from mem_erase.mpr ⟨ne.symm,up⟩)
  by_cases h : ∃ v ∈ (P.erase x).erase u, G.Adj v t
  · obtain ⟨v,hv,vt⟩ := h
    obtain ⟨vu,hv'⟩ := mem_erase.mp hv
    have vx := (mem_erase.mp hv').1
    have cv := card_erase_add_one hv'
    have j' : Jump G R ((P.erase x).erase v) := by
      refine jump_fin.mpr ⟨v,t,u,vt,ut.symm,mem_insert_of_mem hv,mem_insert_self _ _,?_,?_⟩
      · simp [R,tu]
      · ext a
        simp only [R,mem_insert,mem_erase]
        grind
    refine ⟨_,(ReflTransGen.single j).tail j',?_,?_,by omega⟩
    · intro a ha
      have sub := (erase_subset v (P.erase x)).trans (erase_subset x P)
      obtain ⟨b,ab,hb⟩ := op a (sub ha)
      exact ⟨b,ab,fun h => hb (sub h)⟩
    · intro a ha b hb ab
      simp only [mem_erase] at ha hb ⊢
      have := hit a ha.2.2 b hb.2.2 ab
      grind
  · have ct : R.card = ((P.erase x).erase u).card + 1 := by
      apply card_insert_of_notMem
      simp [te]
    refine ⟨_,ReflTransGen.single j,?_,?_,by omega⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha'
      · exact ⟨u,ut.symm,by simp [R,tu]⟩
      · obtain ⟨b,ab,hb⟩ := op a (mem_erase.mp (mem_erase.mp ha').2).2
        have bt : b ≠ t := by rintro rfl; exact h ⟨a,ha',ab⟩
        exact ⟨b,ab,by simp [R,bt,hb]⟩
    · intro a ha b hb ab
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact (ab.ne rfl).elim
      · exact (h ⟨b,hb',ab.symm⟩).elim
      · exact (h ⟨a,ha',ab⟩).elim
      · simp only [mem_erase] at ha' hb' ⊢
        have := hit a ha'.2.2 b hb'.2.2 ab
        grind

theorem repair (op : OpenAt G P) (hit : Hit G P Z) :
    ∃ Q, ReflTransGen (Jump G) P Q ∧ (¬ ∃ R, Jump G Q R) ∧ P.card ≤ Q.card + 2*Z.card := by
  induction e : Z.card using Nat.strong_induction_on generalizing P Z with
  | h k ih =>
    by_cases h : ∃ x ∈ P, ∃ u ∈ P, G.Adj x u
    case neg =>
      exact ⟨P,.refl,no_jump (fun x hx u hu _ xu => h ⟨x,hx,u,hu,xu⟩),by omega⟩
    have hh : ∃ x ∈ Z, x ∈ P ∧ ∃ u ∈ P, G.Adj x u := by
      obtain ⟨a,ha,b,hb,ab⟩ := h
      exact (hit a ha b hb ab).elim (fun t => ⟨a,t,ha,b,hb,ab⟩) (fun t => ⟨b,t,hb,a,ha,ab.symm⟩)
    obtain ⟨x,hz,hx,u,hu,xu⟩ := hh
    obtain ⟨R,p,op',hit',c⟩ := step op hit hx hu xu
    have := card_erase_add_one hz
    obtain ⟨Q,q,stop,bound⟩ := ih _ (show (Z.erase x).card < k by omega) op' hit' rfl
    exact ⟨Q,p.trans q,stop,by omega⟩

end EdgeLoss.TargetRepair
