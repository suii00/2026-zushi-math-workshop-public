module

public import EdgeLoss.StrictThird

@[expose] public section

/-! A root may be moved onto a neighbour if all the latter's other
edges are removed. See MoveToLeaf.md for the connectedness condition. -/

namespace EdgeLoss.MoveToLeaf

open SimpleGraph Finset StrictThird
open scoped Classical

variable {V : Type} [Fintype V] {H G : SimpleGraph V}
  {x e : V} {p q : Finset V} {k m : ℕ}

/-- The ambient graph can add arbitrary edges through the discarded point. -/
theorem restore (sub : H ≤ G) {A : Finset V} (path : Play H A x p q k) :
    Play G univ x p q k := by
  induction path with
  | nil => exact .nil _
  | jump j =>
    obtain ⟨a,b,c,ab,bc,ha,hb,hc,rfl⟩ := j
    exact .jump ⟨a,b,c,sub ab,sub bc,ha,hb,hc,rfl⟩ (subset_univ _)
  | fill h => exact .fill h (mem_univ _)
  | clear h => exact .clear h
  | pair a h hy => exact .pair (sub a) h hy
  | slide a h hy => exact .slide (sub a) h hy (mem_univ _)
  | append _ _ u v => exact u.append v

/-- After the first move, forget the leaf. Its pair-removals become
clears of the former root and its slides become fills. -/
theorem forget (leaf : ∀ a, H.Adj e a → a = x)
    (path : Play H univ e p q k) :
    ∃ i ≤ k, Play H (univ.erase e) x (p.erase e) (q.erase e) i := by
  induction path with
  | nil => exact ⟨0,le_rfl,.nil _⟩
  | jump j => exact ⟨1,le_rfl,project_jump leaf j⟩
  | fill h =>
    rw [erase_insert h,erase_eq_of_notMem h]
    exact ⟨0,le_rfl,.nil _⟩
  | clear h =>
    rw [erase_idem]
    exact ⟨0,Nat.zero_le _,.nil _⟩
  | @pair p y a h hy =>
    have ey := a.ne'
    have eq := leaf _ a
    subst y
    rw [show ((p.erase e).erase x).erase e = (p.erase e).erase x by
      exact erase_eq_of_notMem (by simp)]
    exact ⟨1,le_rfl,.clear (by simp [ey,hy])⟩
  | @slide p y a h hy =>
    have ey := a.ne'
    have eq := leaf _ a
    subst y
    rw [show (insert x (p.erase e)).erase e = insert x (p.erase e) by
      exact erase_eq_of_notMem (by simp [Ne.symm ey])]
    exact ⟨0,Nat.zero_le _,.fill (by simp [hy]) (by simp [ey])⟩
  | append _ _ u v =>
    obtain ⟨i,hi,pi⟩ := u
    obtain ⟨j,hj,pj⟩ := v
    exact ⟨i+j,Nat.add_le_add hi hj,pi.append pj⟩

/-- From the full board the only possible first actions are a clear
or a pair-removal at the leaf. Both can be copied for one unit. -/
private theorem start (leaf : ∀ a, H.Adj e a → a = x) (adj : H.Adj x e)
    (path : Play H univ e p q k) (full : p = univ) :
    (q = univ ∧ k = 0) ∨
    (∃ i ≤ k, Play H univ x univ (q.erase e) i) := by
  induction path with
  | nil => exact .inl ⟨full,rfl⟩
  | jump j =>
    obtain ⟨a,b,c,_,_,_,_,hc,_⟩ := j
    simp [full] at hc
  | fill h => simp [full] at h
  | clear h =>
    subst_vars
    right
    have u := Play.pair (A := univ) adj (mem_univ _) (mem_univ _)
    have v := Play.fill (G := H) (x := x) (A := univ)
      (p := ((univ.erase x).erase e)) (by simp) (mem_univ _)
    refine ⟨1,le_rfl,?_⟩
    rw [show (univ.erase e).erase e = insert x ((univ.erase x).erase e) by
      ext a
      simp only [mem_insert,mem_erase,mem_univ]
      have := adj.ne
      grind]
    exact u.append v
  | @pair p y a h hy =>
    have eq := leaf _ a
    subst y p
    right
    rw [show ((univ.erase e).erase x).erase e = (univ.erase x).erase e by
      ext z
      simp only [mem_erase]
      grind]
    exact ⟨1,le_rfl,.pair adj (mem_univ _) (mem_univ _)⟩
  | slide _ _ h => simp [full] at h
  | append _ b u v =>
    rcases u full with ⟨rfl,rfl⟩ | ⟨i,hi,pi⟩
    · simpa using v rfl
    right
    obtain ⟨j,hj,pj⟩ := forget leaf b
    exact ⟨i+j,Nat.add_le_add hi hj,pi.append (restore le_rfl pj)⟩

/-- Removing edges only at e to make it a leaf and moving the root from
x to e can only increase the minimum paid cost. -/
theorem compare (sub : H ≤ G) (he : ∀ a b, a ≠ e → b ≠ e → G.Adj a b → H.Adj a b)
    (leaf : ∀ a, H.Adj e a → a = x) (adj : H.Adj x e)
    (minimal : Minimal G univ x m)
    (path : Play H univ e univ q k) (endgame : Stable H q) :
    m ≤ k := by
  rcases start leaf adj path rfl with ⟨rfl,_⟩ | ⟨i,hi,pi⟩
  · exact (endgame x (mem_univ _) e (mem_univ _) adj).elim
  refine le_trans (minimal _ _ (restore sub pi) ?_) hi
  intro a ha b hb ab
  exact endgame a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
    (he _ _ (mem_erase.mp ha).1 (mem_erase.mp hb).1 ab)

end EdgeLoss.MoveToLeaf
