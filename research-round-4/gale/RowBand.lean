import RowExistence

namespace Gale.SparseCompletion

private def flip (x : Pos) : Pos := ⟨x.a,x.b,x.d,x.c⟩
private theorem flip_flip (x : Pos) : flip (flip x) = x := by cases x; rfl
private theorem mass_flip (x : Pos) : mass (flip x) = mass x := by simp [mass,flip]; omega
private theorem term_flip (x : Pos) : Terminal (flip x) ↔ Terminal x := by
  cases x with | mk a b c d =>
    simp only [Terminal,piles,flip,List.countP_cons,List.countP_nil]
    split_ifs <;> decide

private theorem move_flip {x y : Pos} (h : Move x y) : Move (flip x) (flip y) := by
  refine ⟨fun ht => h.1 ((term_flip _).1 ht),?_⟩
  rcases h.2 with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
  · exact Or.inl ⟨v,hv,rfl⟩
  · exact Or.inr (Or.inl ⟨v,hv,rfl⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨v,hv,rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨v,hv,rfl⟩))

private theorem lose_flip (x : Pos) (hx : Losing x) : Losing (flip x) := by
  apply (Losing_unfold _).2
  rcases (Losing_unfold _).1 hx with ht | hh
  · exact Or.inl ((term_flip _).2 ht)
  · right
    intro y hy hm hl
    have back : Move x (flip y) := by simpa only [flip_flip] using move_flip hm
    exact hh (flip y) (mass_lt_of_move back) back (lose_flip y hl)
termination_by mass x
decreasing_by simpa only [mass_flip] using hy

/-- A symmetric, finite window for the losing height in every infinite row. -/
theorem exists_completion_in_band (a b c : Nat) (ha : 0<a) (hb : 0<b) :
    ∃ m, m ≤ c + (a+b) ∧ c ≤ m + (a+b) ∧ (∀ d, Losing ⟨a,b,c,d⟩ ↔ d=m) ∧
      (∀ d, Losing ⟨a,b,m,d⟩ ↔ d=c) := by
  obtain ⟨m,hbound,hrow⟩ := exists_bounded_completion a b c ha hb
  obtain ⟨n,hn,hinv⟩ := exists_bounded_completion a b m ha hb
  have hp := lose_flip _ ((hrow m).2 rfl)
  have hc : c=n := (hinv c).1 hp
  refine ⟨m,by omega,by omega,hrow,?_⟩
  simpa only [hc] using hinv

#print axioms exists_completion_in_band
end Gale.SparseCompletion
