import GaleLowerBound

namespace Gale.Boundary

private theorem wins_from_target {x y : Pos} (active : ¬Terminal x)
    (h : RawDecrease x y) (hy : Losing y) : ¬ Losing x := by
  intro hx
  exact (((Losing_unfold x).1 hx).resolve_left active) y (mass_lt_of_raw h) ⟨active,h⟩ hy

private theorem terminal_target {x y : Pos} (active : ¬Terminal x)
    (h : RawDecrease x y) (hy : Terminal y) : ¬ Losing x :=
  wins_from_target active h ((Losing_unfold _).2 (Or.inl hy))

private theorem two_first (a b : Nat) : ¬ Losing ⟨0,a+1,b+1,0⟩ := by
  apply terminal_target (y:=⟨0,0,b+1,0⟩) (by simp [Terminal,piles])
  · exact Or.inr (Or.inl ⟨0,by simp,rfl⟩)
  · simp [Terminal,piles]

private theorem two_middle (a b : Nat) : ¬ Losing ⟨a+1,0,b+1,0⟩ := by
  apply terminal_target (y:=⟨0,0,b+1,0⟩) (by simp [Terminal,piles])
  · exact Or.inl ⟨0,by simp,rfl⟩
  · simp [Terminal,piles]

private theorem two_last (a b : Nat) : ¬ Losing ⟨a+1,b+1,0,0⟩ := by
  apply terminal_target (y:=⟨0,b+1,0,0⟩) (by simp [Terminal,piles])
  · exact Or.inl ⟨0,by simp,rfl⟩
  · simp [Terminal,piles]

/-- On the face with one empty pile and three positive piles, subtract one before XOR. -/
theorem three_positive (a b c : Nat) : Losing ⟨a+1,b+1,c+1,0⟩ ↔ c = a ^^^ b := by
  have active : ¬ Terminal ⟨a+1,b+1,c+1,0⟩ := by simp [Terminal,piles]
  constructor
  · intro h
    rcases lt_trichotomy c (a ^^^ b) with hlt | heq | hgt
    · rcases Nat.lt_xor_cases hlt with hleft | hright
      · have ht := (three_positive (c ^^^ b) b c).2 (by simp)
        exact False.elim (wins_from_target active (Or.inl ⟨(c ^^^ b)+1,Nat.succ_lt_succ hleft,rfl⟩) ht h)
      · have ht := (three_positive a (c ^^^ a) c).2 (by simp [Nat.xor_comm c a])
        exact False.elim (wins_from_target active (Or.inr (Or.inl ⟨(c ^^^ a)+1,Nat.succ_lt_succ hright,rfl⟩)) ht h)
    · exact heq
    · have ht := (three_positive a b (a ^^^ b)).2 rfl
      exact False.elim (wins_from_target active (Or.inr (Or.inr (Or.inl ⟨(a ^^^ b)+1,Nat.succ_lt_succ hgt,rfl⟩))) ht h)
  · intro heq
    apply (Losing_unfold _).2 (Or.inr ?_)
    intro y _ hm hp
    rcases hm.2 with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
    · dsimp at hv
      cases v with
      | zero => exact two_first b c hp
      | succ v =>
        have hc := (three_positive v b c).1 hp
        have eq := congrArg (fun k => k ^^^ b) (hc.symm.trans heq)
        simp at eq
        omega
    · dsimp at hv
      cases v with
      | zero => exact two_middle a c hp
      | succ v =>
        have hc := (three_positive a v c).1 hp
        have eq := congrArg (fun k => a ^^^ k) (hc.symm.trans heq)
        simp at eq
        omega
    · dsimp at hv
      cases v with
      | zero => exact two_last a b hp
      | succ v => have hc := (three_positive a b v).1 hp; omega
    · exact Nat.not_lt_zero _ hv
termination_by a+b+c
decreasing_by all_goals simp_all

#print axioms three_positive
end Gale.Boundary
