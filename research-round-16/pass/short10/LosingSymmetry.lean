import PassGame

namespace PassNim

theorem losing_swap12 (p : Bool) (a b c : Nat) :
    Losing p a b c ↔ Losing p b a c := by
  rw [Losing.eq_def p a b c, Losing.eq_def p b a c]
  constructor
  · rintro ⟨first, second, third, pass⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun i bound lose => second i bound ((losing_swap12 p a i c).2 lose)
    · exact fun j bound lose => first j bound ((losing_swap12 p j b c).2 lose)
    · exact fun k bound lose => third k bound ((losing_swap12 p a b k).2 lose)
    · intro allowed nonzero lose
      exact pass allowed (by omega) ((losing_swap12 false a b c).2 lose)
  · rintro ⟨first, second, third, pass⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun i bound lose => second i bound ((losing_swap12 p i b c).1 lose)
    · exact fun j bound lose => first j bound ((losing_swap12 p a j c).1 lose)
    · exact fun k bound lose => third k bound ((losing_swap12 p a b k).1 lose)
    · intro allowed nonzero lose
      exact pass allowed (by omega) ((losing_swap12 false a b c).1 lose)
termination_by 2*(a+b+c)+p.toNat
decreasing_by all_goals cases p <;> simp_all [Bool.toNat] <;> omega

theorem losing_swap23 (p : Bool) (a b c : Nat) :
    Losing p a b c ↔ Losing p a c b := by
  rw [Losing.eq_def p a b c, Losing.eq_def p a c b]
  constructor
  · rintro ⟨first, second, third, pass⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun i bound lose => first i bound ((losing_swap23 p i b c).2 lose)
    · exact fun j bound lose => third j bound ((losing_swap23 p a b j).2 lose)
    · exact fun k bound lose => second k bound ((losing_swap23 p a k c).2 lose)
    · intro allowed nonzero lose
      exact pass allowed (by omega) ((losing_swap23 false a b c).2 lose)
  · rintro ⟨first, second, third, pass⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun i bound lose => first i bound ((losing_swap23 p i b c).1 lose)
    · exact fun j bound lose => third j bound ((losing_swap23 p a j c).1 lose)
    · exact fun k bound lose => second k bound ((losing_swap23 p a b k).1 lose)
    · intro allowed nonzero lose
      exact pass allowed (by omega) ((losing_swap23 false a b c).1 lose)
termination_by 2*(a+b+c)+p.toNat
decreasing_by all_goals cases p <;> simp_all [Bool.toNat] <;> omega

theorem losing_cycle (p : Bool) (a b c : Nat) :
    Losing p a b c ↔ Losing p b c a :=
  (losing_swap12 p a b c).trans (losing_swap23 p b a c)

#print axioms losing_cycle
end PassNim
