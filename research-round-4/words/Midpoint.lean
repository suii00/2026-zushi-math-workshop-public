import Std

namespace SevenRuns

/-- The literal word is the concatenation of two anagrammatic halves. -/
def IsAbelianSquare (w : List Bool) : Prop :=
  ∃ x y : List Bool, w = x ++ y ∧ x.Perm y

/-- Place a cut t letters into a run of c copies of p. The other color has
equal counts, and the counts of p give a single linear equation. -/
theorem split_run_iff (L R : List Bool) (p : Bool) (c t : Nat) (ht : t ≤ c) :
    (L ++ List.replicate t p).Perm (List.replicate (c-t) p ++ R) ↔
    L.count (!p) = R.count (!p) ∧ L.count p + 2*t = c + R.count p := by
  rw [List.perm_iff_count]
  cases p <;> simp only [Bool.not_true, Bool.not_false]
  all_goals
    constructor
    · intro h
      have hf := h false
      have htr := h true
      simp [List.count_replicate] at hf htr
      omega
    · rintro ⟨h₁,h₂⟩ q
      cases q <;> simp [List.count_replicate] <;> omega

theorem factor_is_square (L R : List Bool) (p : Bool) (c t : Nat) (ht : t ≤ c)
    (ho : L.count (!p) = R.count (!p)) (hp : L.count p + 2*t = c + R.count p) :
    IsAbelianSquare (L ++ List.replicate c p ++ R) := by
  refine ⟨L ++ List.replicate t p, List.replicate (c-t) p ++ R, ?_,
    (split_run_iff L R p c t ht).mpr ⟨ho,hp⟩⟩
  have h : t+(c-t)=c := by omega
  simp only [← List.append_assoc]
  rw [List.append_assoc L (List.replicate t p), List.replicate_append_replicate, h]

/-- Every partition into two anagrammatic halves has the same cut. -/
theorem unique_cut (w x y x' y' : List Bool)
    (h : w=x++y) (h' : w=x'++y') (hp : x.Perm y) (hp' : x'.Perm y') :
    x.length=x'.length := by
  have h₁ := congrArg List.length h
  have h₂ := congrArg List.length h'
  simp only [List.length_append] at h₁ h₂
  have h₃ := hp.length_eq
  have h₄ := hp'.length_eq
  omega

#print axioms split_run_iff
#print axioms factor_is_square
#print axioms unique_cut
end SevenRuns
