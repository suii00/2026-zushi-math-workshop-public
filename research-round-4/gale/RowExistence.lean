import SparseCompletion

namespace Gale.SparseCompletion

private theorem cannot_both {a b c low high : Nat} (hne : 0 < a+b+c) (hlt : low < high)
    (hl : Losing ⟨a,b,c,low⟩) (hh : Losing ⟨a,b,c,high⟩) : False := by
  have hhigh : 0 < high := by omega
  have active : ¬ Terminal ⟨a,b,c,high⟩ := by
    cases a <;> cases b <;> cases c <;> simp_all [Terminal, piles]
  have mv : Move ⟨a,b,c,high⟩ ⟨a,b,c,low⟩ := ⟨active, Or.inr (Or.inr (Or.inr ⟨low,hlt,rfl⟩))⟩
  exact (((Losing_unfold _).1 hh).resolve_left active) _ (mass_lt_of_move mv) mv hl

private noncomputable def pick (a b c : Nat) : Nat := by
  classical
  exact if h : ∃ d, Losing ⟨a,b,c,d⟩ then h.choose else 0

private theorem picked {a b c d : Nat} (hn : 0 < a+b+c) (hd : Losing ⟨a,b,c,d⟩) :
    pick a b c = d := by
  classical
  have ex : ∃ z, Losing ⟨a,b,c,z⟩ := ⟨d,hd⟩
  have hp : Losing ⟨a,b,c,pick a b c⟩ := by simpa [pick,ex] using ex.choose_spec
  rcases lt_trichotomy (pick a b c) d with h | h | h
  · exact (cannot_both hn h hp hd).elim
  · exact h
  · exact (cannot_both hn h hd hp).elim

private noncomputable def candidates (a b c : Nat) : List Nat :=
  (List.range a).map (fun x => pick x b c) ++ (List.range b).map (fun y => pick a y c) ++
    (List.range c).map (fun z => pick a b z)

private theorem forbidden_mem {a b c d : Nat} (ha : 0<a) (hb : 0<b) (hd : forbidden a b c d) :
    d ∈ candidates a b c := by
  obtain ⟨q,hq,hlose⟩ := hd
  simp only [lateralMoves,List.mem_append,List.mem_map,List.mem_range] at hq
  simp only [candidates,List.mem_append,List.mem_map,List.mem_range]
  rcases hq with (⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩) | ⟨z,hz,rfl⟩
  · exact Or.inl (Or.inl ⟨x,hx,picked (by omega) hlose⟩)
  · exact Or.inl (Or.inr ⟨y,hy,picked (by omega) hlose⟩)
  · exact Or.inr ⟨z,hz,picked (by omega) hlose⟩

/-- Every positive pair of fixed first heaps, with arbitrary third heap, has exactly
one losing fourth height. The height never exceeds the sum of the three fixed heaps. -/
theorem exists_bounded_completion (a b c : Nat) (ha : 0 < a) (hb : 0 < b) :
    ∃ m ≤ a+b+c, ∀ d, Losing ⟨a,b,c,d⟩ ↔ d=m := by
  classical
  have ex : ∃ n ≤ a+b+c, ¬forbidden a b c n := by
    by_contra! hall
    have cover : Finset.range (a+b+c+1) ⊆ (candidates a b c).toFinset := by
      intro n hn
      exact List.mem_toFinset.mpr (forbidden_mem ha hb (hall n (by simpa using Finset.mem_range.mp hn)))
    have h1 := Finset.card_le_card cover
    have h2 := List.toFinset_card_le (candidates a b c)
    simp only [Finset.card_range] at h1
    have lengthEq : (candidates a b c).length = a+b+c := by
      simp only [candidates, List.length_append, List.length_map, List.length_range]
    rw [lengthEq] at h2
    omega
  obtain ⟨n,hn,hfree⟩ := ex
  have someFree : ∃ t, ¬forbidden a b c t := ⟨n,hfree⟩
  refine ⟨Nat.find someFree, le_trans (Nat.find_min' someFree hfree) hn, ?_⟩
  apply losing_iff_mex ha hb (Nat.find_spec someFree)
  intro k hk
  exact not_not.mp (Nat.find_min someFree hk)

#print axioms exists_bounded_completion
end Gale.SparseCompletion
