import SmallEven
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.IntervalCases

namespace EvenBlocks

/-- Standard mex specification. -/
def IsMex (xs : List Nat) (v : Nat) : Prop := v ∉ xs ∧ ∀ k < v, k ∈ xs

theorem mex4_spec (xs : List Nat) (short : xs.length ≤ 4) : IsMex xs (mex4 xs) := by
  have cap (n : Nat) (h : ∀ k < n, k ∈ xs) : n ≤ xs.length := by
    have inc : Finset.range n ⊆ xs.toFinset := fun k hk =>
      List.mem_toFinset.mpr (h k (Finset.mem_range.mp hk))
    simpa using (Finset.card_le_card inc).trans (List.toFinset_card_le xs)
  by_cases a : 0 ∈ xs
  · by_cases b : 1 ∈ xs
    · by_cases c : 2 ∈ xs
      · by_cases d : 3 ∈ xs
        · have low : ∀ k < 4, k ∈ xs := by intro k hk; interval_cases k <;> assumption
          have last : 4 ∉ xs := by
            intro h
            have := cap 5 (by intro k hk; interval_cases k <;> assumption)
            omega
          simpa [mex4, a,b,c,d] using (show IsMex xs 4 from ⟨last,low⟩)
        · simp [mex4, a,b,c,d,IsMex]
          intro k hk; interval_cases k <;> assumption
      · simp [mex4, a,b,c,IsMex]
        intro k hk; interval_cases k <;> assumption
    · simp [mex4, a,b,IsMex]
  · simp [mex4, a,IsMex]

def cutoff (n : Nat) : Nat := if n=1 then 4 else if n=2 then 19 else 6*n+4
def G (n : Nat) := if n≤2 then Small.plain n else atHeap n ordinary
def H (n : Nat) := if n≤2 then Small.smallPassed n else atHeap n passed
def E (n : Nat) := if n≤2 then Small.bonus n else atHeap n extra

structure Laws (n y : Nat) : Prop where
  ordinaryGame : mex4 (legalBack (2*n) y (G n)) = G n y
  ordinaryForward : mex4 (legalForward (2*n) y (G n)) = G n y
  blockedGame : mex4 ((if y=0 then [] else [G n y]) ++ legalBack (2*n) y (H n)) = H n y
  extraGame : mex4 (G n y :: legalBack (2*n) y (E n)) = E n y
  blockedTail : cutoff n < y → mex4 (legalBack (2*n) y (H n)) = H n y ∧
    mex4 (legalForward (2*n) y (H n)) = H n y
  extraTail : cutoff n ≤ y → mex4 (legalBack (2*n) y (E n)) = E n y ∧
    mex4 (legalForward (2*n) y (E n)) = E n y

theorem normalized (n y : Nat) (hn : 0<n) : Laws n y := by
  by_cases sm : n≤2
  · have small : n=1 ∨ n=2 := by omega
    have law := small.elim (fun h => h ▸ Small.all1 y) (fun h => h ▸ Small.all2 y)
    have eq : (if n=1 then 4 else 19) = cutoff n := by rcases small with h|h <;> simp [h,cutoff]
    unfold Small.check at law
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, eq] at law
    obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := law
    constructor <;> simp only [G,H,E,ite_eq_left sm]
    · exact a
    · exact b
    · exact c
    · exact d
    · intro hy; exact e.resolve_left (by omega)
    · intro hy; exact f.resolve_left (by omega)
  · have big : 3≤n := by omega
    obtain ⟨a,b,c,d,e,f⟩ := heap_laws n y big
    have eq : cutoff n=6*n+4 := by simp [cutoff,show n≠1 by omega,show n≠2 by omega]
    constructor <;> simp only [G,H,E,ite_eq_right sm,eq]
    · exact a
    · exact b
    · exact c
    · exact d
    · intro hy; exact e (by omega)
    · intro hy; exact f (by omega)

private theorem back_length (L y : Nat) (f : Nat → Nat) : (legalBack L y f).length ≤ 3 := by
  unfold legalBack
  split <;> split <;> split <;> simp

theorem normalized_failure (n : Nat) (hn : 0<n) :
    mex4 (legalBack (2*n) (cutoff n) (H n)) ≠ H n (cutoff n) := by
  by_cases sm : n≤2
  · rcases (show n=1 ∨ n=2 by omega) with h|h
    · subst n; exact Small.lastFailures.1
    · subst n; exact Small.lastFailures.2
  · have eq : cutoff n=6*n+4 := by simp [cutoff,show n≠1 by omega,show n≠2 by omega]
    have value : H n (cutoff n)=4 := by simp [H,sm,eq,last_four n (by omega)]
    intro same
    let xs := legalBack (2*n) (cutoff n) (H n)
    have short : xs.length ≤ 3 := back_length ..
    have mex := mex4_spec xs (by omega)
    change IsMex xs (mex4 (legalBack (2*n) (cutoff n) (H n))) at mex
    rw [same,value] at mex
    have inc : Finset.range 4 ⊆ xs.toFinset := fun k hk =>
      List.mem_toFinset.mpr (mex.2 k (Finset.mem_range.mp hk))
    have card := (Finset.card_le_card inc).trans (List.toFinset_card_le xs)
    simp only [Finset.card_range] at card
    omega

#print axioms mex4_spec
#print axioms normalized
#print axioms normalized_failure
end EvenBlocks
