import BalancedBlocks.Interior
import BalancedBlocks.Ends
import BalancedBlocks.Short

/-! Exact minimum and all minimizers among the factors of {01, 10}*. -/

namespace BalancedBlocks

/-- Compare with every word of the same length in the language. -/
def Minimizes (n : Nat) (w : List Bool) : Prop :=
  InLanguage w ∧ w.length = n ∧
    ∀ v, InLanguage v → v.length = n → theta w ≤ theta v

theorem classification {w : List Bool} (hw : InLanguage w) : Classified w := by
  obtain ⟨_, hf⟩ := hw
  obtain ⟨l, cs, r, rfl, hl, hr⟩ := factor_block_decompose hf
  by_cases hk : 4 ≤ cs.length
  · let u := l ++ word cs ++ r
    have dichotomy : (∃ b, u = alt b u.length) ∨ cs.length + 1 ≤ theta u := by
      rcases interior cs hk with ⟨a, h⟩ | h
      · simpa only [← h] using constantInterior a cs.length hk hl hr
      · exact Or.inr (Nat.le_trans h (theta_mono_factor ⟨l, r, rfl⟩))
    rcases dichotomy with ⟨b, hb⟩ | h
    · have he := (altExact u.length b).2
      rw [← hb] at he
      exact ⟨Nat.le_of_eq he.symm, fun _ => ⟨b, Or.inl hb⟩⟩
    · have hlt : altMinimum u.length < theta u := by
        have hlen : u.length = l.length + 2 * cs.length + r.length := by
          simp only [u, List.length_append, length_word]
        unfold altMinimum
        omega
      exact ⟨Nat.le_of_lt hlt, fun he => False.elim (Nat.ne_of_lt hlt he.symm)⟩
  · exact shortClassification hl hr (by omega)

theorem allFactorsLower {w : List Bool} (hw : InLanguage w) :
    altMinimum w.length ≤ theta w := (classification hw).1

theorem minimum_iff (n : Nat) (w : List Bool) :
    Minimizes n w ↔ InLanguage w ∧ w.length = n ∧ theta w = altMinimum n := by
  constructor
  · rintro ⟨hw, rfl, h⟩
    obtain ⟨ha, he⟩ := altExact w.length false
    exact ⟨hw, rfl, Nat.le_antisymm (he ▸ h _ ha (length_alt _ _)) (allFactorsLower hw)⟩
  · rintro ⟨hw, hl, he⟩
    refine ⟨hw, hl, ?_⟩
    intro v hv hn
    rw [he, ← hn]
    exact allFactorsLower hv

theorem alt_minimizes (n : Nat) (b : Bool) : Minimizes n (alt b n) :=
  (minimum_iff _ _).mpr ⟨(altExact n b).1, length_alt b n, (altExact n b).2⟩

/-- Complete classification, including the extra words at lengths four and five. -/
theorem all_minimizers (n : Nat) (w : List Bool) :
    Minimizes n w ↔ ∃ b, w = alt b n ∨ w ∈ exceptions n b := by
  constructor
  · rw [minimum_iff]
    rintro ⟨hw, rfl, he⟩
    exact (classification hw).2 he
  · rintro ⟨b, rfl | h⟩
    · exact alt_minimizes n b
    · exact (minimum_iff _ _).mpr (exception_spec h)

/-- There are exactly two possibilities from length six onwards. -/
theorem minimizers (n : Nat) (hn : 6 ≤ n) (w : List Bool) :
    Minimizes n w ↔ w = alt false n ∨ w = alt true n := by
  rw [all_minimizers]
  simp [exceptions_nil n (by omega) (by omega), Bool.exists_bool]

theorem alt_ne (n : Nat) (hn : 0 < n) : alt false n ≠ alt true n := by
  cases n with
  | zero => omega
  | succ n => simp [alt]

/-- With the first bit fixed the minimizing word is unique. -/
theorem unique_start (n : Nat) (hn : 6 ≤ n) (b : Bool) (w : List Bool)
    (hw : w.head? = some b) : Minimizes n w ↔ w = alt b n := by
  constructor
  · intro h
    rcases (minimizers n hn w).mp h with rfl | rfl <;>
      cases n <;> simp [alt] at hw <;> rw [← hw]
  · rintro rfl
    exact alt_minimizes n b

private theorem complement_alt (n : Nat) (b : Bool) :
    (alt b n).map Bool.not = alt (!b) n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [alt, ih]

/-- All minimizers at a given length ≥ 6 agree up to exchanging 0 and 1. -/
theorem unique_up_to_complement {n : Nat} (hn : 6 ≤ n) {u v : List Bool}
    (hu : Minimizes n u) (hv : Minimizes n v) : v = u ∨ v = u.map Bool.not := by
  rcases (minimizers n hn u).mp hu with rfl | rfl <;>
    rcases (minimizers n hn v).mp hv with rfl | rfl <;> simp [complement_alt]

/-- A duplicate-free list certifies the number of distinct minimizing words. -/
theorem count_minimizers (n : Nat) :
    ∃ ws : List (List Bool), ws.Nodup ∧ (∀ w, w ∈ ws ↔ Minimizes n w) ∧
      ws.length = if n = 0 then 1 else if n = 4 then 6 else if n = 5 then 10 else 2 := by
  by_cases h0 : n = 0
  · subst n
    refine ⟨[[]], by simp, ?_, rfl⟩
    intro w
    simp [all_minimizers, alt, exceptions]
  let ws := (alt false n :: exceptions n false) ++ (alt true n :: exceptions n true)
  have hall : ∀ w, w ∈ ws ↔ Minimizes n w := by
    intro w
    simp [ws, all_minimizers, Bool.exists_bool, or_assoc]
  refine ⟨ws, ?_, hall, ?_⟩
  · by_cases h4 : n = 4
    · subst n; decide +kernel
    by_cases h5 : n = 5
    · subst n; decide +kernel
    simp [ws, exceptions_nil n h4 h5, alt_ne n (by omega)]
  · by_cases h4 : n = 4
    · subst n; rfl
    by_cases h5 : n = 5
    · subst n; rfl
    simp [ws, exceptions_nil n h4 h5, h0, h4, h5]

/-- The cutoff cannot be lowered, as witnessed by 01001. -/
theorem sharp :
    ∃ w, Minimizes 5 w ∧ w ≠ alt false 5 ∧ w ≠ alt true 5 := by
  refine ⟨[false, true, false, false, true], (all_minimizers _ _).mpr ?_, ?_⟩
  · decide +kernel
  · decide +kernel

/-- Dropping the language condition changes the answer already at length six. -/
theorem outside :
    let w := [false, false, false, true, false, false]
    squareFactors w = [[false, false]] ∧ ¬InLanguage w := by
  intro w
  constructor
  · decide +kernel
  · intro hw
    have h : theta w < altMinimum w.length := by decide +kernel
    exact Nat.not_le_of_gt h (allFactorsLower hw)

end BalancedBlocks
