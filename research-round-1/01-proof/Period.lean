import Game

namespace CircularNim
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Uniform bound used only to discard earlier right endpoints while shifting a move. -/
private theorem bounds_check : allBelow (fun s => allBelow (fun i => allBelow (fun k =>
    decide (raw s i k ≤ k+32 ∧ k ≤ raw s i k + 32)) 576) 25) 2 = true := by
  decide +kernel

theorem band {s i : Nat} (hs : s < 2) (hi : i < 25) (c : Nat) :
    value s i c ≤ c+32 ∧ c ≤ value s i c + 32 := by
  have checked := allBelow_spec.mp (allBelow_spec.mp (allBelow_spec.mp bounds_check
    s hs) i hi) (base c) (base_lt c)
  simp only [decide_eq_true_eq] at checked
  have := base_le c
  unfold value
  omega

/-- The move to a zero-center position of right height i XOR v realizes every
small value v, independently of the original center and the large right height. -/
private theorem low_check : allBelow (fun i => allBelow (fun v =>
    decide ((i ^^^ v) < 672 ∧ value 0 i (i ^^^ v) = v)) 672) 25 = true := by
  decide +kernel

theorem low_reachable {s i c v : Nat} (hs : s < 2) (hi : i < 25)
    (hc : 672 ≤ c) (hv : v < 672) : Reach value s i c v := by
  obtain ⟨hk,he⟩ := of_decide_eq_true (allBelow_spec.mp
    (allBelow_spec.mp low_check i hi) v hv)
  by_cases h : s = 0
  · subst s
    exact Or.inr (Or.inl ⟨i ^^^ v, by omega, he⟩)
  · exact Or.inr (Or.inr ⟨by omega, Or.inr ⟨i ^^^ v, by omega, he⟩⟩)

/-- Right-end moves to large values necessarily begin in the periodic part.
This works equally for a strict or a weak right-end inequality. -/
private theorem right_lift {u i k v : Nat} (hu : u < 2) (hi : i < 25)
    (hv : 576 ≤ v) (he : value u i k = v) : value u i (k+96) = v+96 := by
  have := band hu hi k
  rw [value_shift _ _ _ (by omega), he]

private theorem right_lower {u i k v : Nat} (hu : u < 2) (hi : i < 25)
    (hv : 576 ≤ v) (he : value u i k = v+96) :
    96 ≤ k ∧ value u i (k-96) = v := by
  have := band hu hi k
  have hk : 480 ≤ k-96 := by omega
  have he' := value_shift u i (k-96) hk
  have e : k-96+96 = k := by omega
  rw [e, he] at he'
  omega

theorem reach_shift {s i c v : Nat} (hs : s < 2) (hi : i < 25)
    (hc : 672 ≤ c) (hv : 576 ≤ v) :
    Reach value s i c v ↔ Reach value s i (c+96) (v+96) := by
  constructor
  · rintro (⟨j,hj,he⟩ | ⟨k,hk,he⟩ | ⟨h,⟨j,hj,he⟩ | ⟨k,hk,he⟩⟩)
    · exact Or.inl ⟨j,hj,by rw [value_shift _ _ _ (by omega),he]⟩
    · exact Or.inr (Or.inl ⟨k+96,by omega,right_lift hs hi hv he⟩)
    · exact Or.inr (Or.inr ⟨h,Or.inl ⟨j,hj,by rw [value_shift _ _ _ (by omega),he]⟩⟩)
    · exact Or.inr (Or.inr ⟨h,Or.inr ⟨k+96,by omega,right_lift (by decide) hi hv he⟩⟩)
  · rintro (⟨j,hj,he⟩ | ⟨k,hk,he⟩ | ⟨h,⟨j,hj,he⟩ | ⟨k,hk,he⟩⟩)
    · rw [value_shift _ _ _ (by omega)] at he
      exact Or.inl ⟨j,hj,by omega⟩
    · obtain ⟨_, e⟩ := right_lower hs hi hv he
      exact Or.inr (Or.inl ⟨k-96,by omega,e⟩)
    · rw [value_shift _ _ _ (by omega)] at he
      exact Or.inr (Or.inr ⟨h,Or.inl ⟨j,hj,by omega⟩⟩)
    · obtain ⟨_, e⟩ := right_lower (by decide) hi hv he
      exact Or.inr (Or.inr ⟨h,Or.inr ⟨k-96,by omega,e⟩⟩)

theorem mex_shift {s i c : Nat} (hs : s < 2) (hi : i < 25) (hc : 672 ≤ c)
    (old : MexAt value s i c) : MexAt value s i (c+96) := by
  have hsg := value_shift s i c (by omega)
  have hb := band hs hi c
  obtain ⟨miss,covers⟩ := old
  refine ⟨?_, ?_⟩
  · rw [hsg]
    exact fun new => miss ((reach_shift hs hi hc (by omega)).mpr new)
  · intro v hv
    by_cases small : v < 672
    · exact low_reachable hs hi (by omega) small
    · have eq : v = (v-96)+96 := by omega
      rw [eq]
      exact (reach_shift hs hi hc (by omega)).mp (covers (v-96) (by omega))

end CircularNim
