import Table

namespace CircularNim

/-- Stone counts are ordered as (center, left, right). An edge lets the mover
decrease a single endpoint, or remove the central stone and optionally decrease
one endpoint. The center has zero or one stone throughout this subgame. -/
def Reach (f : Nat → Nat → Nat → Nat) (s i c v : Nat) : Prop :=
  (∃ j < i, f s j c = v) ∨ (∃ k < c, f s i k = v) ∨
    (s = 1 ∧ ((∃ j ≤ i, f 0 j c = v) ∨ (∃ k ≤ c, f 0 i k = v)))

def MexAt (f : Nat → Nat → Nat → Nat) (s i c : Nat) : Prop :=
  ¬Reach f s i c (f s i c) ∧ ∀ v < f s i c, Reach f s i c v

/-- These are precisely the Sprague–Grundy equations on the downward-closed
subgame with center at most one and left endpoint at most 24. -/
def IsGrundy (f : Nat → Nat → Nat → Nat) : Prop :=
  ∀ s < 2, ∀ i < 25, ∀ c, MexAt f s i c

def raw (s i c : Nat) : Nat :=
  if s = 0 then i ^^^ c else (packed i >>> (10*c)) % 1024

def base (c : Nat) : Nat := if c < 480 then c else 480 + (c-480)%96

def value (s i c : Nat) : Nat := raw s i (base c) + (c - base c)

theorem base_le (c : Nat) : base c ≤ c := by
  unfold base
  split <;> omega

theorem base_lt (c : Nat) : base c < 576 := by
  unfold base
  split <;> omega

theorem value_shift (s i c : Nat) (hc : 480 ≤ c) :
    value s i (c+96) = value s i c + 96 := by
  have h : base (c+96) = base c := by
    unfold base
    split <;> split <;> omega
  unfold value
  rw [h]
  have := base_le c
  omega

/-- Compare two mex functions by induction on total stones. -/
theorem grundy_unique {f g} (hf : IsGrundy f) (hg : IsGrundy g)
    (s i c : Nat) (hs : s < 2) (hi : i < 25) : f s i c = g s i c := by
  generalize hn : s+i+c = n
  induction n using Nat.strongRecOn generalizing s i c with
  | ind n ih =>
    have opt : ∀ v, Reach f s i c v ↔ Reach g s i c v := by
      have left : ∀ j < i, f s j c = g s j c := fun j hj =>
        ih (s+j+c) (by omega) s j c hs (by omega) rfl
      have right : ∀ k < c, f s i k = g s i k := fun k hk =>
        ih (s+i+k) (by omega) s i k hs hi rfl
      unfold Reach
      intro v
      by_cases h : s = 1
      · have zeroLeft : ∀ j ≤ i, f 0 j c = g 0 j c := fun j hj =>
          ih (0+j+c) (by omega) 0 j c (by omega) (by omega) rfl
        have zeroRight : ∀ k ≤ c, f 0 i k = g 0 i k := fun k hk =>
          ih (0+i+k) (by omega) 0 i k (by omega) hi rfl
        grind
      · grind
    obtain ⟨fmiss,fcovers⟩ := hf s hs i hi c
    obtain ⟨gmiss,gcovers⟩ := hg s hs i hi c
    by_cases h : f s i c < g s i c
    · exact False.elim (fmiss ((opt _).mpr (gcovers _ h)))
    · by_cases k : g s i c < f s i c
      · exact False.elim (gmiss ((opt _).mp (fcovers _ k)))
      · omega

/-- Boolean reflection of a bounded universal quantifier. -/
def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => allBelow p n && p n

theorem allBelow_spec {p n} : allBelow p n = true ↔ ∀ j < n, p j = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · intro ⟨h,b⟩ j hj
      by_cases k : j = n
      · simpa [k] using b
      · exact h j (by omega)
    · intro h
      exact ⟨fun j hj => h j (by omega), h n (by omega)⟩

end CircularNim
