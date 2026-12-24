import Std

/-!
# Winning moves in Global Fibonacci Nim

The side heaps have sizes a,b. The next cap is k*d, for *any* k ≥ 1.
A complement is a third heap size losing even for an unrestricted first move.
No oracle for the threshold table is assumed.
-/
namespace Workshop17.Nim

def Lose (k a b n r : Nat) : Prop :=
  ∀ d, 0 < d → d ≤ r →
    (∀ _ : d ≤ a, ¬ Lose k (a-d) b n (k*d)) ∧
    (∀ _ : d ≤ b, ¬ Lose k a (b-d) n (k*d)) ∧
    (∀ _ : d ≤ n, ¬ Lose k a b (n-d) (k*d))
termination_by a+b+n
decreasing_by all_goals omega

def Win (k a b n d : Nat) : Prop :=
  0 < d ∧ (d ≤ a ∧ Lose k (a-d) b n (k*d) ∨
    d ≤ b ∧ Lose k a (b-d) n (k*d) ∨ d ≤ n ∧ Lose k a b (n-d) (k*d))

def Complement (k a b n : Nat) : Prop := ∀ d, ¬ Win k a b n d

variable {k a b n r d c : Nat}

theorem lose_iff : Lose k a b n r ↔ ∀ d, d ≤ r → ¬ Win k a b n d := by
  rw [Lose]
  unfold Win
  constructor
  · rintro h d dr ⟨dp, ha | hb | hn⟩
    · exact (h d dp dr).1 ha.1 ha.2
    · exact (h d dp dr).2.1 hb.1 hb.2
    · exact (h d dp dr).2.2 hn.1 hn.2
  · intro h d dp dr
    exact ⟨fun l w => h d dr ⟨dp, .inl ⟨l,w⟩⟩,
      fun l w => h d dr ⟨dp, .inr (.inl ⟨l,w⟩)⟩,
      fun l w => h d dr ⟨dp, .inr (.inr ⟨l,w⟩)⟩⟩

theorem Complement.lose (h : Complement k a b n) : Lose k a b n r :=
  lose_iff.mpr fun d _ => h d

theorem jump (hc : Complement k a b c) (h : c < n) : Win k a b n (n-c) := by
  refine ⟨by omega, .inr (.inr ⟨by omega, ?_⟩)⟩
  rw [show n - (n-c) = c by omega]
  exact hc.lose

theorem Complement.unique {m : Nat} (h : Complement k a b n)
    (g : Complement k a b m) : n = m := by
  rcases Nat.lt_trichotomy n m with e | e | e
  · exact False.elim (g _ (jump h e))
  · exact e
  · exact False.elim (h _ (jump g e))

theorem third (w : Win k a b n d) (big : max a b < d) :
    d ≤ n ∧ Lose k a b (n-d) (k*d) := by
  rcases w.2 with h | h | h
  · have := h.1; omega
  · have := h.1; omega
  · exact h

theorem scale (hk : 1 ≤ k) : d ≤ k*d := by
  simpa using Nat.mul_le_mul_right d hk

/-- One losing position at a fixed cap already forces a complement in this prefix. -/
theorem prefix_complement (hk : 1 ≤ k) (hr : max a b ≤ r) (h : Lose k a b n r) :
    ∃ m, m ≤ n ∧ Complement k a b m := by
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    by_cases e : ∃ d, Win k a b n d
    · obtain ⟨d,w⟩ := e
      have hd : r < d := Nat.lt_of_not_ge fun le => lose_iff.mp h d le w
      obtain ⟨_, small⟩ := third w (by omega)
      have : d ≤ k*d := scale hk
      have := w.1
      obtain ⟨m, hm, cm⟩ := ih (n-d) (by omega) (by omega) small
      exact ⟨m, by omega, cm⟩
    · exact ⟨n, Nat.le_refl _, fun d hd => e ⟨d,hd⟩⟩

theorem complement_test (hk : 1 ≤ k) (hr : max a b ≤ r) :
    Complement k a b n ↔ Lose k a b n r ∧ ∀ m, m < n → ¬ Lose k a b m r := by
  constructor
  · intro h
    refine ⟨h.lose, ?_⟩
    intro m small l
    obtain ⟨c, cm, hc⟩ := prefix_complement hk hr l
    have := h.unique hc
    omega
  · rintro ⟨h,first⟩
    obtain ⟨c, cn, hc⟩ := prefix_complement hk hr h
    have : n = c := by
      have : ¬ c < n := fun (lt : c < n) => first c lt hc.lose
      omega
    exact this.symm ▸ hc

/-- Gap in the *entire* winning spectrum above the side heaps, not only its minimum. -/
theorem gap (hk : 1 ≤ k) (hc : Complement k a b c)
    (w : Win k a b n d) (big : max a b < d) :
    d = n-c ∨ (k+1)*d < n-c := by
  obtain ⟨dn, l⟩ := third w big
  have : d ≤ k*d := scale hk
  obtain ⟨m, ms, hm⟩ := prefix_complement hk (by omega) l
  have := hc.unique hm
  by_cases e : c = n-d
  · left; omega
  · have hlt : c < n-d := by omega
    have hgt : k*d < n-d-c :=
      Nat.lt_of_not_ge fun le => lose_iff.mp l _ le (jump hc hlt)
    right
    rw [Nat.succ_mul]
    omega

def Sole (k a b n d : Nat) : Prop :=
  Win k a b n d ∧ ∀ e, Win k a b n e → e = d

/-- An exact test for the jump to be the sole winning size. -/
theorem sole_iff (hk : 1 ≤ k) (hc : Complement k a b c) (hr : max a b ≤ r)
    (lo : r < n-c) (hi : n-c ≤ (k+1)*(r+1)) :
    Sole k a b n (n-c) ↔ Lose k a b n r := by
  constructor
  · intro s
    apply lose_iff.mpr
    intro d dr w
    have := s.2 d w
    omega
  · intro l
    refine ⟨jump hc (by omega), ?_⟩
    intro d w
    have hd : r < d := Nat.lt_of_not_ge fun le => lose_iff.mp l d le w
    have : (k+1)*(r+1) ≤ (k+1)*d := Nat.mul_le_mul_left (k+1) hd
    rcases gap hk hc w (by omega) with eq | lt
    · exact eq
    · omega

/-- Mirroring the first move on the other equal heap restores a smaller equal pair. -/
theorem equal_zero (hk : 1 ≤ k) (a : Nat) : Complement k a a 0 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rintro d ⟨dp,h | h | h⟩
    · have small := ih (a-d) (by omega)
      exact lose_iff.mp h.2 d (scale hk) ⟨dp, .inr (.inl ⟨h.1,small.lose⟩)⟩
    · have small := ih (a-d) (by omega)
      exact lose_iff.mp h.2 d (scale hk) ⟨dp, .inl ⟨h.1,small.lose⟩⟩
    · have := h.1; omega

theorem equal_gap (w : Win 2 a a n d) (big : a < d) :
    d = n ∨ 3*d < n :=
  gap (by decide) (equal_zero (by decide) a) w (by omega)

/-- For n > a it suffices to look up to max(a, floor((n-1)/3)).
    The strict inequality at the one-third boundary is essential. -/
theorem equal_test (h : a < n) :
    Sole 2 a a n n ↔ Lose 2 a a n (max a ((n-1)/3)) :=
  sole_iff (by decide) (equal_zero (by decide) a) (by omega) (by omega) (by omega)

theorem test369 : Sole 2 6 6 369 369 ↔ Lose 2 6 6 369 122 :=
  equal_test (by decide)

end Workshop17.Nim
