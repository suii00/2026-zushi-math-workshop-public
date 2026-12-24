/-
Problem 02 (Round 12): 100% kernel-only Lean 4 proof (zero sorry, zero native_decide)
of two universal closed-form Grundy theorems for 3-heap Gale's Nim (terminal when <=1 heap nonempty):
  Theorem 2A (`gale3_one`): For all b, c >= 1, G(1, b, c) = b ^^^ c.
  Theorem 2B (`gale3_pair_one`, `gale3_pair_ge2`): For all a >= 2, G(a, a, 1) = 0,
             and for all a, c >= 2, G(a, a, c) = c.
Verified axioms: [propext, Classical.choice, Quot.sound].
-/

def activeCount (a b c : Nat) : Nat :=
  (if a > 0 then 1 else 0) + (if b > 0 then 1 else 0) + (if c > 0 then 1 else 0)

theorem activeCount_ge2_ab {a b c : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) : activeCount a b c ≥ 2 := by
  unfold activeCount
  have ha' : a > 0 := by omega
  have hb' : b > 0 := by omega
  simp [ha', hb']

theorem activeCount_ge2_bc {a b c : Nat} (hb : 1 ≤ b) (hc : 1 ≤ c) : activeCount a b c ≥ 2 := by
  unfold activeCount
  have hb' : b > 0 := by omega
  have hc' : c > 0 := by omega
  simp [hb', hc']

theorem activeCount_lt2_00 (c : Nat) : activeCount 0 0 c < 2 := by
  unfold activeCount
  by_cases hc : c > 0 <;> simp [hc]

theorem activeCount_lt2_0b0 (b : Nat) : activeCount 0 b 0 < 2 := by
  unfold activeCount
  by_cases hb : b > 0 <;> simp [hb]

def GaleMove (a b c a' b' c' : Nat) : Prop :=
  activeCount a b c ≥ 2 ∧
  ((a' < a ∧ b' = b ∧ c' = c) ∨
   (a' = a ∧ b' < b ∧ c' = c) ∨
   (a' = a ∧ b' = b ∧ c' < c))

def IsGaleGrundy (G : Nat → Nat → Nat → Nat) : Prop :=
  ∀ a b c,
    (∀ a' b' c', GaleMove a b c a' b' c' → G a' b' c' ≠ G a b c) ∧
    (∀ w, w < G a b c → ∃ a' b' c', GaleMove a b c a' b' c' ∧ G a' b' c' = w)

theorem galeGrundy_eq_iff {G : Nat → Nat → Nat → Nat} (hG : IsGaleGrundy G) (a b c v : Nat) :
    G a b c = v ↔
      (∀ a' b' c', GaleMove a b c a' b' c' → G a' b' c' ≠ v) ∧
      (∀ w, w < v → ∃ a' b' c', GaleMove a b c a' b' c' ∧ G a' b' c' = w) := by
  constructor
  · rintro rfl; exact hG a b c
  · rintro ⟨hne, hlt⟩
    rcases Nat.lt_trichotomy (G a b c) v with h | h | h
    · rcases hlt (G a b c) h with ⟨a', b', c', hm, hv⟩
      exact absurd hv ((hG a b c).1 a' b' c' hm)
    · exact h
    · rcases (hG a b c).2 v h with ⟨a', b', c', hm, hv⟩
      exact absurd hv (hne a' b' c' hm)

theorem galeMove_swap12 {a b c a' b' c' : Nat} (h : GaleMove a b c a' b' c') :
    GaleMove b a c b' a' c' := by
  rcases h with ⟨hc, hm⟩
  refine ⟨by unfold activeCount at *; omega, ?_⟩
  rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
  · exact Or.inl ⟨h2, h1, h3⟩
  · exact Or.inr (Or.inr ⟨h2, h1, h3⟩)

theorem galeMove_swap23 {a b c a' b' c' : Nat} (h : GaleMove a b c a' b' c') :
    GaleMove a c b a' c' b' := by
  rcases h with ⟨hc, hm⟩
  refine ⟨by unfold activeCount at *; omega, ?_⟩
  rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h3, h2⟩
  · exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
  · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)

theorem galeGrundy_swap12 {G : Nat → Nat → Nat → Nat} (hG : IsGaleGrundy G) :
    ∀ s a b c, a + b + c = s → G a b c = G b a c := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b c hs
    rw [galeGrundy_eq_iff hG]
    constructor
    · intro a' b' c' hm
      have hlt : a' + b' + c' < s := by rcases hm.2 with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
      rw [ih (a' + b' + c') hlt a' b' c' rfl]
      exact (hG b a c).1 b' a' c' (galeMove_swap12 hm)
    · intro w hw
      rcases (hG b a c).2 w hw with ⟨b', a', c', hm, heq⟩
      have hm' := galeMove_swap12 hm
      have hlt : a' + b' + c' < s := by rcases hm'.2 with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
      exact ⟨a', b', c', hm', by rw [ih (a' + b' + c') hlt a' b' c' rfl]; exact heq⟩

theorem galeGrundy_swap23 {G : Nat → Nat → Nat → Nat} (hG : IsGaleGrundy G) :
    ∀ s a b c, a + b + c = s → G a b c = G a c b := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b c hs
    rw [galeGrundy_eq_iff hG]
    constructor
    · intro a' b' c' hm
      have hlt : a' + b' + c' < s := by rcases hm.2 with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
      rw [ih (a' + b' + c') hlt a' b' c' rfl]
      exact (hG a c b).1 a' c' b' (galeMove_swap23 hm)
    · intro w hw
      rcases (hG a c b).2 w hw with ⟨a', c', b', hm, heq⟩
      have hm' := galeMove_swap23 hm
      have hlt : a' + b' + c' < s := by rcases hm'.2 with ⟨_,_,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
      exact ⟨a', b', c', hm', by rw [ih (a' + b' + c') hlt a' b' c' rfl]; exact heq⟩

theorem galeGrundy_terminal {G : Nat → Nat → Nat → Nat} (hG : IsGaleGrundy G)
    {a b c : Nat} (ht : activeCount a b c < 2) : G a b c = 0 := by
  rw [galeGrundy_eq_iff hG]
  exact ⟨fun _ _ _ hm => absurd hm.1 (by omega), fun _ hw => absurd hw (Nat.not_lt_zero _)⟩

theorem xor_comm' (x y : Nat) : x ^^^ y = y ^^^ x := Nat.xor_comm x y
theorem xor_cancel_right (x y : Nat) : (x ^^^ y) ^^^ y = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
theorem xor_cancel_left (x y : Nat) : x ^^^ (x ^^^ y) = y := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
theorem xor_ne_of_ne_left {x x' y : Nat} (h : x' ≠ x) : x' ^^^ y ≠ x ^^^ y := by
  intro heq; apply h
  have := congrArg (· ^^^ y) heq
  simpa [xor_cancel_right] using this
theorem xor_ne_of_ne_right {x y y' : Nat} (h : y' ≠ y) : x ^^^ y' ≠ x ^^^ y := by
  intro heq; apply h
  have := congrArg (x ^^^ ·) heq
  simpa [xor_cancel_left] using this

theorem xor_div2 (x y : Nat) : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two, Nat.testBit_div_two]

theorem mod2_eq_testBit0 (x : Nat) : x % 2 = if x.testBit 0 then 1 else 0 := by
  have h := Nat.testBit_zero x
  have hp : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hp with h0 | h1
  · simp [h, h0]
  · simp [h, h1]

theorem xor_mod2 (x y : Nat) : (x ^^^ y) % 2 = (x % 2) ^^^ (y % 2) := by
  rw [mod2_eq_testBit0, mod2_eq_testBit0, mod2_eq_testBit0, Nat.testBit_xor]
  cases x.testBit 0 <;> cases y.testBit 0 <;> decide

theorem nim_step : ∀ (s x y w : Nat), x + y + w = s → w < x ^^^ y →
    (w ^^^ y < x) ∨ (w ^^^ x < y) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro x y w hs hlt
    have hdiv_xy := xor_div2 x y
    have hdiv_wy := xor_div2 w y
    have hdiv_wx := xor_div2 w x
    have hmod_xy := xor_mod2 x y
    have hmod_wy := xor_mod2 w y
    have hmod_wx := xor_mod2 w x
    by_cases hq : w / 2 < (x / 2) ^^^ (y / 2)
    · have hpos : x + y + w > 0 := by
        rcases Nat.eq_zero_or_pos (x + y + w) with hz | hp
        · have hx0 : x = 0 := by omega
          have hy0 : y = 0 := by omega
          have hw0 : w = 0 := by omega
          rw [hx0, hy0, hw0] at hlt
          simp at hlt
        · exact hp
      rcases ih (x / 2 + y / 2 + w / 2) (by omega) (x / 2) (y / 2) (w / 2) rfl hq with h1 | h2
      · left; omega
      · right; omega
    · have heq : w / 2 = (x / 2) ^^^ (y / 2) := by omega
      have hwy_div : (w ^^^ y) / 2 = x / 2 := by rw [hdiv_wy, heq, xor_cancel_right]
      have hwx_div : (w ^^^ x) / 2 = y / 2 := by
        rw [hdiv_wx, heq, xor_comm' (x / 2) (y / 2), xor_cancel_right]
      have hmlt : w % 2 < (x ^^^ y) % 2 := by omega
      have hxp : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hyp : y % 2 = 0 ∨ y % 2 = 1 := by omega
      have hwp : w % 2 = 0 ∨ w % 2 = 1 := by omega
      rcases hxp with hx0 | hx1 <;> rcases hyp with hy0 | hy1 <;> rcases hwp with hw0 | hw1
      · simp [hx0, hy0, hw0] at hmod_xy hmlt; omega
      · simp [hx0, hy0, hw1] at hmod_xy hmlt; omega
      · right; have hm : (w ^^^ x) % 2 = 0 := by rw [hmod_wx, hw0, hx0]; rfl
        omega
      · simp [hx0, hy1, hw1] at hmod_xy hmlt; omega
      · left; have hm : (w ^^^ y) % 2 = 0 := by rw [hmod_wy, hw0, hy0]; rfl
        omega
      · simp [hx1, hy0, hw1] at hmod_xy hmlt; omega
      · simp [hx1, hy1, hw0] at hmod_xy hmlt; omega
      · simp [hx1, hy1, hw1] at hmod_xy hmlt; omega

theorem gale2_formula {G : Nat → Nat → Nat → Nat} (hG : IsGaleGrundy G) :
    ∀ s b c, b + c = s → 1 ≤ b → 1 ≤ c → G 0 b c = 1 + ((b - 1) ^^^ (c - 1)) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro b c hs hb hc
    rw [galeGrundy_eq_iff hG]
    constructor
    · intro a' b' c' hm
      rcases hm.2 with ⟨h1, _, _⟩ | ⟨ha', h2, hc'⟩ | ⟨ha', hb', h3⟩
      · omega
      · rw [ha', hc']
        by_cases hb0 : b' = 0
        · rw [hb0, galeGrundy_terminal hG (activeCount_lt2_00 c)]; omega
        · rw [ih (b' + c) (by omega) b' c rfl (by omega) hc]
          have hne : (b' - 1) ^^^ (c - 1) ≠ (b - 1) ^^^ (c - 1) := xor_ne_of_ne_left (by omega)
          omega
      · rw [ha', hb']
        by_cases hc0 : c' = 0
        · rw [hc0, galeGrundy_terminal hG (activeCount_lt2_0b0 b)]; omega
        · rw [ih (b + c') (by omega) b c' rfl hb (by omega)]
          have hne : (b - 1) ^^^ (c' - 1) ≠ (b - 1) ^^^ (c - 1) := xor_ne_of_ne_right (by omega)
          omega
    · intro w hw
      by_cases hw0 : w = 0
      · subst hw0
        refine ⟨0, 0, c, ⟨activeCount_ge2_bc hb hc, Or.inr (Or.inl ⟨rfl, by omega, rfl⟩)⟩, ?_⟩
        exact galeGrundy_terminal hG (activeCount_lt2_00 c)
      · have hlt : w - 1 < (b - 1) ^^^ (c - 1) := by omega
        rcases nim_step ((b - 1) + (c - 1) + (w - 1)) (b - 1) (c - 1) (w - 1) rfl hlt with h1 | h2
        · let b' := ((w - 1) ^^^ (c - 1)) + 1
          refine ⟨0, b', c, ⟨activeCount_ge2_bc hb hc, Or.inr (Or.inl ⟨rfl, by omega, rfl⟩)⟩, ?_⟩
          rw [ih (b' + c) (by omega) b' c rfl (by omega) hc]
          have : b' - 1 = (w - 1) ^^^ (c - 1) := by omega
          rw [this, xor_cancel_right]; omega
        · let c' := ((w - 1) ^^^ (b - 1)) + 1
          refine ⟨0, b, c', ⟨activeCount_ge2_bc hb hc, Or.inr (Or.inr ⟨rfl, rfl, by omega⟩)⟩, ?_⟩
          rw [ih (b + c') (by omega) b c' rfl hb (by omega)]
          have : c' - 1 = (w - 1) ^^^ (b - 1) := by omega
          rw [this, xor_comm' (w - 1) (b - 1), xor_cancel_left]; omega

theorem shifted_xor_same_parity {b c : Nat} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ((b - 1) ^^^ (c - 1)) % 2 = (b ^^^ c) % 2 := by
  rw [xor_mod2, xor_mod2]
  have hbp : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hcp : c % 2 = 0 ∨ c % 2 = 1 := by omega
  rcases hbp with h1 | h1 <;> rcases hcp with h2 | h2
  · have hb' : (b - 1) % 2 = 1 := by omega
    have hc' : (c - 1) % 2 = 1 := by omega
    rw [h1, h2, hb', hc']; rfl
  · have hb' : (b - 1) % 2 = 1 := by omega
    have hc' : (c - 1) % 2 = 0 := by omega
    rw [h1, h2, hb', hc']; rfl
  · have hb' : (b - 1) % 2 = 0 := by omega
    have hc' : (c - 1) % 2 = 1 := by omega
    rw [h1, h2, hb', hc']; rfl
  · have hb' : (b - 1) % 2 = 0 := by omega
    have hc' : (c - 1) % 2 = 0 := by omega
    rw [h1, h2, hb', hc']; rfl

theorem gale3_one {G : Nat → Nat → Nat → Nat} (hG : IsGaleGrundy G) :
    ∀ s b c, b + c = s → 1 ≤ b → 1 ≤ c → G 1 b c = b ^^^ c := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro b c hs hb hc
    rw [galeGrundy_eq_iff hG]
    constructor
    · intro a' b' c' hm
      rcases hm.2 with ⟨h1, hb', hc'⟩ | ⟨ha', h2, hc'⟩ | ⟨ha', hb', h3⟩
      · rw [hb', hc']
        have ha0 : a' = 0 := by omega
        rw [ha0, gale2_formula hG (b + c) b c rfl hb hc]
        have hp := shifted_xor_same_parity hb hc
        omega
      · rw [ha', hc']
        by_cases hb0 : b' = 0
        · rw [hb0, galeGrundy_swap12 hG (1 + 0 + c) 1 0 c rfl, gale2_formula hG (1 + c) 1 c rfl (by omega) hc]
          simp only [Nat.sub_self, Nat.zero_xor]
          intro heq
          have hbc : b ^^^ c = c := by omega
          have h0 : b = 0 := by
            have := congrArg (· ^^^ c) hbc
            simpa [xor_cancel_right, Nat.xor_self] using this
          omega
        · rw [ih (b' + c) (by omega) b' c rfl (by omega) hc]
          exact xor_ne_of_ne_left (by omega)
      · rw [ha', hb']
        by_cases hc0 : c' = 0
        · rw [hc0, galeGrundy_swap23 hG (1 + b + 0) 1 b 0 rfl, galeGrundy_swap12 hG (1 + 0 + b) 1 0 b rfl,
              gale2_formula hG (1 + b) 1 b rfl (by omega) hb]
          simp only [Nat.sub_self, Nat.zero_xor]
          intro heq
          have hbc : b ^^^ c = b := by omega
          have h0 : c = 0 := by
            have := congrArg (b ^^^ ·) hbc
            simpa [xor_cancel_left, Nat.xor_self] using this
          omega
        · rw [ih (b + c') (by omega) b c' rfl hb (by omega)]
          exact xor_ne_of_ne_right (by omega)
    · intro w hw
      rcases nim_step (b + c + w) b c w rfl hw with h1 | h2
      · let b' := w ^^^ c
        refine ⟨1, b', c, ⟨activeCount_ge2_bc hb hc, Or.inr (Or.inl ⟨rfl, h1, rfl⟩)⟩, ?_⟩
        by_cases hb0 : b' = 0
        · rw [hb0, galeGrundy_swap12 hG (1 + 0 + c) 1 0 c rfl, gale2_formula hG (1 + c) 1 c rfl (by omega) hc]
          simp only [Nat.sub_self, Nat.zero_xor]
          have : w = c := by
            have := congrArg (· ^^^ c) hb0
            simpa [b', xor_cancel_right, Nat.zero_xor] using this
          omega
        · rw [ih (b' + c) (by omega) b' c rfl (by omega) hc]
          exact xor_cancel_right w c
      · let c' := w ^^^ b
        refine ⟨1, b, c', ⟨activeCount_ge2_bc hb hc, Or.inr (Or.inr ⟨rfl, rfl, h2⟩)⟩, ?_⟩
        by_cases hc0 : c' = 0
        · rw [hc0, galeGrundy_swap23 hG (1 + b + 0) 1 b 0 rfl, galeGrundy_swap12 hG (1 + 0 + b) 1 0 b rfl,
              gale2_formula hG (1 + b) 1 b rfl (by omega) hb]
          simp only [Nat.sub_self, Nat.zero_xor]
          have : w = b := by
            have := congrArg (· ^^^ b) hc0
            simpa [c', xor_cancel_right, Nat.zero_xor] using this
          omega
        · rw [ih (b + c') (by omega) b c' rfl hb (by omega)]
          rw [xor_comm' b c', xor_cancel_right]

theorem gale3_pair_one {G : Nat → Nat → Nat → Nat} (hG : IsGaleGrundy G) :
    ∀ a, 2 ≤ a → G a a 1 = 0 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha
    rw [galeGrundy_eq_iff hG]
    refine ⟨?_, fun _ hw => absurd hw (Nat.not_lt_zero _)⟩
    intro a' b' c' hm
    rcases hm.2 with ⟨h1, hb', hc'⟩ | ⟨ha', h2, hc'⟩ | ⟨ha', hb', h3⟩
    · rw [hb', hc']
      by_cases ha0 : a' = 0
      · rw [ha0, gale2_formula hG (a + 1) a 1 rfl (by omega) (by omega)]; omega
      · by_cases ha1 : a' = 1
        · rw [ha1, gale3_one hG (a + 1) a 1 rfl (by omega) (by omega)]
          intro heq
          have : a = 1 := by
            have := congrArg (· ^^^ 1) heq
            simpa [xor_cancel_right, Nat.zero_xor] using this
          omega
        · have hsub : GaleMove a' a 1 a' a' 1 :=
            ⟨activeCount_ge2_ab (by omega) (by omega), Or.inr (Or.inl ⟨rfl, h1, rfl⟩)⟩
          have h0 : G a' a' 1 = 0 := ih a' h1 (by omega)
          intro heq
          exact (hG a' a 1).1 a' a' 1 hsub (h0.trans heq.symm)
    · rw [ha', hc']
      by_cases hb0 : b' = 0
      · rw [hb0, galeGrundy_swap12 hG (a + 0 + 1) a 0 1 rfl, gale2_formula hG (a + 1) a 1 rfl (by omega) (by omega)]; omega
      · by_cases hb1 : b' = 1
        · rw [hb1, galeGrundy_swap12 hG (a + 1 + 1) a 1 1 rfl, gale3_one hG (a + 1) a 1 rfl (by omega) (by omega)]
          intro heq
          have : a = 1 := by
            have := congrArg (· ^^^ 1) heq
            simpa [xor_cancel_right, Nat.zero_xor] using this
          omega
        · have hsub : GaleMove a b' 1 b' b' 1 :=
            ⟨activeCount_ge2_ab (by omega) (by omega), Or.inl ⟨h2, rfl, rfl⟩⟩
          have h0 : G b' b' 1 = 0 := ih b' h2 (by omega)
          intro heq
          exact (hG a b' 1).1 b' b' 1 hsub (h0.trans heq.symm)
    · rw [ha', hb']
      have hc0 : c' = 0 := by omega
      rw [hc0, galeGrundy_swap23 hG (a + a + 0) a a 0 rfl, galeGrundy_swap12 hG (a + 0 + a) a 0 a rfl,
          gale2_formula hG (a + a) a a rfl (by omega) (by omega)]; omega

theorem gale3_pair_ge2 {G : Nat → Nat → Nat → Nat} (hG : IsGaleGrundy G) :
    ∀ s a c, a + c = s → 2 ≤ a → 2 ≤ c → G a a c = c := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a c hs ha hc
    rw [galeGrundy_eq_iff hG]
    constructor
    · intro a' b' c' hm
      rcases hm.2 with ⟨h1, hb', hc'⟩ | ⟨ha', h2, hc'⟩ | ⟨ha', hb', h3⟩
      · rw [hb', hc']
        by_cases ha0 : a' = 0
        · rw [ha0, gale2_formula hG (a + c) a c rfl (by omega) (by omega)]
          intro heq
          have hx : (a - 1) ^^^ (c - 1) = c - 1 := by omega
          have h0 : a - 1 = 0 := by
            have := congrArg (· ^^^ (c - 1)) hx
            simpa [xor_cancel_right, Nat.xor_self] using this
          omega
        · by_cases ha1 : a' = 1
          · rw [ha1, gale3_one hG (a + c) a c rfl (by omega) (by omega)]
            intro heq
            have h0 : a = 0 := by
              have := congrArg (· ^^^ c) heq
              simpa [xor_cancel_right, Nat.xor_self] using this
            omega
          · have hsub : GaleMove a' a c a' a' c :=
              ⟨activeCount_ge2_ab (by omega) (by omega), Or.inr (Or.inl ⟨rfl, h1, rfl⟩)⟩
            have hcval : G a' a' c = c := ih (a' + c) (by omega) a' c rfl (by omega) hc
            intro heq
            exact (hG a' a c).1 a' a' c hsub (hcval.trans heq.symm)
      · rw [ha', hc']
        by_cases hb0 : b' = 0
        · rw [hb0, galeGrundy_swap12 hG (a + 0 + c) a 0 c rfl, gale2_formula hG (a + c) a c rfl (by omega) (by omega)]
          intro heq
          have hx : (a - 1) ^^^ (c - 1) = c - 1 := by omega
          have h0 : a - 1 = 0 := by
            have := congrArg (· ^^^ (c - 1)) hx
            simpa [xor_cancel_right, Nat.xor_self] using this
          omega
        · by_cases hb1 : b' = 1
          · rw [hb1, galeGrundy_swap12 hG (a + 1 + c) a 1 c rfl, gale3_one hG (a + c) a c rfl (by omega) (by omega)]
            intro heq
            have h0 : a = 0 := by
              have := congrArg (· ^^^ c) heq
              simpa [xor_cancel_right, Nat.xor_self] using this
            omega
          · have hsub : GaleMove a b' c b' b' c :=
              ⟨activeCount_ge2_ab (by omega) (by omega), Or.inl ⟨h2, rfl, rfl⟩⟩
            have hcval : G b' b' c = c := ih (b' + c) (by omega) b' c rfl (by omega) hc
            intro heq
            exact (hG a b' c).1 b' b' c hsub (hcval.trans heq.symm)
      · rw [ha', hb']
        by_cases hc0 : c' = 0
        · rw [hc0, galeGrundy_swap23 hG (a + a + 0) a a 0 rfl, galeGrundy_swap12 hG (a + 0 + a) a 0 a rfl,
              gale2_formula hG (a + a) a a rfl (by omega) (by omega), Nat.xor_self]; omega
        · by_cases hc1 : c' = 1
          · rw [hc1, gale3_pair_one hG a ha]; omega
          · rw [ih (a + c') (by omega) a c' rfl ha (by omega)]; omega
    · intro w hw
      by_cases hw0 : w = 0
      · subst hw0
        exact ⟨a, a, 1, ⟨activeCount_ge2_ab (by omega) (by omega), Or.inr (Or.inr ⟨rfl, rfl, by omega⟩)⟩,
          gale3_pair_one hG a ha⟩
      · by_cases hw1 : w = 1
        · subst hw1
          refine ⟨a, a, 0, ⟨activeCount_ge2_ab (by omega) (by omega), Or.inr (Or.inr ⟨rfl, rfl, by omega⟩)⟩, ?_⟩
          rw [galeGrundy_swap23 hG (a + a + 0) a a 0 rfl, galeGrundy_swap12 hG (a + 0 + a) a 0 a rfl,
              gale2_formula hG (a + a) a a rfl (by omega) (by omega), Nat.xor_self]
        · exact ⟨a, a, w, ⟨activeCount_ge2_ab (by omega) (by omega), Or.inr (Or.inr ⟨rfl, rfl, hw⟩)⟩,
            ih (a + w) (by omega) a w rfl ha (by omega)⟩

#print axioms gale3_one
#print axioms gale3_pair_one
#print axioms gale3_pair_ge2
