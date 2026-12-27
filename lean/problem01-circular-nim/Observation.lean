import Std

/-! Agreement of non-expansive maps and isometries of the Boolean cube.
    The global observation bounds and their witnesses are in Observation.md. -/
set_option autoImplicit false

namespace CircularNim.Observation

variable {n : Nat}
abbrev Cube (n : Nat) := Fin n → Bool

def step (x y : Bool) : Nat := if x = y then 0 else 1

def distOn : List (Fin n) → Cube n → Cube n → Nat
  | [], _, _ => 0
  | i :: l, x, y => step (x i) (y i) + distOn l x y

def dist (x y : Cube n) := distOn (List.finRange n) x y

def Between (x z y : Cube n) := dist x z + dist z y = dist x y

private theorem triBit (a b c : Bool) :
    step a c ≤ step a b + step b c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem tri (l : List (Fin n)) (x z y : Cube n) :
    distOn l x y ≤ distOn l x z + distOn l z y := by
  induction l with
  | nil => simp [distOn]
  | cons i l ih =>
    have := triBit (x i) (z i) (y i)
    simp only [distOn]
    omega

private theorem segment (l : List (Fin n)) (x z y : Cube n) :
    distOn l x z + distOn l z y = distOn l x y ↔
      ∀ i ∈ l, x i = y i → z i = x i := by
  induction l with
  | nil => simp [distOn]
  | cons i l ih =>
    have h := tri l x z y
    have b := triBit (x i) (z i) (y i)
    have s : step (x i) (z i) + step (z i) (y i) = step (x i) (y i) ↔
             (x i = y i → z i = x i) := by
      cases x i <;> cases y i <;> cases z i <;> decide
    simp only [distOn, List.forall_mem_cons, ← ih, ← s]
    omega

theorem between (x z y : Cube n) :
    Between x z y ↔ ∀ i, x i = y i → z i = x i := by
  simp [Between, dist, segment]

def med (a b c : Cube n) : Cube n :=
  fun i => if a i = b i then a i else c i

private theorem medBetween (a b c : Cube n) :
    Between a (med a b c) b ∧ Between a (med a b c) c ∧ Between b (med a b c) c := by
  simp only [between, med]
  refine ⟨?_, ?_, ?_⟩ <;> intro i <;>
    cases a i <;> cases b i <;> cases c i <;> decide

private theorem unique (a b c z : Cube n)
    (h : Between a z b ∧ Between a z c ∧ Between b z c) :
    z = med a b c := by
  funext i
  rw [between, between, between] at h
  have u := h.1 i
  have v := h.2.1 i
  have w := h.2.2 i
  simp only [med]
  revert u v w
  cases a i <;> cases b i <;> cases c i <;> simp

def Nonexp (F : Cube n → Cube n) := ∀ x y, dist (F x) (F y) ≤ dist x y
def Iso (S : Cube n → Cube n) := ∀ x y, dist (S x) (S y) = dist x y

private theorem carry {F S : Cube n → Cube n} (hf : Nonexp F) (hs : Iso S)
    {x z y : Cube n} (hx : F x = S x) (hy : F y = S y) (h : Between x z y) :
    Between (S x) (F z) (S y) := by
  have l := hf x z
  have r := hf z y
  rw [hx] at l
  rw [hy] at r
  have u : dist (S x) (S y) ≤ dist (S x) (F z) + dist (F z) (S y) := tri _ _ _ _
  unfold Between at *
  rw [hs] at u ⊢
  omega

theorem median_agreement {F S : Cube n → Cube n} (hf : Nonexp F) (hs : Iso S)
    {x y z : Cube n} (hx : F x = S x) (hy : F y = S y) (hz : F z = S z) :
    F (med x y z) = S (med x y z) := by
  have sn : Nonexp S := fun a b => Nat.le_of_eq (hs a b)
  obtain ⟨a,b,c⟩ := medBetween x y z
  apply Eq.trans (unique (S x) (S y) (S z) _ ⟨carry hf hs hx hy a,
    carry hf hs hx hz b, carry hf hs hy hz c⟩)
  exact (unique _ _ _ _ ⟨carry sn hs rfl rfl a, carry sn hs rfl rfl b,
    carry sn hs rfl rfl c⟩).symm

private theorem extendList {F S : Cube n → Cube n} (hf : Nonexp F) (hs : Iso S)
    (z : Cube n) (seed : ∃ x, F x = S x)
    (pair : ∀ i j, ∃ x, F x = S x ∧ x i = z i ∧ x j = z j) (l : List (Fin n)) :
    ∃ x, F x = S x ∧ ∀ i ∈ l, x i = z i := by
  match l with
  | [] => simpa using seed
  | [i] =>
    obtain ⟨x, hx, a, _⟩ := pair i i
    exact ⟨x, hx, by simp [a]⟩
  | [i,j] =>
    obtain ⟨x, hx, a, b⟩ := pair i j
    exact ⟨x, hx, by simp [a,b]⟩
  | i :: j :: k :: s =>
    obtain ⟨a, ha, aa⟩ := extendList hf hs z seed pair (j::k::s)
    obtain ⟨b, hb, bb⟩ := extendList hf hs z seed pair (i::k::s)
    obtain ⟨c, hc, cc⟩ := extendList hf hs z seed pair (i::j::s)
    refine ⟨med a b c, median_agreement hf hs ha hb hc, ?_⟩
    simp only [List.forall_mem_cons] at aa bb cc ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [med, bb.1, cc.1]
      split <;> simp_all
    · simp [med, aa.1, cc.2.1]
    · simp [med, aa.2.1, bb.2.1]
    · intro t ht
      simp [med, aa.2.2 t ht, bb.2.2 t ht]
termination_by l.length
decreasing_by all_goals simp

theorem pair_agreement {F S : Cube n → Cube n} (hf : Nonexp F) (hs : Iso S)
    (z : Cube n) (seed : ∃ x, F x = S x)
    (pair : ∀ i j, ∃ x, F x = S x ∧ x i = z i ∧ x j = z j) :
    F z = S z := by
  obtain ⟨x,hx,eq⟩ := extendList hf hs z seed pair (List.finRange n)
  have h : x = z := funext fun i => eq i (by simp)
  exact h ▸ hx

/-- Bit streams on a positive and on a negative cycle, respectively. -/
def Rep (u : Nat → Bool) (a : Nat) := ∀ t, u (t+a) = u t
def Flip (u : Nat → Bool) (a : Nat) := ∀ t, u (t+a) = !(u t)

def Window (u v : Nat → Bool) (d : Nat) :=
  ∀ t, ∃ k < d, u k = u t ∧ v k = v t

variable {u v : Nat → Bool} {a b d : Nat}

theorem Flip.twice (h : Flip u a) : Rep u (2*a) := by
  intro t
  rw [show t+2*a=t+a+a by omega, h, h, Bool.not_not]

theorem Rep.many (h : Rep u a) (m : Nat) (t : Nat) : u (t+a*m) = u t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]

theorem Rep.red (h : Rep u a) (t : Nat) : u (t%a) = u t := by
  have := h.many (t/a) (t%a)
  rw [Nat.mod_add_div] at this
  exact this.symm

theorem single_cycle (hu : Rep u a) (hv : Rep v a)
    (ha : a > 0) (le : a ≤ d) : Window u v d := by
  intro t
  exact ⟨t%a, Nat.lt_of_lt_of_le (Nat.mod_lt _ ha) le, hu.red t, hv.red t⟩

theorem positive_pair (hu : Rep u a) (hv : Rep v b)
    (ha : a > 0) (hb : b > 0) (le : a*b ≤ d) : Window u v d := by
  apply single_cycle (a:=a*b) _ _ (Nat.mul_pos ha hb) le
  · exact hu.many b
  · rw [Nat.mul_comm]
    exact hv.many a

theorem even_mixed (hu : Rep u (2*a)) (hv : Flip v b)
    (ha : a > 0) (hb : b > 0) (le : 2*a*b ≤ d) : Window u v d := by
  apply single_cycle (a:=2*a*b) _ _ (Nat.mul_pos (Nat.mul_pos (by decide) ha) hb) le
  · exact hu.many b
  · rw [Nat.mul_assoc, Nat.mul_comm a b, ← Nat.mul_assoc]
    exact hv.twice.many a

theorem odd_mixed (hu : Rep u (2*a+1)) (hv : Flip v b)
    (le : (2*a+1)*(b+1) ≤ d) : Window u v d := by
  intro t
  let k := t % (2*a+1)
  have g : k < 2*a+1 := Nat.mod_lt _ (by omega)
  have r : u k = u t := hu.red t
  rw [Nat.mul_succ] at le
  by_cases h : v k = v t
  · exact ⟨k, by omega, r, h⟩
  refine ⟨k+(2*a+1)*b, by omega, (hu.many b k).trans r, ?_⟩
  rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, hv, Nat.mul_assoc,
      Nat.mul_comm a b, ← Nat.mul_assoc, hv.twice.many]
  revert h
  cases v k <;> cases v t <;> decide

/-- If both streams change sign, a missing pair would force a common
    antiperiod. The argument also covers unequal cycle lengths. -/
theorem negative_pair (hu : Flip u a) (hv : Flip v b)
    (ha : a > 0) (hb : b > 0) (l : a+2*b ≤ d) (r : 2*a ≤ d) :
    Window u v d := by
  intro t
  apply Classical.byContradiction
  intro absent
  have gap (s : Nat) : ¬(v s = v t ∧ v (s+a) = v t) := by
    let k := s % (2*b)
    have hk : k < 2*b := Nat.mod_lt _ (by omega)
    intro h
    have g : v k = v t := (hv.twice.red s).trans h.1
    have j : v (k+a) = v t := by
      have p : Rep (fun i => v (i+a)) (2*b) := by
        intro i
        simp only
        rw [Nat.add_right_comm, hv.twice]
      exact (p.red s).trans h.2
    by_cases h' : u k = u t
    · exact absent ⟨k, by omega, h', g⟩
    have h'' : u (k+a) = u t := by
      rw [hu]
      revert h'
      cases u k <;> cases u t <;> decide
    exact absent ⟨k+a, by omega, h'', j⟩
  have same : Flip v a := by
    intro s
    have m := gap s
    have n' := gap (s+b)
    rw [hv, Nat.add_right_comm s b a, hv] at n'
    revert m n'
    cases v s <;> cases v (s+a) <;> cases v t <;> decide
  exact absent (single_cycle hu.twice same.twice (by omega) r t)

/-- The candidate orbit may be much longer than the observed prefix. -/
theorem from_window {F S : Cube n → Cube n} (hf : Nonexp F) (hs : Iso S)
    (z : Nat → Cube n) (init : d > 0)
    (fits : ∀ k < d, F (z k) = S (z k))
    (seen : ∀ i j, Window (fun t => z t i) (fun t => z t j) d) :
    ∀ t, F (z t) = S (z t) := by
  intro t
  apply pair_agreement hf hs _ ⟨z 0, fits 0 init⟩
  intro i j
  obtain ⟨k, hk, hi, hj⟩ := seen i j t
  exact ⟨z k, fits k hk, hi, hj⟩

end CircularNim.Observation
