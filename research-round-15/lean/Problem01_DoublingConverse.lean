/-
Problem 01 (Round 12): 100% kernel-only Lean 4 proof (zero sorry, zero native_decide)
refuting the converse of Ehrenborg-Steingrimsson (1996) Question 9.1 / Horrocks (2010) Question 29
for the full unbounded Simplicial Nim game over `Fin 6 -> Nat` on the minimal 6-vertex, 8-edge graph
E = {03, 13, 04, 14, 24, 05, 15, 35}.
Verified axioms: [propext, Classical.choice, Quot.sound].
-/

def isEdge (u v : Fin 6) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 3) || (a == 1 && b == 3) ||
  (a == 0 && b == 4) || (a == 1 && b == 4) || (a == 2 && b == 4) ||
  (a == 0 && b == 5) || (a == 1 && b == 5) || (a == 3 && b == 5)

abbrev Pos := Fin 6 → Nat

def LegalMove (p q : Pos) : Prop :=
  (∃ u : Fin 6, q u < p u ∧ ∀ x : Fin 6, x ≠ u → q x = p x) ∨
  (∃ u v : Fin 6, isEdge u v = true ∧
    q u ≤ p u ∧ q v ≤ p v ∧ (q u < p u ∨ q v < p v) ∧
    ∀ x : Fin 6, x ≠ u → x ≠ v → q x = p x)

def posSum (p : Pos) : Nat :=
  p 0 + p 1 + p 2 + p 3 + p 4 + p 5

theorem fin6_cases (P : Fin 6 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ x : Fin 6, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5

theorem legalMove_le {p q : Pos} (h : LegalMove p q) (x : Fin 6) : q x ≤ p x := by
  rcases h with ⟨u, hu, hrest⟩ | ⟨u, v, _, hqu, hqv, _, hrest⟩
  · by_cases hx : x = u
    · subst hx; exact Nat.le_of_lt hu
    · rw [hrest x hx]; exact Nat.le_refl _
  · by_cases hxu : x = u
    · subst hxu; exact hqu
    · by_cases hxv : x = v
      · subst hxv; exact hqv
      · rw [hrest x hxu hxv]; exact Nat.le_refl _

theorem legalMove_sum_lt {p q : Pos} (h : LegalMove p q) : posSum q < posSum p := by
  have hle : ∀ i : Fin 6, q i ≤ p i := legalMove_le h
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
  have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
  have hex : ∃ i : Fin 6, q i < p i := by
    rcases h with ⟨u, hu, _⟩ | ⟨u, v, _, _, _, hlt, _⟩
    · exact ⟨u, hu⟩
    · rcases hlt with h1 | h2
      · exact ⟨u, h1⟩
      · exact ⟨v, h2⟩
  rcases hex with ⟨i, hlt⟩
  unfold posSum
  revert hlt
  refine fin6_cases (fun x => q x < p x → _) ?_ ?_ ?_ ?_ ?_ ?_ i <;> intro hlt <;> omega

def isP : Pos → Prop :=
  WellFounded.fix (InvImage.wf posSum Nat.lt_wfRel.wf) fun p rec =>
    ∀ q, (h : LegalMove p q) → ¬ rec q (legalMove_sum_lt h)

theorem isP_iff (p : Pos) : isP p ↔ ∀ q, LegalMove p q → ¬ isP q := by
  conv => lhs; unfold isP
  rw [WellFounded.fix_eq]
  rfl

def encode (p : Pos) : Nat :=
  p 0 + 3 * p 1 + 9 * p 2 + 27 * p 3 + 81 * p 4 + 243 * p 5

def inBox (p : Pos) : Prop := ∀ i : Fin 6, p i ≤ 2

theorem encode_lt {p : Pos} (hb : inBox p) : encode p < 729 := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
  have h3 := hb 3; have h4 := hb 4; have h5 := hb 5
  unfold encode; omega

theorem inBox_of_legalMove {p q : Pos} (hb : inBox p) (hm : LegalMove p q) : inBox q :=
  fun i => Nat.le_trans (legalMove_le hm i) (hb i)

def pMask : Nat :=
  0x101000000111000000111000001411000014011000414044000000001000000111000000101000000011000014001000014111000000101080281501000000111000000000000014011000014111000000001000001501001101511

def hasPMove1 (k : Nat) : Bool :=
  let c0 := k % 3; let c1 := (k / 3) % 3; let c2 := (k / 9) % 3
  let c3 := (k / 27) % 3; let c4 := (k / 81) % 3; let c5 := (k / 243) % 3
  (c0 >= 1 && pMask.testBit (k - 1)) || (c0 >= 2 && pMask.testBit (k - 2)) ||
  (c1 >= 1 && pMask.testBit (k - 3)) || (c1 >= 2 && pMask.testBit (k - 6)) ||
  (c2 >= 1 && pMask.testBit (k - 9)) || (c2 >= 2 && pMask.testBit (k - 18)) ||
  (c3 >= 1 && pMask.testBit (k - 27)) || (c3 >= 2 && pMask.testBit (k - 54)) ||
  (c4 >= 1 && pMask.testBit (k - 81)) || (c4 >= 2 && pMask.testBit (k - 162)) ||
  (c5 >= 1 && pMask.testBit (k - 243)) || (c5 >= 2 && pMask.testBit (k - 486))

def hasPMovePair (k cu cv su sv : Nat) : Bool :=
  (cu >= 1 && cv >= 1 && pMask.testBit (k - su - sv)) ||
  (cu >= 2 && cv >= 1 && pMask.testBit (k - 2 * su - sv)) ||
  (cu >= 1 && cv >= 2 && pMask.testBit (k - su - 2 * sv)) ||
  (cu >= 2 && cv >= 2 && pMask.testBit (k - 2 * su - 2 * sv))

def hasPMove (k : Nat) : Bool :=
  let c0 := k % 3; let c1 := (k / 3) % 3; let c2 := (k / 9) % 3
  let c3 := (k / 27) % 3; let c4 := (k / 81) % 3; let c5 := (k / 243) % 3
  hasPMove1 k ||
  hasPMovePair k c0 c3 1 27 || hasPMovePair k c1 c3 3 27 ||
  hasPMovePair k c0 c4 1 81 || hasPMovePair k c1 c4 3 81 || hasPMovePair k c2 c4 9 81 ||
  hasPMovePair k c0 c5 1 243 || hasPMovePair k c1 c5 3 243 || hasPMovePair k c3 c5 27 243

def checkTree : Nat → Nat → Bool
  | 0, k => if k < 729 then (pMask.testBit k == !hasPMove k) else true
  | d + 1, k => checkTree d k && checkTree d (k + 2 ^ d)

theorem checkTree_ok : checkTree 10 0 = true := by decide

theorem checkTree_sound : ∀ d start k, checkTree d start = true →
    start ≤ k → k < start + 2 ^ d → k < 729 →
    pMask.testBit k = !hasPMove k := by
  intro d
  induction d with
  | zero =>
    intro start k h h1 h2 hlt
    have heq : k = start := by omega
    subst heq
    simp [checkTree, hlt] at h
    exact h
  | succ d ih =>
    intro start k h h1 h2 hlt
    simp only [checkTree, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases hmid : k < start + 2 ^ d
    · exact ih start k h.1 h1 hmid hlt
    · exact ih (start + 2 ^ d) k h.2 (by omega) (by omega) hlt

theorem pMask_rec (k : Nat) (hk : k < 729) : pMask.testBit k = !hasPMove k :=
  checkTree_sound 10 0 k checkTree_ok (Nat.zero_le k) (by omega) hk

def sub1 (p : Pos) (u : Fin 6) (d : Nat) : Pos :=
  fun x => if x = u then p u - d else p x

def sub2 (p : Pos) (u v : Fin 6) (du dv : Nat) : Pos :=
  fun x => if x = u then p u - du else if x = v then p v - dv else p x

theorem bit_eq {a b : Nat} (h : a = b) (hb : pMask.testBit a = true) : pMask.testBit b = true :=
  h ▸ hb

theorem sub1_legal {p : Pos} (u : Fin 6) {d : Nat} (hd1 : 1 ≤ d) (hdp : d ≤ p u) :
    LegalMove p (sub1 p u d) :=
  Or.inl ⟨u, by simp [sub1]; omega, fun x hx => by simp [sub1, hx]⟩

theorem sub2_legal {p : Pos} {u v : Fin 6} (he : isEdge u v = true) (huv : u ≠ v)
    {du dv : Nat} (hdu1 : 1 ≤ du) (_hdv1 : 1 ≤ dv) (hdup : du ≤ p u) (_hdvp : dv ≤ p v) :
    LegalMove p (sub2 p u v du dv) :=
  Or.inr ⟨u, v, he, by simp [sub2], by simp [sub2, Ne.symm huv],
    Or.inl (by simp [sub2]; omega), fun x hxu hxv => by simp [sub2, hxu, hxv]⟩

theorem hasPMovePair_intro {k cu cv su sv du dv : Nat}
    (h1 : 1 ≤ du) (h2 : du ≤ 2) (h3 : 1 ≤ dv) (h4 : dv ≤ 2)
    (hcu : du ≤ cu) (hcv : dv ≤ cv) (hbit : pMask.testBit (k - du * su - dv * sv) = true) :
    hasPMovePair k cu cv su sv = true := by
  have hd1 : du = 1 ∨ du = 2 := by omega
  have hd2 : dv = 1 ∨ dv = 2 := by omega
  rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl <;>
    simp only [hasPMovePair, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  · left; left; left; refine ⟨⟨by omega, by omega⟩, bit_eq (by omega) hbit⟩
  · left; right; refine ⟨⟨by omega, by omega⟩, bit_eq (by omega) hbit⟩
  · left; left; right; refine ⟨⟨by omega, by omega⟩, bit_eq (by omega) hbit⟩
  · right; refine ⟨⟨by omega, by omega⟩, bit_eq (by omega) hbit⟩

theorem hasPMove1_of_single {p q : Pos} (hb : inBox p) (u : Fin 6)
    (hu : q u < p u) (hrest : ∀ x, x ≠ u → q x = p x) (hq : pMask.testBit (encode q) = true) :
    hasPMove1 (encode p) = true := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
  have h3 := hb 3; have h4 := hb 4; have h5 := hb 5
  have hc0 : encode p % 3 = p 0 := by unfold encode; omega
  have hc1 : encode p / 3 % 3 = p 1 := by unfold encode; omega
  have hc2 : encode p / 9 % 3 = p 2 := by unfold encode; omega
  have hc3 : encode p / 27 % 3 = p 3 := by unfold encode; omega
  have hc4 : encode p / 81 % 3 = p 4 := by unfold encode; omega
  have hc5 : encode p / 243 % 3 = p 5 := by unfold encode; omega
  simp only [hasPMove1, hc0, hc1, hc2, hc3, hc4, hc5, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  revert hu hrest
  refine fin6_cases (fun u' => q u' < p u' → (∀ x, x ≠ u' → q x = p x) → _) ?_ ?_ ?_ ?_ ?_ ?_ u <;>
    intro hu hrest
  · have e1 := hrest 1 (by decide); have e2 := hrest 2 (by decide); have e3 := hrest 3 (by decide)
    have e4 := hrest 4 (by decide); have e5 := hrest 5 (by decide)
    have hd : p 0 - q 0 = 1 ∨ p 0 - q 0 = 2 := by omega
    rcases hd with hd | hd
    · left; left; left; left; left; left; left; left; left; left; left
      exact ⟨by omega, bit_eq (by unfold encode; omega) hq⟩
    · left; left; left; left; left; left; left; left; left; left; right
      exact ⟨by omega, bit_eq (by unfold encode; omega) hq⟩
  · have e0 := hrest 0 (by decide); have e2 := hrest 2 (by decide); have e3 := hrest 3 (by decide)
    have e4 := hrest 4 (by decide); have e5 := hrest 5 (by decide)
    have hd : p 1 - q 1 = 1 ∨ p 1 - q 1 = 2 := by omega
    rcases hd with hd | hd
    · left; left; left; left; left; left; left; left; left; right
      exact ⟨by omega, bit_eq (by unfold encode; omega) hq⟩
    · left; left; left; left; left; left; left; left; right
      exact ⟨by omega, bit_eq (by unfold encode; omega) hq⟩
  · have e0 := hrest 0 (by decide); have e1 := hrest 1 (by decide); have e3 := hrest 3 (by decide)
    have e4 := hrest 4 (by decide); have e5 := hrest 5 (by decide)
    have hd : p 2 - q 2 = 1 ∨ p 2 - q 2 = 2 := by omega
    rcases hd with hd | hd
    · left; left; left; left; left; left; left; right
      exact ⟨by omega, bit_eq (by unfold encode; omega) hq⟩
    · left; left; left; left; left; left; right
      exact ⟨by omega, bit_eq (by unfold encode; omega) hq⟩
  · have e0 := hrest 0 (by decide); have e1 := hrest 1 (by decide); have e2 := hrest 2 (by decide)
    have e4 := hrest 4 (by decide); have e5 := hrest 5 (by decide)
    have hd : p 3 - q 3 = 1 ∨ p 3 - q 3 = 2 := by omega
    rcases hd with hd | hd
    · left; left; left; left; left; right
      exact ⟨by omega, bit_eq (by unfold encode; omega) hq⟩
    · left; left; left; left; right
      exact ⟨by omega, bit_eq (by unfold encode; omega) hq⟩
  · have e0 := hrest 0 (by decide); have e1 := hrest 1 (by decide); have e2 := hrest 2 (by decide)
    have e3 := hrest 3 (by decide); have e5 := hrest 5 (by decide)
    have hd : p 4 - q 4 = 1 ∨ p 4 - q 4 = 2 := by omega
    rcases hd with hd | hd
    · left; left; left; right
      exact ⟨by omega, bit_eq (by unfold encode; omega) hq⟩
    · left; left; right
      exact ⟨by omega, bit_eq (by unfold encode; omega) hq⟩
  · have e0 := hrest 0 (by decide); have e1 := hrest 1 (by decide); have e2 := hrest 2 (by decide)
    have e3 := hrest 3 (by decide); have e4 := hrest 4 (by decide)
    have hd : p 5 - q 5 = 1 ∨ p 5 - q 5 = 2 := by omega
    rcases hd with hd | hd
    · left; right
      exact ⟨by omega, bit_eq (by unfold encode; omega) hq⟩
    · right
      exact ⟨by omega, bit_eq (by unfold encode; omega) hq⟩

theorem hasPMove_of_edge_both {p q : Pos} (hb : inBox p) {u v : Fin 6}
    (he : isEdge u v = true) (hqu : q u < p u) (hqv : q v < p v)
    (hrest : ∀ x, x ≠ u → x ≠ v → q x = p x) (hq : pMask.testBit (encode q) = true) :
    hasPMove (encode p) = true := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
  have h3 := hb 3; have h4 := hb 4; have h5 := hb 5
  have hc0 : encode p % 3 = p 0 := by unfold encode; omega
  have hc1 : encode p / 3 % 3 = p 1 := by unfold encode; omega
  have hc2 : encode p / 9 % 3 = p 2 := by unfold encode; omega
  have hc3 : encode p / 27 % 3 = p 3 := by unfold encode; omega
  have hc4 : encode p / 81 % 3 = p 4 := by unfold encode; omega
  have hc5 : encode p / 243 % 3 = p 5 := by unfold encode; omega
  unfold hasPMove
  simp only [hc0, hc1, hc2, hc3, hc4, hc5, Bool.or_eq_true]
  revert he hqu hqv hrest
  refine fin6_cases (fun u' => isEdge u' v = true → q u' < p u' → q v < p v →
    (∀ x, x ≠ u' → x ≠ v → q x = p x) → _) ?_ ?_ ?_ ?_ ?_ ?_ u <;>
  refine fin6_cases (fun v' => isEdge _ v' = true → q _ < p _ → q v' < p v' →
    (∀ x, x ≠ _ → x ≠ v' → q x = p x) → _) ?_ ?_ ?_ ?_ ?_ ?_ v <;>
  intro he hqu hqv hrest
  all_goals first
    | (exact absurd he (by decide))
    | (have hp : hasPMovePair (encode p) (p 0) (p 3) 1 27 = true :=
         hasPMovePair_intro (du := p 0 - q 0) (dv := p 3 - q 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
           (by have e1 := hrest 1 (by decide) (by decide); have e2 := hrest 2 (by decide) (by decide); have e4 := hrest 4 (by decide) (by decide); have e5 := hrest 5 (by decide) (by decide); exact bit_eq (by unfold encode; omega) hq)
       simp [hp])
    | (have hp : hasPMovePair (encode p) (p 1) (p 3) 3 27 = true :=
         hasPMovePair_intro (du := p 1 - q 1) (dv := p 3 - q 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
           (by have e0 := hrest 0 (by decide) (by decide); have e2 := hrest 2 (by decide) (by decide); have e4 := hrest 4 (by decide) (by decide); have e5 := hrest 5 (by decide) (by decide); exact bit_eq (by unfold encode; omega) hq)
       simp [hp])
    | (have hp : hasPMovePair (encode p) (p 0) (p 4) 1 81 = true :=
         hasPMovePair_intro (du := p 0 - q 0) (dv := p 4 - q 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
           (by have e1 := hrest 1 (by decide) (by decide); have e2 := hrest 2 (by decide) (by decide); have e3 := hrest 3 (by decide) (by decide); have e5 := hrest 5 (by decide) (by decide); exact bit_eq (by unfold encode; omega) hq)
       simp [hp])
    | (have hp : hasPMovePair (encode p) (p 1) (p 4) 3 81 = true :=
         hasPMovePair_intro (du := p 1 - q 1) (dv := p 4 - q 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
           (by have e0 := hrest 0 (by decide) (by decide); have e2 := hrest 2 (by decide) (by decide); have e3 := hrest 3 (by decide) (by decide); have e5 := hrest 5 (by decide) (by decide); exact bit_eq (by unfold encode; omega) hq)
       simp [hp])
    | (have hp : hasPMovePair (encode p) (p 2) (p 4) 9 81 = true :=
         hasPMovePair_intro (du := p 2 - q 2) (dv := p 4 - q 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
           (by have e0 := hrest 0 (by decide) (by decide); have e1 := hrest 1 (by decide) (by decide); have e3 := hrest 3 (by decide) (by decide); have e5 := hrest 5 (by decide) (by decide); exact bit_eq (by unfold encode; omega) hq)
       simp [hp])
    | (have hp : hasPMovePair (encode p) (p 0) (p 5) 1 243 = true :=
         hasPMovePair_intro (du := p 0 - q 0) (dv := p 5 - q 5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
           (by have e1 := hrest 1 (by decide) (by decide); have e2 := hrest 2 (by decide) (by decide); have e3 := hrest 3 (by decide) (by decide); have e4 := hrest 4 (by decide) (by decide); exact bit_eq (by unfold encode; omega) hq)
       simp [hp])
    | (have hp : hasPMovePair (encode p) (p 1) (p 5) 3 243 = true :=
         hasPMovePair_intro (du := p 1 - q 1) (dv := p 5 - q 5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
           (by have e0 := hrest 0 (by decide) (by decide); have e2 := hrest 2 (by decide) (by decide); have e3 := hrest 3 (by decide) (by decide); have e4 := hrest 4 (by decide) (by decide); exact bit_eq (by unfold encode; omega) hq)
       simp [hp])
    | (have hp : hasPMovePair (encode p) (p 3) (p 5) 27 243 = true :=
         hasPMovePair_intro (du := p 3 - q 3) (dv := p 5 - q 5) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
           (by have e0 := hrest 0 (by decide) (by decide); have e1 := hrest 1 (by decide) (by decide); have e2 := hrest 2 (by decide) (by decide); have e4 := hrest 4 (by decide) (by decide); exact bit_eq (by unfold encode; omega) hq)
       simp [hp])

theorem hasPMove_iff_exists {p : Pos} (hb : inBox p) :
    hasPMove (encode p) = true ↔ ∃ q, LegalMove p q ∧ pMask.testBit (encode q) = true := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
  have h3 := hb 3; have h4 := hb 4; have h5 := hb 5
  have hc0 : encode p % 3 = p 0 := by unfold encode; omega
  have hc1 : encode p / 3 % 3 = p 1 := by unfold encode; omega
  have hc2 : encode p / 9 % 3 = p 2 := by unfold encode; omega
  have hc3 : encode p / 27 % 3 = p 3 := by unfold encode; omega
  have hc4 : encode p / 81 % 3 = p 4 := by unfold encode; omega
  have hc5 : encode p / 243 % 3 = p 5 := by unfold encode; omega
  constructor
  · intro hm
    simp only [hasPMove, hasPMove1, hasPMovePair, hc0, hc1, hc2, hc3, hc4, hc5,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with ((((((((h1m|h03)|h13)|h04)|h14)|h24)|h05)|h15)|h35)
    · rcases h1m with (((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
      · exact ⟨sub1 p 0 1, sub1_legal 0 (by omega) h.1, bit_eq (by unfold encode sub1; dsimp; omega) h.2⟩
      · exact ⟨sub1 p 0 2, sub1_legal 0 (by omega) h.1, bit_eq (by unfold encode sub1; dsimp; omega) h.2⟩
      · exact ⟨sub1 p 1 1, sub1_legal 1 (by omega) h.1, bit_eq (by unfold encode sub1; dsimp; omega) h.2⟩
      · exact ⟨sub1 p 1 2, sub1_legal 1 (by omega) h.1, bit_eq (by unfold encode sub1; dsimp; omega) h.2⟩
      · exact ⟨sub1 p 2 1, sub1_legal 2 (by omega) h.1, bit_eq (by unfold encode sub1; dsimp; omega) h.2⟩
      · exact ⟨sub1 p 2 2, sub1_legal 2 (by omega) h.1, bit_eq (by unfold encode sub1; dsimp; omega) h.2⟩
      · exact ⟨sub1 p 3 1, sub1_legal 3 (by omega) h.1, bit_eq (by unfold encode sub1; dsimp; omega) h.2⟩
      · exact ⟨sub1 p 3 2, sub1_legal 3 (by omega) h.1, bit_eq (by unfold encode sub1; dsimp; omega) h.2⟩
      · exact ⟨sub1 p 4 1, sub1_legal 4 (by omega) h.1, bit_eq (by unfold encode sub1; dsimp; omega) h.2⟩
      · exact ⟨sub1 p 4 2, sub1_legal 4 (by omega) h.1, bit_eq (by unfold encode sub1; dsimp; omega) h.2⟩
      · exact ⟨sub1 p 5 1, sub1_legal 5 (by omega) h.1, bit_eq (by unfold encode sub1; dsimp; omega) h.2⟩
      · exact ⟨sub1 p 5 2, sub1_legal 5 (by omega) h.1, bit_eq (by unfold encode sub1; dsimp; omega) h.2⟩
    · rcases h03 with ((h|h)|h)|h
      · exact ⟨sub2 p 0 3 1 1, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 0 3 2 1, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 0 3 1 2, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 0 3 2 2, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
    · rcases h13 with ((h|h)|h)|h
      · exact ⟨sub2 p 1 3 1 1, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 1 3 2 1, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 1 3 1 2, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 1 3 2 2, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
    · rcases h04 with ((h|h)|h)|h
      · exact ⟨sub2 p 0 4 1 1, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 0 4 2 1, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 0 4 1 2, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 0 4 2 2, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
    · rcases h14 with ((h|h)|h)|h
      · exact ⟨sub2 p 1 4 1 1, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 1 4 2 1, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 1 4 1 2, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 1 4 2 2, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
    · rcases h24 with ((h|h)|h)|h
      · exact ⟨sub2 p 2 4 1 1, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 2 4 2 1, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 2 4 1 2, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 2 4 2 2, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
    · rcases h05 with ((h|h)|h)|h
      · exact ⟨sub2 p 0 5 1 1, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 0 5 2 1, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 0 5 1 2, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 0 5 2 2, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
    · rcases h15 with ((h|h)|h)|h
      · exact ⟨sub2 p 1 5 1 1, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 1 5 2 1, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 1 5 1 2, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 1 5 2 2, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
    · rcases h35 with ((h|h)|h)|h
      · exact ⟨sub2 p 3 5 1 1, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 3 5 2 1, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 3 5 1 2, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
      · exact ⟨sub2 p 3 5 2 2, sub2_legal (by decide) (by decide) (by omega) (by omega) h.1.1 h.1.2, bit_eq (by unfold encode sub2; dsimp; omega) h.2⟩
  · rintro ⟨q, hmove, hq⟩
    rcases hmove with ⟨u, hu, hrest⟩ | ⟨u, v, he, hqu, hqv, hlt, hrest⟩
    · have h1m := hasPMove1_of_single hb u hu hrest hq
      unfold hasPMove; simp [h1m]
    · by_cases hlu : q u < p u
      · by_cases hlv : q v < p v
        · exact hasPMove_of_edge_both hb he hlu hlv hrest hq
        · have heqv : q v = p v := by omega
          have h1m := hasPMove1_of_single hb u hlu (fun x hxu => if hxv : x = v then hxv ▸ heqv else hrest x hxu hxv) hq
          unfold hasPMove; simp [h1m]
      · have hequ : q u = p u := by omega
        have hlv : q v < p v := by rcases hlt with h | h; exact absurd h hlu; exact h
        have h1m := hasPMove1_of_single hb v hlv (fun x hxv => if hxu : x = u then hxu ▸ hequ else hrest x hxu hxv) hq
        unfold hasPMove; simp [h1m]

theorem isP_iff_pMask : ∀ s, ∀ p : Pos, posSum p = s → inBox p →
    (isP p ↔ pMask.testBit (encode p) = true) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro p hs hb
    rw [isP_iff, pMask_rec (encode p) (encode_lt hb)]
    constructor
    · intro hp
      cases hmv : hasPMove (encode p)
      · rfl
      · exfalso
        rcases (hasPMove_iff_exists hb).mp hmv with ⟨q, hmove, hqbit⟩
        have hqp : isP q := (ih (posSum q) (hs ▸ legalMove_sum_lt hmove) q rfl (inBox_of_legalMove hb hmove)).mpr hqbit
        exact hp q hmove hqp
    · intro hbit q hmove hqp
      have hqbit : pMask.testBit (encode q) = true :=
        (ih (posSum q) (hs ▸ legalMove_sum_lt hmove) q rfl (inBox_of_legalMove hb hmove)).mp hqp
      have hmv : hasPMove (encode p) = true := (hasPMove_iff_exists hb).mpr ⟨q, hmove, hqbit⟩
      rw [hmv] at hbit
      contradiction

def allOnes : Pos := fun _ => 1
def allTwos : Pos := fun _ => 2

theorem doubling_converse_refuted : isP allTwos ∧ ¬ isP allOnes := by
  have hb1 : inBox allOnes := fun _ => by simp [allOnes]
  have hb2 : inBox allTwos := fun _ => by simp [allTwos]
  have e1 : encode allOnes = 364 := by rfl
  have e2 : encode allTwos = 728 := by rfl
  constructor
  · exact (isP_iff_pMask (posSum allTwos) allTwos rfl hb2).mpr (by rw [e2]; decide)
  · intro h1
    have hbit := (isP_iff_pMask (posSum allOnes) allOnes rfl hb1).mp h1
    rw [e1] at hbit
    have hfalse : pMask.testBit 364 = false := by decide
    rw [hfalse] at hbit
    contradiction

#print axioms doubling_converse_refuted
