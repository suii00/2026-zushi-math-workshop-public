module

public import EdgeLoss.TreeWords

@[expose] public section

/-!
# Simultaneous Fibonacci prices for the two-peg saving

Every index j describes the cost after j more Fibonacci steps.
A parent shifts the whole family one place, without multiplying
its additive error. Only bounded terminal trees need conversion
from the real-valued price.
-/

noncomputable section
namespace EdgeLoss.SaveSix

open TreeWords Real
open Nat (fib)
open scoped goldenRatio

variable {w v : Word} {n i a : ℕ} {z u : Bool}

def price (j : ℕ) (w : Word) : ℕ := fib (j+1) * pairs w + fib j * singles w

def credit (j : ℕ) (z : Bool) : ℕ := if z then fib (j+1) else fib j

def weight (w : Word) : ℝ := φ * pairs w + singles w

def offset (z : Bool) : ℝ := if z then φ else 1

/-- n is the saved exponent (usually the number of vertices minus 12).
A terminal estimate need only hold sufficiently far along the sequence.
Adding a parent raises j by one and absorbs at most five new vertices. -/
def Budget (n : ℕ) (z : Bool) (w : Word) : Prop :=
  ∀ j, 51 ≤ n + 5*j → price j w ≤ fib (j+n) + credit j z

theorem Budget.prices (h : Budget n z w) (hn : 41 ≤ n) :
    2 * pairs w + singles w ≤ fib (n+2) + 1 + z.toNat ∧
    3 * pairs w + 2 * singles w ≤ fib (n+3) + 2 + z.toNat := by
  have p := h 2 (by omega)
  have q := h 3 (by omega)
  rw [Nat.add_comm 2 n] at p
  rw [Nat.add_comm 3 n] at q
  cases z <;> norm_num [price,credit,Nat.fib_add_two] at p q ⊢ <;> omega

theorem price_append (j : ℕ) (w v : Word) :
    price j (w ++ v) = price j w + price j v := by
  obtain ⟨p,s,_⟩ := counts_append w v
  unfold price
  rw [p,s]
  ring

/-- The original full-start pair and single bounds imply all prices. -/
theorem full_price (h : Full a v) (j : ℕ) : price j v ≤ fib (j+a) := by
  cases a with
  | zero =>
    rw [h.tiny (by decide)]
    simp [price,pairs,singles]
  | succ a =>
    rw [Nat.add_succ, Nat.fib_add]
    have s : singles v ≤ fib a := h.single
    rw [Nat.add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h.pair) (Nat.mul_le_mul_left _ s)

/-- Save6 (3), directly in terms of the golden weight. -/
theorem weight_lift (z : Bool) (hw : ∃ d ∈ w, d ≠ Letter.R) :
    weight (lift z true w) - offset z ≤ φ * (weight w - offset (!z)) := by
  have p := save_pair z true w hw
  rw [← count_length] at p
  have q : (pairs (lift z true w) : ℝ) + 1 ≤ pairs w + (singles w : ℝ) + z.toNat := by
    simpa using (show (pairs (lift z true w) : ℝ) + (true.toNat : ℝ) ≤
      pairs w + (singles w : ℝ) + z.toNat from by exact_mod_cast p)
  unfold weight
  rw [(lift_bounds z true w).1]
  have b := mul_le_mul_of_nonneg_left q goldenRatio_pos.le
  have e := congrArg (fun t : ℝ => t * pairs w) goldenRatio_sq
  cases z <;> simp [offset] at b ⊢ <;> linarith [goldenRatio_sq]

/-- Discrete counterpart of the golden weight inequality. -/
theorem price_lift (j : ℕ) (z : Bool) (hw : ∃ d ∈ w, d ≠ Letter.R) :
    price j (lift z true w) + credit (j+1) (!z) ≤ price (j+1) w + credit j z := by
  have p := save_pair z true w hw
  rw [← count_length] at p
  have q := Nat.mul_le_mul_left (fib (j+1)) p
  unfold price
  rw [(lift_bounds z true w).1, Nat.fib_add_two]
  cases z <;> simp [credit, Nat.fib_add_two, Nat.mul_add, Nat.add_mul] at q ⊢ <;> omega

private theorem shift_fib (j n : ℕ) :
    (fib (j+n) : ℝ) = fib j * φ^n + ψ^j * fib n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_succ, Nat.fib_add, ← goldenRatio_mul_fib_succ_add_fib,
      ← fib_succ_sub_goldenRatio_mul_fib]
    push_cast
    ring

/-- The entire discrepancy is controlled by the first coordinate.
This avoids accumulating one error for every vertex. -/
theorem residual (j n : ℕ) (z : Bool) (w : Word) :
    (price j w : ℝ) - fib (j+n) - credit j z =
    fib j * (weight w - offset z - φ^n) +
      ψ^j * ((pairs w : ℝ) - fib n - z.toNat) := by
  rw [shift_fib, ← fib_succ_sub_goldenRatio_mul_fib]
  cases z <;> simp [weight,price,offset,credit] <;> ring

private theorem small_discrepancy (hn : n ≤ 10) (bound : weight w - offset z ≤ φ^n) :
    |(pairs w : ℝ) - fib n - z.toNat| ≤ 56 := by
  have f : (fib n : ℝ) ≤ 55 := by
    exact_mod_cast (Nat.fib_mono hn).trans (show fib 10 ≤ 55 by decide)
  have p : φ^n ≤ φ * fib n + 55 := by
    cases n with
    | zero => norm_num
    | succ n =>
      rw [← goldenRatio_mul_fib_succ_add_fib]
      exact add_le_add_right (by
        exact_mod_cast (Nat.fib_mono (by omega : n ≤ 10)).trans
          (show fib 10 ≤ 55 by decide)) _
  have o : offset z = (z.toNat : ℝ) * φ + (!z).toNat := by cases z <;> simp [offset]
  have u : (z.toNat : ℝ) ≤ 1 ∧ ((!z).toNat : ℝ) ≤ 1 := by cases z <;> simp
  rw [abs_le]
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) (pairs w)]
  · apply le_of_mul_le_mul_left _ goldenRatio_pos
    unfold weight at bound
    linarith [one_lt_goldenRatio, Nat.cast_nonneg (α := ℝ) (singles w)]

private theorem small_conjugate {j : ℕ} (h : 9 ≤ j) : |ψ|^j * 56 < 1 := by
  have p : |ψ| ≤ 5/8 := by
    rw [abs_of_neg goldenConj_neg, ← one_sub_goldenConj]
    nlinarith [goldenRatio_sq,one_lt_goldenRatio]
  calc
    _ ≤ (5/8:ℝ)^9 * 56 := by
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_add]
      exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _)
        (pow_le_one₀ (abs_nonneg _) (by linarith))).trans
        (pow_le_pow_left₀ (abs_nonneg _) p _)
    _ < 1 := by norm_num

/-- Up to 22 vertices the real terminal estimate already gives every
integer price that will be needed after enough lifts. -/
theorem terminal (hn : n ≤ 10) (bound : weight w - offset z ≤ φ^n) :
    Budget n z w := by
  intro j hj
  have h₀ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (fib j))
    (sub_nonpos.mpr bound)
  have h₁ : ψ^j * ((pairs w : ℝ) - fib n - z.toNat) < 1 := by
    refine (le_abs_self _).trans_lt ?_
    rw [abs_mul,abs_pow]
    exact (mul_le_mul_of_nonneg_left (small_discrepancy hn bound)
      (pow_nonneg (abs_nonneg _) _)).trans_lt (small_conjugate (by omega))
  have : (price j w : ℝ) < fib (j+n) + (credit j z : ℝ) + 1 := by
    linarith [residual j n z w]
  exact Nat.le_of_lt_succ (by exact_mod_cast this)

/-- Controlling the pair count and the total length suffices for all
indices. The two hypotheses are precisely the quantities in Omit (3). -/
theorem from_counts (p : pairs w ≤ fib n + z.toNat)
    (l : w.length ≤ fib (n+1) + 1) (j : ℕ) :
    price j w ≤ fib (j+n) + credit j z := by
  induction j using Nat.twoStepInduction with
  | zero => cases z <;> simpa [price,credit] using p
  | one =>
    rw [Nat.add_comm 1 n]
    rw [← count_length] at l
    cases z <;> simpa [price,credit] using l
  | more j h₀ h₁ =>
    have c : credit (j+2) z = credit j z + credit (j+1) z := by
      cases z <;> simp only [credit] <;> exact Nat.fib_add_two
    have p' : price (j+2) w = price j w + price (j+1) w := by
      unfold price
      rw [show j+2+1 = j+1+2 by omega, Nat.fib_add_two (n := j+1),
        Nat.fib_add_two (n := j)]
      ring
    rw [p',c,show j+2+n = j+n+2 by omega,Nat.fib_add_two (n := j+n)]
    rw [show j+1+n = j+n+1 by omega] at h₁
    omega

/-- Only an isolated equality at i=a=t+1 would cause a problem. -/
private theorem fib_merge (j t : ℕ) (hi : t+1 ≤ i) (ha : t+1 ≤ a)
    (h : t+2 ≤ i ∨ t+2 ≤ a) :
    fib (j+i) + fib (j+a) ≤ fib (j+(i+a-t)) := by
  rw [show j+(i+a-t) = (j+i+a-t-2)+2 by omega, Nat.fib_add_two]
  rcases h with h|h
  · rw [Nat.add_comm (fib _) (fib _)]
    exact Nat.add_le_add (Nat.fib_mono (by omega)) (Nat.fib_mono (by omega))
  · exact Nat.add_le_add (Nat.fib_mono (by omega)) (Nat.fib_mono (by omega))

private theorem pass (j k : ℕ) (hu : u.toNat ≤ (!z).toNat)
    (hw : ∃ d ∈ w, d ≠ Letter.R)
    (p : price (j+1) w ≤ fib (j+k) + credit (j+1) u) :
    price j (lift z true w) ≤ fib (j+k) + credit j z := by
  have q : credit (j+1) u ≤ credit (j+1) (!z) := by
    cases u <;> cases z <;> simp [credit] at hu ⊢
    exact Nat.fib_le_fib_succ
  have r := price_lift j z hw
  omega

/-- One large child of size i+8, and a full sibling forest of size a.
For i,a ≥ 5, with at least one ≥ 6, the saved exponent is i+a+1−4. -/
theorem broad (p : pairs w ≤ fib i + u.toNat) (l : w.length ≤ fib (i+1) + 1)
    (f : Full a v) (hi : 5 ≤ i) (ha : 5 ≤ a) (large : 11 ≤ i+a)
    (hu : u.toNat ≤ (!z).toNat) (hw : ∃ d ∈ w ++ v, d ≠ Letter.R) :
    Budget (i+a-4+1) z (lift z true (w ++ v)) := by
  intro j _
  apply pass j _ hu hw
  rw [price_append,show j+(i+a-4+1) = j+1+(i+a-4) by omega]
  have r := fib_merge (j+1) 4 hi ha (by omega)
  have q := from_counts p l (j+1)
  have s := full_price f (j+1)
  omega

/-- A bounded side forest costs at most five new vertices per lift.
t=0 is the ordinary step. At t=1 one unit of slack is recovered
from the first branching above the three shallow exceptions. -/
theorem Budget.attach (h : Budget i u w) (f : Full a v)
    {t : ℕ} (ht : t ≤ 1) (hi : t+2 ≤ i) (ha : t ≤ a) (width : a ≤ 4)
    (hu : u.toNat ≤ (!z).toNat) (hw : ∃ d ∈ w ++ v, d ≠ Letter.R) :
    Budget (i+a-t+1) z (lift z true (w ++ v)) := by
  intro j hj
  apply pass j _ hu hw
  rw [price_append,show j+(i+a-t+1) = j+1+(i+a-t) by omega]
  have q := h (j+1) (by omega)
  by_cases small : a ≤ 1
  · have zero : price (j+1) v = 0 := by simp [f.tiny small,price,pairs,singles]
    have mono : fib (j+1+i) ≤ fib (j+1+(i+a-t)) := Nat.fib_mono (by omega)
    omega
  · have r := fib_merge (j+1) t (i:=i) (by omega) (show t+1 ≤ a by omega) (.inl hi)
    have s := full_price f (j+1)
    omega

private theorem fib_growth (hn : 10 ≤ n) :
    5*n+5 ≤ fib n ∧ 7*n+19 ≤ fib (n+1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [show n.succ+1 = n+2 by omega,Nat.fib_add_two]
    omega

/-- If the children request only R, the output has no singles and
each R consumes at least one child peg. Used only above 22 vertices. -/
theorem reverse_only (hn : 11 ≤ n) (hw : ∀ d ∈ w, d = Letter.R)
    (ho : outgoing w ≤ n+11) (z : Bool) : Budget n z (lift z true w) := by
  have p : pairs w = 0 := by
    clear ho
    induction w with
    | nil => rfl
    | cons d w ih =>
      obtain ⟨rfl,h'⟩ := List.forall_mem_cons.mp hw
      exact ih h'
  have l := only_R z w hw
  have s := (lift_bounds z true w).1
  have f := fib_growth (n := n) (by omega)
  have c := count_length (lift z true w)
  intro j _
  exact from_counts (by omega) (by omega) _

/-- For a parent of n+13 vertices all small children, or one twelve-point
child with small siblings, have enough slack even without saving a pair. -/
theorem light (hn : 10 ≤ n)
    (h : Linear 2 4 7 (n+12) w ∨ (pairs w ≤ 3*n+6 ∧ w.length ≤ 5*n+9))
    (z : Bool) : Budget (n+1) z (lift z true w) := by
  have f := fib_growth hn
  have b : pairs w ≤ fib n - 1 ∧ w.length ≤ fib (n+1) - 1 := by
    rcases h with ⟨p,l,_⟩|h <;> omega
  have q := lift_bounds z true w
  have l := count_length (lift z true w)
  have step : fib (n+1+1) = fib n + fib (n+1) := Nat.fib_add_two
  have u : z.toNat ≤ 1 := by cases z <;> decide
  simp only [Bool.toNat_true] at q
  intro j _
  exact from_counts (by omega) (by omega) _

/-- The twelve-vertex child in Save6 §2 may use a hole and omit a peg.
The other children use the full-start row of Omit's table. -/
theorem twelve (hn : 10 ≤ n) (wt : weight w - offset u ≤ φ^4)
    (small : Linear 1 3 5 n v) (z : Bool) : Budget (n+1) z (lift z true (w ++ v)) := by
  have e : φ^4 = 3 * φ + 2 := by
    rw [show φ^4 = (φ^2)^2 by ring, goldenRatio_sq]
    nlinarith [goldenRatio_sq]
  have c : offset u ≤ φ := by cases u <;> simp [offset,one_lt_goldenRatio.le]
  have p : pairs w ≤ 6 := by
    by_contra! h
    have lo : (7 : ℝ) ≤ pairs w := by exact_mod_cast (show 7 ≤ pairs w by omega)
    unfold weight at wt
    linarith [mul_le_mul_of_nonneg_left lo goldenRatio_pos.le,one_lt_goldenRatio,
      Nat.cast_nonneg (α := ℝ) (singles w)]
  have l : w.length < 10 := by
    rw [← count_length]
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    unfold weight at wt
    nlinarith [goldenRatio_lt_two,one_lt_goldenRatio,Nat.cast_nonneg (α := ℝ) (pairs w)]
  apply light hn (.inr ?_)
  rw [List.length_append,(counts_append w v).1]
  obtain ⟨p',l',_⟩ := small
  omega

/-- A numerical derivation for Save6. Leaves are bounds on words from
the small-tree computations, Omit, or TreeWords. The exceptional
fifteen-vertex words use exponent 4 until attach with t=1. -/
inductive Plan : ℕ → Bool → Word → Prop where
  | short {n : ℕ} {w : Word} {z : Bool} (hn : n ≤ 10) (bound : weight w - offset z ≤ φ^n) : Plan n z w
  | broad {i a : ℕ} {w v : Word} {z u : Bool}
      (p : pairs w ≤ fib i + u.toNat) (l : w.length ≤ fib (i+1) + 1)
      (f : Full a v) (hi : 5 ≤ i) (ha : 5 ≤ a) (large : 11 ≤ i+a)
      (hu : u.toNat ≤ (!z).toNat) (hw : ∃ d ∈ w ++ v, d ≠ Letter.R) :
      Plan (i+a-4+1) z (lift z true (w ++ v))
  | reverse {n : ℕ} {w : Word} {z : Bool} (hn : 11 ≤ n) (hw : ∀ d ∈ w, d = Letter.R)
      (ho : outgoing w ≤ n+11) : Plan n z (lift z true w)
  | small {n : ℕ} {w : Word} {z : Bool} (hn : 10 ≤ n) (h : Linear 2 4 7 (n+12) w) :
      Plan (n+1) z (lift z true w)
  | twelve {n : ℕ} {w v : Word} {z u : Bool}
      (hn : 10 ≤ n) (wt : weight w - offset u ≤ φ^4) (h : Linear 1 3 5 n v) :
      Plan (n+1) z (lift z true (w ++ v))
  | attach {i a t : ℕ} {w v : Word} {z u : Bool}
      (child : Plan i u w) (f : Full a v)
      (ht : t ≤ 1) (hi : t+2 ≤ i) (ha : t ≤ a) (width : a ≤ 4)
      (hu : u.toNat ≤ (!z).toNat) (hw : ∃ d ∈ w ++ v, d ≠ Letter.R) :
      Plan (i+a-t+1) z (lift z true (w ++ v))

theorem Plan.budget (h : Plan n z w) : Budget n z w := by
  induction h with
  | short hn wt => exact terminal hn wt
  | broad p l f hi ha large hu hw => exact SaveSix.broad p l f hi ha large hu hw
  | reverse hn hw ho => exact reverse_only hn hw ho _
  | small hn h => exact light hn (.inl h) _
  | twelve hn wt h => exact SaveSix.twelve hn wt h _
  | attach _ f ht hi ha width hu hw ih => exact ih.attach f ht hi ha width hu hw

/-- Simultaneous prices for trees of size at least 53 with a Plan.
Even outward requests are charged. The constants depend only on z. -/
theorem Plan.prices {m : ℕ} (h : Plan (m-12) z w) (hm : 53 ≤ m) :
    2 * pairs w + singles w ≤ fib (m-10) + 1 + z.toNat ∧
    3 * pairs w + 2 * singles w ≤ fib (m-9) + 2 + z.toNat := by
  have q := h.budget.prices (by omega)
  rw [show m-12+2=m-10 by omega, show m-12+3=m-9 by omega] at q
  exact q

end EdgeLoss.SaveSix
