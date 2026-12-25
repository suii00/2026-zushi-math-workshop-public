module

public import EdgeLoss.TreeWords

@[expose] public section

/-!
# A linear error estimate for arbitrary lifted request words

The number of outward requests corrects both signs of the local
Fibonacci error. It suffices to bound the lengths of the initial
words before arbitrary concatenations and lifts.
-/

noncomputable section
namespace EdgeLoss.TreeWords

open Real
open scoped goldenRatio

variable {w v : Word} {m n : ℕ}

/-- Exact balance of the root, with o the initial occupancy. -/
theorem balance (z o : Bool) (w : Word) :
    pairs (lift z o w) + o.toNat + 2*outgoing w =
      w.length + z.toNat + 2*outgoing (lift z o w) := by
  induction w generalizing o with
  | nil => cases z <;> cases o <;> decide
  | cons a w ih =>
    have h₀ := ih false
    have h₁ := ih true
    simp at h₀ h₁
    cases a <;> cases o <;> simp [lift,pairs,outgoing] <;> omega

private theorem out_length (w : Word) : outgoing w ≤ w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [outgoing] <;> omega

private theorem lift_error (z o : Bool) (w : Word) :
    pairs (lift z o w) ≤ w.length + 1 := by
  have u : z.toNat ≤ 1 := by cases z <;> decide
  cases o with
  | false =>
    have h := (lift_bounds z false w).2.2
    simp at h
    omega
  | true =>
    by_cases h : ∀ d ∈ w, d = Letter.R
    · exact (only_R z w h).trans (Nat.add_le_add_right (out_length w) _)
    push Not at h
    have p := save_pair z true w h
    omega

def skew (w : Word) : ℝ := |(pairs w : ℝ) - φ * singles w| + 2*outgoing w

theorem skew_append (w v : Word) : skew (w ++ v) ≤ skew w + skew v := by
  obtain ⟨p,s,b⟩ := counts_append w v
  unfold skew
  rw [p,s,b]
  push_cast
  rw [show (pairs w : ℝ) + pairs v - φ * ((singles w : ℝ) + singles v) =
    (pairs w - φ * singles w) + (pairs v - φ * singles v) by ring]
  linarith [abs_add_le ((pairs w : ℝ) - φ * singles w) (pairs v - φ * singles v)]

/-- A vertex costs at most three, even without a prefix condition
and even if this vertex starts empty. -/
theorem skew_lift (z o : Bool) (w : Word) : skew (lift z o w) ≤ skew w + 3 := by
  have t : o.toNat ≤ 1 := by cases o <;> decide
  have r := balance z o w
  have s := (lift_bounds z o w).2.1
  have a : |(pairs (lift z o w) : ℝ) - w.length| + 2*outgoing (lift z o w) ≤
      2*(outgoing w : ℝ) + 3 := by
    rw [← le_sub_iff_add_le,abs_le]
    have e : (pairs (lift z o w) : ℝ) + o.toNat + 2*outgoing w =
        w.length + (z.toNat : ℝ) + 2*outgoing (lift z o w) := by exact_mod_cast r
    have f : (outgoing (lift z o w) : ℝ) ≤ outgoing w + (o.toNat : ℝ) := by exact_mod_cast s
    have g : (pairs (lift z o w) : ℝ) ≤ w.length + (1 : ℝ) := by exact_mod_cast lift_error z o w
    have b : (o.toNat : ℝ) ≤ 1 := by exact_mod_cast t
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) z.toNat]
  let d := (pairs w : ℝ) - φ * singles w
  have e : (pairs (lift z o w) : ℝ) - φ * singles (lift z o w) =
      ψ*d + (pairs (lift z o w) - (w.length : ℝ)) := by
    rw [(lift_bounds z o w).1, ← count_length, ← one_sub_goldenConj]
    push_cast
    unfold d
    linarith [congrArg (fun t : ℝ => t * singles w) goldenRatio_sq]
  have h : |ψ*d| ≤ |d| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
      ⟨neg_one_lt_goldenConj.le, goldenConj_neg.le.trans zero_le_one⟩)
  unfold skew
  rw [e]
  linarith [abs_add_le (ψ*d) (pairs (lift z o w) - (w.length : ℝ))]

/-- A numerical description of a forest built from arbitrary short
words by joining forests and adding roots. -/
inductive Lifted (k : ℕ) : ℕ → Word → Prop where
  | leaf {n : ℕ} {w : Word} (len : w.length ≤ k*n) : Lifted k n w
  | join {m n : ℕ} {w v : Word} (l : Lifted k m w) (r : Lifted k n v) :
      Lifted k (m+n) (w ++ v)
  | lift {n : ℕ} {w : Word} (z o : Bool) (h : Lifted k n w) :
      Lifted k (n+1) (TreeWords.lift z o w)

theorem Lifted.linear {k : ℕ} (h : Lifted k n w) (hk : 1 ≤ k) :
    |(pairs w : ℝ) - φ * singles w| + 2*outgoing w ≤ 4*(k : ℝ)*n := by
  change skew w ≤ _
  induction h with
  | @leaf n w len =>
    have p : (pairs w : ℝ) + singles w ≤ (k : ℝ)*n := by
      rw [← count_length] at len
      exact_mod_cast len
    have b : (outgoing w : ℝ) ≤ (k : ℝ)*n := by exact_mod_cast (out_length w).trans len
    unfold skew
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> nlinarith [goldenRatio_lt_two, goldenRatio_pos,
      Nat.cast_nonneg (α := ℝ) (pairs w), Nat.cast_nonneg (α := ℝ) (singles w)]
  | @join m n w v _ _ ih₁ ih₂ =>
    push_cast
    linarith [skew_append w v]
  | @lift n w z o _ ih =>
    push_cast
    have bound : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [skew_lift z o w]

end EdgeLoss.TreeWords
