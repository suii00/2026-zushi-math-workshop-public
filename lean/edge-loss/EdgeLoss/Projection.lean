module

public import EdgeLoss.TreeWords

@[expose] public section

/-!
# Removing a cancelling pair before arbitrarily many lifts

We work with the signed price of PairProjection.md. Both the initial
occupancy and target of the next vertex are free at every stage.
-/

namespace EdgeLoss.Projection

open TreeWords TreeWords.Letter Real
open scoped goldenRatio

noncomputable def cost : Word → ℝ
  | [] => 0
  | F :: w => φ + cost w
  | S :: w => 1 + cost w
  | E :: w => (2 - φ) + cost w
  | R :: w => -1 + cost w

theorem cost_append (u v : Word) : cost (u ++ v) = cost u + cost v := by
  induction u with
  | nil => simp [cost]
  | cons x u ih => cases x <;> simp [cost, ih, add_assoc]

private noncomputable def excess (z o : Bool) (w : Word) : ℝ :=
  cost (lift z o w) - φ * (cost w + z.toNat - o.toNat)

private theorem excess_bound (z o : Bool) (w : Word) :
    0 ≤ excess z o w ∧ excess z o w ≤ 2 * outgoing (lift z o w) := by
  induction w generalizing o with
  | nil =>
    cases o <;> cases z <;> simp [excess,cost,lift,outgoing]
  | cons x w ih =>
    have a := ih false
    have b := ih true
    cases o <;> cases x <;>
      simp [excess,cost,lift,outgoing] at a b ⊢ <;>
      constructor <;> linarith [goldenRatio_sq]

/-- Enough slack to absorb all future reverse moves. -/
def Large (u v : Word) : Prop :=
  cost u + 2 + (2 * (outgoing u : ℝ) + 4) * φ ≤ cost v

theorem Large.lifted {u v : Word} (h : Large u v) (z o : Bool) :
    Large (lift z o u) (lift z o v) := by
  have a := (excess_bound z o u).2
  have b := (excess_bound z o v).1
  have c : (outgoing (lift z o u) : ℝ) ≤ outgoing u + (1 : ℝ) := by
    exact_mod_cast (lift_bounds z o u).2.1.trans
      (Nat.add_le_add_left (by cases o <;> decide : o.toNat ≤ 1) _)
  have d := mul_le_mul_of_nonneg_left c goldenRatio_pos.le
  have e := mul_le_mul_of_nonneg_left h goldenRatio_pos.le
  have f := congrArg (fun t : ℝ => t * outgoing u) goldenRatio_sq
  unfold excess at a b
  unfold Large
  linarith [goldenRatio_sq]

def Stable : ℕ → Word → Word → Prop
  | 0, u, v => cost u ≤ cost v
  | k + 1, u, v => ∀ z o, Stable k (lift z o u) (lift z o v)

theorem Large.stable {u v : Word} (h : Large u v) (k : ℕ) : Stable k u v := by
  induction k generalizing u v with
  | zero =>
    change cost u ≤ cost v
    unfold Large at h
    have a : 0 ≤ (2 * (outgoing u : ℝ) + 4) * φ := by
      have := goldenRatio_pos
      positivity
    linarith
  | succ k ih => exact fun z o => ih (h.lifted z o)

private def afterWord : Bool → Word → Bool
  | o, [] => o
  | _, R :: w => afterWord true w
  | _, _ :: w => afterWord false w

private def beforeWord (z : Bool) : Word → Bool
  | [] => z
  | R :: _ => false
  | _ :: _ => true

private theorem left (z o : Bool) (p w : Word) :
    lift z o (p ++ w) = lift (afterWord o p) o p ++ lift z (afterWord o p) w := by
  induction p generalizing o with
  | nil => simp [afterWord,lift]
  | cons x p ih =>
    cases x <;> cases o <;> simp [afterWord,lift,ih]

private theorem right (z o : Bool) (w s : Word) :
    lift z o (w ++ s) = lift (beforeWord z s) o w ++ lift z (beforeWord z s) s := by
  induction w generalizing o with
  | nil =>
    cases s with
    | nil => cases z <;> cases o <;> simp [beforeWord,lift]
    | cons x s => cases x <;> cases o <;> simp [beforeWord,lift]
  | cons x w ih =>
    cases x <;> cases o <;> simp [lift,ih]

/-- Untouched context supplies the same two boundary bits in both words. -/
theorem Stable.frame {k : ℕ} {u v : Word} (h : Stable k u v) (p s : Word) :
    Stable k (p ++ u ++ s) (p ++ v ++ s) := by
  induction k generalizing u v p s with
  | zero =>
    simp only [Stable,cost_append] at h ⊢
    linarith
  | succ k ih =>
    intro z o
    rw [List.append_assoc, List.append_assoc, left, left z o p (v ++ s),
      right z _ u s, right z _ v s, ← List.append_assoc, ← List.append_assoc]
    exact ih (h _ _) _ _

/-! Arithmetic certificates. The two evaluations bracket φ. -/

private def atRate (p q : ℤ) : Word → ℤ
  | [] => 0
  | F :: w => p + atRate p q w
  | S :: w => q + atRate p q w
  | E :: w => 2*q - p + atRate p q w
  | R :: w => -q + atRate p q w

private theorem prices (w : Word) :
    cost w = (13-8*φ) * atRate 8 5 w + (5*φ-8) * atRate 13 8 w := by
  induction w with
  | nil => simp [cost,atRate]
  | cons x w ih => cases x <;> simp [cost,ih,atRate] <;> ring

private theorem bracket : 0 ≤ 13-8*φ ∧ 0 ≤ 5*φ-8 := by
  have p := one_lt_goldenRatio
  have e := goldenRatio_sq
  constructor
  · by_contra! h
    nlinarith
  · by_contra! h
    nlinarith

private def test (u v : Word) (a b : ℕ) : Bool :=
  decide (atRate 8 5 u + 5*a + 8*b ≤ atRate 8 5 v ∧
          atRate 13 8 u + 8*a + 13*b ≤ atRate 13 8 v)

private theorem sound {u v : Word} {a b : ℕ} (h : test u v a b) :
    cost u + a + b * φ ≤ cost v := by
  simp only [test,decide_eq_true_eq] at h
  have x : (atRate 8 5 u : ℝ) + 5*a + 8*b ≤ atRate 8 5 v := by exact_mod_cast h.1
  have y : (atRate 13 8 u : ℝ) + 8*a + 13*b ≤ atRate 13 8 v := by exact_mod_cast h.2
  rw [prices,prices v]
  linarith [mul_le_mul_of_nonneg_left x bracket.1, mul_le_mul_of_nonneg_left y bracket.2]

abbrev Row := Word × Word

private def strip : Word → Word → Word × Row
  | x :: u, y :: v =>
    if x = y then
      let a := strip u v
      (x :: a.1, a.2)
    else ([],x :: u,y :: v)
  | u, v => ([],u,v)

private def next (t : List Row) (u v : Word) : Bool :=
  let a := strip u v
  let b := strip a.2.1.reverse a.2.2.reverse
  let x := b.2.1.reverse
  let y := b.2.2.reverse
  decide (u = a.1 ++ x ++ b.1.reverse ∧ v = a.1 ++ y ++ b.1.reverse) &&
  (test x y 2 (2*outgoing x+4) || decide ((x,y) ∈ t))

private theorem next_sound {t : List Row} {k : ℕ} {u v : Word} (h : next t u v)
    (ih : ∀ r ∈ t, Stable k r.1 r.2) : Stable k u v := by
  let a := strip u v
  let b := strip a.2.1.reverse a.2.2.reverse
  let x := b.2.1.reverse
  let y := b.2.2.reverse
  have hh : (u = a.1 ++ x ++ b.1.reverse ∧ v = a.1 ++ y ++ b.1.reverse) ∧
      (test x y 2 (2*outgoing x+4) = true ∨ (x,y) ∈ t) := by
    simpa only [next,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] using h
  rw [hh.1.1,hh.1.2]
  apply Stable.frame
  rcases hh.2 with big | mem
  · have g : Large x y := by simpa [Large] using sound big
    exact g.stable _
  · exact ih (x,y) mem

private def check (t : List Row) (r : Row) : Bool :=
  test r.1 r.2 0 0 && decide (∀ z o : Bool, next t (lift z o r.1) (lift z o r.2) = true)

private theorem table_sound (t : List Row) (h : t.all (check t)) (k : ℕ) :
    ∀ r ∈ t, Stable k r.1 r.2 := by
  have f := List.all_eq_true.mp h
  induction k with
  | zero =>
    intro r hr
    have b := (Bool.and_eq_true _ _ |>.mp (f r hr)).1
    simpa [Stable] using sound b
  | succ k ih =>
    intro r hr z o
    have b := (Bool.and_eq_true _ _ |>.mp (f r hr)).2
    exact next_sound (of_decide_eq_true b z o) ih

private def rows : List Row :=
  [([],[F,E]),
   ([],[E,F]),
   ([],[S,F,R,F]),
   ([],[F,S,F,R]),
   ([E],[S,F,R]),
   ([],[R,F,S,F]),
   ([],[F,R,F,S]),
   ([E],[R,F,S]),
   ([],[F,S,S,F]),
   ([],[F,F,S,S]),
   ([E],[F,S,S]),
   ([],[S,F,F,S]),
   ([],[F,S,F,F,S,E]),
   ([R,F],[F,S]),
   ([R],[F,S,E]),
   ([],[E,S,F,F,S,F]),
   ([],[S,S,F,F]),
   ([E],[S,S,F]),
   ([F,R],[S,F]),
   ([R],[E,S,F]),
   ([E],[S,F,F,F,S]),
   ([E],[S,F,S,F,F]),
   ([R],[S,F,F]),
   ([E],[F,S,F,S,F]),
   ([E],[S,F,F,S,F,S,F,F,R]),
   ([S],[F,S,F]),
   ([E,S],[S,F]),
   ([],[F,S,F,F,R,F]),
   ([E],[F,S,F,F,R]),
   ([E],[S,F,F,R,F]),
   ([E,E],[S,F,F,R]),
   ([E],[R,F,F,S,F,S,F,F,S]),
   ([E],[F,F,S,F,S]),
   ([R],[F,F,S]),
   ([S,E],[F,S]),
   ([],[F,R,F,F,S,F]),
   ([E],[F,R,F,F,S]),
   ([E],[R,F,F,S,F]),
   ([E,E],[R,F,F,S]),
   ([R],[F,S,F,S,F,S,F]),
   ([R],[F,S,F,F,S,F,S]),
   ([E,E],[F,S,F,S]),
   ([R],[S,F,F,S,F,F,S]),
   ([E],[S,F,F,S,F,S,S]),
   ([R,F],[S,F,F,S,F,S]),
   ([R],[S,F,F,S,F,S,E]),
   ([R],[F,S,F,S,S]),
   ([R,F,R,F],[F,S,F,S]),
   ([R,F,R],[F,S,F,S,E]),
   ([R],[S,F,S,F,F,S,F]),
   ([E,E],[S,F,S,F]),
   ([E],[S,S,F,S,F,F,S]),
   ([R],[S,S,F,S,F]),
   ([F,R],[S,F,S,F,F,S]),
   ([R],[E,S,F,S,F,F,S]),
   ([F,R,F,R],[S,F,S,F]),
   ([R,F,R],[E,S,F,S,F]),
   ([E,E],[S,F,F,S,F,F,S,F,F,S]),
   ([E,E],[S,F,F,S,F,S,F,F,S,F]),
   ([R,F,R],[S,F,F,S,F]),
   ([E,E],[F,S,F,S,F,F,S,F,S,F]),
   ([E,S],[F,S,F,S,F,F,S,F]),
   ([E,E],[F,S,F,S,F,F,S,F,F,R]),
   ([E],[F,S,F,F,S,F,F]),
   ([E],[S,F,F,S,F,F,F]),
   ([E,E],[S,F,F,S,F,F]),
   ([S,S],[F,S,F,F,S,F]),
   ([E,S,S],[S,F,F,S,F]),
   ([S,E],[F,S,F,F,S,F,F,R]),
   ([E,S],[S,F,F,S,F,F,R,F]),
   ([E,S,E],[S,F,F,S,F,F,R]),
   ([E,E],[F,S,F,F,S,F,S,F,F,S]),
   ([R,F,R],[F,S,F,F,S]),
   ([E],[F,F,F,S,F,F,S]),
   ([E],[F,F,S,F,F,S,F]),
   ([E,E],[F,F,S,F,F,S]),
   ([S,E],[F,S,F,F,S,F,S,F]),
   ([E,E],[R,F,F,S,F,F,S,F,S,F]),
   ([S,S,E],[F,S,F,F,S]),
   ([S,E],[F,R,F,F,S,F,F,S]),
   ([E,S],[R,F,F,S,F,F,S,F]),
   ([E,S,E],[R,F,F,S,F,F,S]),
   ([S,E],[F,F,S,F,S,F,F,S]),
   ([E,S,E],[F,S,F,S,F,F,S]),
   ([R,F,R],[F,S,F,S,F,F,S,F,S]),
   ([R,F,F],[F,S,F,S,F,F,S]),
   ([R,F,F,R,F],[F,S,F,S,F,F,S,F,S]),
   ([R,F,F,R],[F,S,F,S,F,F,S,F,S,E]),
   ([E,S],[S,F,F,S,F,S,F,F]),
   ([E,S,E],[S,F,F,S,F,S,F]),
   ([R,F,R],[S,F,S,F,F,S,F,S,F]),
   ([F,F,R],[S,F,F,S,F,S,F]),
   ([F,R,F,F,R],[S,F,S,F,F,S,F,S,F]),
   ([R,F,F,R],[E,S,F,S,F,F,S,F,S,F]),
   ([R,F,F,R],[S,F,F,S,F,F,S,F,S,F]),
   ([E,S,F,S],[S,F,F,S,F,F,S,F,S,F]),
   ([E,S,F,S,E],[S,F,F,S,F,F,S,F,S,F,F,S,F,F,R]),
   ([R,F,F,R],[F,S,F,S,F,F,S,F,F,S]),
   ([S,F,S,E],[F,S,F,S,F,F,S,F,F,S]),
   ([E,S,F,S,E],[R,F,F,S,F,F,S,F,S,F,F,S,F,F,S])]

-- Check all branches by kernel reduction, including the common
-- prefixes and suffixes which we remove from the next two words.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem checked : rows.all (check rows) = true := by decide +kernel

/-- At any position, either cancelling pair can be removed without
raising the signed price after any number of further lifts. -/
theorem remove_pair (k : ℕ) (p s : Word) :
    Stable k (p ++ s) (p ++ [F,E] ++ s) ∧
    Stable k (p ++ s) (p ++ [E,F] ++ s) := by
  have a : Stable k [] [F,E] :=
    table_sound rows checked k ([],[F,E]) (by decide +kernel)
  have b : Stable k [] [E,F] :=
    table_sound rows checked k ([],[E,F]) (by decide +kernel)
  simpa only [List.append_nil] using And.intro (a.frame p s) (b.frame p s)

end EdgeLoss.Projection
