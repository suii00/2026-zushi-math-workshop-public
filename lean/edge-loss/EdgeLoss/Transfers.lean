module

public import EdgeLoss.SaveSix
public import EdgeLoss.TreeLift

@[expose] public section

/-!
# Passing a peg between siblings

Replacing an F and an E by a single internal move saves two requests.
Inserting an R between consuming letters saves a pair of root adjustments.
-/

namespace EdgeLoss.Transfers

open TreeWords TreeWords.Letter SaveSix Real
open scoped goldenRatio

private theorem weight_append (u v : Word) : weight (u ++ v) = weight u + weight v := by
  obtain ⟨p,s,_⟩ := counts_append u v
  simp only [weight,p,s,Nat.cast_add]
  ring

private theorem by_count (z : Bool) (w : Word) (k : ℕ)
    (h : pairs (lift z true w) + k ≤ w.length + z.toNat) :
    weight (lift z true w) ≤ φ * (weight w + z.toNat - k) := by
  rw [← count_length] at h
  have q : (pairs (lift z true w) : ℝ) + k ≤ pairs w + (singles w : ℝ) + z.toNat := by
    exact_mod_cast h
  have b := mul_le_mul_of_nonneg_left q goldenRatio_pos.le
  have e := congrArg (fun t : ℝ => t * pairs w) goldenRatio_sq
  unfold weight
  rw [(lift_bounds z true w).1]
  linarith

/-- Match the sibling's initial E with an F after the prefix.
The internal jump consumes the parent once, just as an S would. -/
theorem transfer_E (z : Bool) {w : Word} (hw : Ready w) (v t : Word) :
    let u := w ++ S :: (v ++ t)
    Ready (lift z true u) ∧
    weight (lift z true u) ≤
      φ * (weight (w ++ Letter.F :: v) + weight (E :: t) - (2*φ-1) + z.toNat - 1) := by
  dsimp only
  refine ⟨(hw.append _).lift z, ?_⟩
  have h := save_pair z true (w ++ S :: (v ++ t)) ⟨S, by simp, by decide⟩
  have p := by_count z _ 1 h
  have e : weight (w ++ S :: (v ++ t)) =
      weight (w ++ Letter.F :: v) + weight (E :: t) - (2*φ-1) := by
    rw [weight_append,weight_append]
    obtain ⟨p',s',_⟩ := counts_append v t
    simp only [weight,pairs,singles,p',s',Nat.cast_add,Nat.cast_one]
    ring
  rw [e] at p
  simpa using p

/-- Insert an R immediately after a ready prefix. A later F ensures
that the inserted R is in a run touching neither end of the word. -/
theorem transfer_R (z : Bool) {a b : Letter} (hw : Ready [a,b]) (w v t : Word) :
    let u := a :: b :: R :: (w ++ Letter.F :: (v ++ t))
    Ready (lift z true u) ∧
    weight (lift z true u) ≤
      φ * (weight (a :: b :: (w ++ Letter.F :: v)) + weight (R :: t) - 2 + z.toNat - 1) := by
  dsimp only
  refine ⟨(hw.append _).lift z, ?_⟩
  have h := save_pair z true (w ++ Letter.F :: (v ++ t)) ⟨Letter.F, by simp, by decide⟩
  have p := by_count z (a :: b :: R :: (w ++ Letter.F :: (v ++ t))) 3 (by
    cases hw <;> simp [lift,pairs] at h ⊢ <;> omega)
  have e : weight (a :: b :: R :: (w ++ Letter.F :: (v ++ t))) =
      weight (a :: b :: (w ++ Letter.F :: v)) + weight (R :: t) := by
    obtain ⟨p',s',_⟩ := counts_append w (Letter.F :: (v ++ t))
    obtain ⟨q',r',_⟩ := counts_append w (Letter.F :: v)
    obtain ⟨f',g',_⟩ := counts_append v t
    cases hw <;>
      simp only [weight,pairs,singles,p',s',q',r',f',g',Nat.cast_add,Nat.cast_one] <;> ring
  rw [e] at p
  push_cast at p
  linarith

/-- Mark disjoint adjacent R/non-R pairs after the initial prefix.
Each mark accounts for a separate internal run of R letters. -/
inductive Credits : Word → ℕ → Prop
  | nil : Credits [] 0
  | keep {w : Word} {k : ℕ} (a : Letter) (h : Credits w k) : Credits (a :: w) k
  | mark {w : Word} {k : ℕ} (a : Letter) (ha : a ≠ R) (h : Credits w k) :
      Credits (R :: a :: w) (k+1)

theorem Credits.count {w : Word} {k : ℕ} (h : Credits w k) (z o : Bool) :
    pairs (lift z o w) + 2*k ≤ w.length + z.toNat + o.toNat := by
  induction h generalizing o with
  | nil => simpa using (lift_bounds z o []).2.2
  | keep a h ih =>
    have h₀ := ih false
    have h₁ := ih true
    simp at h₀ h₁
    cases a <;> cases o <;> simp [lift,pairs] <;> omega
  | mark a ha h ih =>
    have h₀ := ih false
    simp at h₀
    cases a <;> cases o <;> simp_all [lift,pairs] <;> omega

/-- The first two consuming requests pay for the initial setup. Every
marked pair later in the word then saves two parent requests. -/
theorem Credits.saving {w : Word} {k : ℕ} (h : Credits w k)
    {a b : Letter} (head : Ready [a,b]) (z : Bool) :
    Ready (lift z true (a :: b :: w)) ∧
    weight (lift z true (a :: b :: w)) ≤
      φ * (weight (a :: b :: w) + z.toNat - (1 + 2*(k : ℝ))) := by
  refine ⟨(head.append w).lift z, ?_⟩
  have h₀ := h.count z false
  have p := by_count z (a :: b :: w) (1+2*k) (by
    cases head <;> simp [lift,pairs] at h₀ ⊢ <;> omega)
  push_cast at p
  exact p

end EdgeLoss.Transfers

namespace EdgeLoss.TreeReplay

open Finset Relation Sum TreeWords

variable {V : Type} {H : SimpleGraph (V ⊕ Unit)} {P Q D : Finset V} {w t : Word}

/-- Concatenate partial plays on the same forest. -/
theorem Children.seq (h : Children H P Q w) (k : Children H Q D t) :
    Children H P D (w ++ t) := by
  intro W d G S T o z inc supply
  have split : ∀ (v : Word) (e : Bool), ∃ a, TreeWords.lift z e (v ++ t) =
      TreeWords.lift a e v ++ TreeWords.lift z a t := by
    intro v
    induction v with
    | nil => exact fun e => ⟨e, by simp [TreeWords.lift]⟩
    | cons l v ih =>
      intro e
      obtain ⟨a,eq⟩ := ih (decide (l = .R))
      refine ⟨a,?_⟩
      cases l <;> simp [TreeWords.lift] at eq ⊢ <;> rw [eq]
  obtain ⟨a,e⟩ := split w o
  rw [e] at supply
  obtain ⟨U,p,q⟩ := supply.split
  exact (h (o := o) (z := a) inc p).trans (k (o := a) (z := z) inc q)

/-- A peg on y jumps into the hole x across their common parent.
From the parent's perspective the move consumes one peg just as S does. -/
theorem Children.sibling [DecidableEq V] {x y : V}
    (hx : H.Adj (inl x) (inr ())) (hy : H.Adj (inl y) (inr ()))
    (px : x ∉ P) (py : y ∈ P) :
    Children H P (insert x (P.erase y)) [.S] := by
  intro W d G S T o z inc supply
  rw [show TreeWords.lift z o [.S] =
    TreeWords.lift true o [] ++ TreeWords.lift z false [] by cases o <;> rfl] at supply
  obtain ⟨U,p,q⟩ := supply.split
  have edge : G.Adj (inl y) (inr (inl ())) := inc hy
  have left := supply_lift edge p
  have right := supply_lift edge q
  rw [Supply] at left right
  apply (exterior P left).trans
  apply (exterior (insert x (P.erase y)) right).head
  refine ⟨inl y, inr (inl ()), inl x, edge, (inc hx).symm,
    by simp [py], by simp [crown, rootBoard], by simp [px], ?_⟩
  ext v
  rcases v with v | (v | v) <;> simp [crown, rootBoard]

open scoped goldenRatio

/-- Given the two partial plays bracketing the handoff, use the single
sibling jump and bound the total demand at the parent. -/
theorem Children.transfer_E [DecidableEq V] {x y : V} {v : Word}
    (hx : H.Adj (inl x) (inr ())) (hy : H.Adj (inl y) (inr ()))
    (px : x ∉ Q) (py : y ∈ Q) (hw : Ready w) (z : Bool)
    (before : Children H P Q w)
    (after : Children H (insert x (Q.erase y)) D (v ++ t)) :
    ∃ u : Word, Ready u ∧
      Realizes H (inr ()) (P.disjSum (rootBoard true)) (D.disjSum (rootBoard z)) u ∧
      SaveSix.weight u ≤ φ * (SaveSix.weight (w ++ Letter.F :: v) +
        SaveSix.weight (Letter.E :: t) - (2*φ-1) + z.toNat - 1) := by
  have step : Children H Q (insert x (Q.erase y)) [.S] := Children.sibling hx hy px py
  have h : Children H P D (w ++ .S :: (v ++ t)) := before.seq (step.seq after)
  obtain ⟨r,b⟩ := Transfers.transfer_E z hw v t
  exact ⟨_,r,h.lift z true,b⟩

end EdgeLoss.TreeReplay
