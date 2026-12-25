module

public import EdgeLoss.MatchedGain

@[expose] public section

/-!
# From local bounds to a fixed-hole bound

Multisets count repeated child tables separately. Only an odd non-leaf
needs to keep a child to force a visit to its root. The second theorem
transfers two scores reached from the same hole to the original board.
-/

namespace EdgeLoss.PairClosure

open Multiset

variable {A : Type} (loop : Multiset A → Prop)

/-- The triple test is only needed when no proper nonempty part closes. -/
def Hard (a b c : A) : Prop :=
  ¬ loop {a} ∧ ¬ loop {b} ∧ ¬ loop {c} ∧
  ¬ loop ({a} + {b}) ∧ ¬ loop ({a} + {c}) ∧ ¬ loop ({b} + {c})

/-- `r = 1` for an odd non-leaf and `r = 0` for a free root
or a parent that already has a designated odd child. -/
structure Rules (r : ℕ) (ok : Multiset A → Prop) : Prop where
  small : r ≤ 1
  empty : r = 0 → ok 0
  one (a : A) : (r = 0 → ¬ loop {a}) → ok {a}
  two (a b : A) : ¬ loop {a} → ¬ loop {b} →
    (r = 0 → ¬ loop ({a} + {b})) → ok ({a} + {b})
  three (a b c : A) : Hard loop a b c →
    (r = 1 → ok ({a} + {b} + {c})) ∧ loop ({a} + {b} + {c})
  restore (l t : Multiset A) : 0 < l.card → l.card ≤ 3 →
    loop l → r ≤ t.card → ok t → ok (l + t)

variable {loop} {r : ℕ} {ok : Multiset A → Prop}

private theorem split (m : Multiset A) : m = 0 ∨ ∃ a t, m = {a} + t := by
  induction m using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons a t _ => exact Or.inr ⟨a, t, (singleton_add a t).symm⟩

theorem Rules.all (p : Rules loop r ok) (m : Multiset A) (hr : r ≤ m.card) :
    ok m := by
  induction m using Multiset.strongInductionOn with
  | _ m ih =>
    by_cases red : ∃ l t : Multiset A, m = l + t ∧ 0 < l.card ∧
        l.card ≤ 3 ∧ loop l ∧ r ≤ t.card
    · obtain ⟨l, t, rfl, pos, cap, cl, keep⟩ := red
      exact p.restore l t pos cap cl keep (ih t (by
        have : (0 : Multiset A) < l := by
          simp only [lt_iff_le_not_ge, zero_le, true_and]
          intro h
          have e := le_antisymm h (zero_le l)
          simp [e] at pos
        simpa using add_lt_add_left this t) keep)
    have block (l t : Multiset A) (eq : m = l + t) (pos : 0 < l.card)
        (cap : l.card ≤ 3) (keep : r ≤ t.card) : ¬ loop l :=
      fun h => red ⟨l,t,eq,pos,cap,h,keep⟩
    have small := p.small
    rcases split m with rfl | ⟨a,t,rfl⟩
    · exact p.empty (by simp at hr; exact hr)
    rcases split t with rfl | ⟨b,t,rfl⟩
    · rw [add_zero]
      exact p.one a (fun e => block {a} 0 rfl (by simp) (by simp) (by simp [e]))
    have na := block {a} ({b}+t) rfl (by simp) (by simp) (by simp; omega)
    have nb := block {b} ({a}+t) (by ac_rfl) (by simp) (by simp) (by simp; omega)
    rcases split t with rfl | ⟨c,t,rfl⟩
    · rw [add_zero]
      exact p.two a b na nb (fun e => block ({a}+{b}) 0 (by ac_rfl)
        (by simp) (by simp) (by simp [e]))
    have hard : Hard loop a b c :=
      ⟨na,nb,
       block {c} ({a}+{b}+t) (by ac_rfl) (by simp) (by simp) (by simp; omega),
       block ({a}+{b}) ({c}+t) (by ac_rfl) (by simp) (by simp) (by simp; omega),
       block ({a}+{c}) ({b}+t) (by ac_rfl) (by simp) (by simp) (by simp; omega),
       block ({b}+{c}) ({a}+t) (by ac_rfl) (by simp) (by simp) (by simp; omega)⟩
    obtain ⟨base,cycle⟩ := p.three a b c hard
    have few : t.card < r := by
      by_contra! ge
      exact block ({a}+{b}+{c}) t (by ac_rfl) (by simp) (by simp) ge cycle
    have zero := card_eq_zero.mp (show t.card = 0 by omega)
    rw [zero,add_zero,← add_assoc]
    exact base (by omega)

end EdgeLoss.PairClosure

namespace EdgeLoss.PairClosure
open Finset Relation EdgeLoss.Complement
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {h : Fin n}
  {S X Y P L J Q K R : Finset (Fin n)}

/-- A score witness includes an actual partial play starting at h. -/
structure Witness (G : SimpleGraph (Fin n)) (h : Fin n)
    (S P L J : Finset (Fin n)) : Prop where
  inside : P ⊆ S
  outside : L ∪ J ⊆ Sᶜ
  disjoint : Disjoint L J
  assigned : Assigned G S P L
  play : ReflTransGen (Jump G) (univ.erase h) (P ∪ L ∪ J)

/-- Transfer two witnesses from opposite colour classes. The hypothesis
on the sum allows a loss d for a prescribed hole. -/
theorem same_hole {ν d : ℕ}
    (hx : G.IsIndepSet (↑(S \ X) : Set (Fin n)))
    (hy : G.IsIndepSet (↑(Sᶜ \ Y) : Set (Fin n)))
    (a : Witness G h S P L J) (b : Witness G h Sᶜ Q K R)
    (sum : ν + J.card + R.card ≤ P.card + Q.card + d) :
    ν ≤ 2 * withHole G h + d + 4*(X.card+Y.card) := by
  have u := covered_score hx hy a.inside a.outside a.disjoint a.assigned a.play
  have hx' : G.IsIndepSet (↑(Sᶜᶜ \ X) : Set (Fin n)) := by simpa using hx
  have v := covered_score hy hx' b.inside b.outside b.disjoint b.assigned b.play
  omega

/-- Arithmetic consequence of the score, cover and independence bounds.
Use (d, bonus) = (1, 0) for any prescribed hole and (0, 1) for free choice. -/
theorem near_bipartite {ν t f d α bonus : ℕ}
    (score : ν ≤ 2*f + d + 4*t) (cover : n ≤ α + ν + t)
    (general : 2*α + bonus ≤ f + n) :
    α + bonus ≤ 3*f + d + 5*t := by omega

end EdgeLoss.PairClosure
