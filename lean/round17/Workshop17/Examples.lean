import Workshop17.Fibonacci
import Lean

/-!
# The first two opposite changes in the winning threshold

A proof-producing tactic shares proofs for repeated positions. Each step is an
application of a lemma below to earlier proofs. The search code is not trusted.
-/
namespace Workshop17.Nim.Examples

def Denied (size a b n d : Nat) : Prop := d ≤ size → ¬ Lose 2 a b n (2*d)

theorem illegal (size a b n d : Nat) (lt : size < d) : Denied size a b n d :=
  fun le => False.elim (Nat.not_le.mpr lt le)

theorem answered (size a b n d e : Nat) (small : e ≤ 2*d) (w : Win 2 a b n e) :
    Denied size a b n d := fun _ l => lose_iff.mp l e small w

theorem zero (a b n : Nat) : Lose 2 a b n 0 := by
  exact lose_iff.mpr fun _ le w => Nat.not_le.mpr w.1 le

theorem step (a b n d : Nat) (prev : Lose 2 a b n (d-1))
    (ha : Denied a (a-d) b n d) (hb : Denied b a (b-d) n d)
    (hn : Denied n a b (n-d) d) : Lose 2 a b n d := by
  apply lose_iff.mpr
  intro e le w
  by_cases h : e = d
  · subst e
    rcases w.2 with h | h | h
    · exact ha h.1 h.2
    · exact hb h.1 h.2
    · exact hn h.1 h.2
  · exact lose_iff.mp prev e (by omega) w

theorem lowerCap (a b n r t : Nat) (le : r ≤ t) (l : Lose 2 a b n t) : Lose 2 a b n r :=
  lose_iff.mpr fun d dr => lose_iff.mp l d (Nat.le_trans dr le)

theorem unlimited (a b n r : Nat) (l : Lose 2 a b n (max (max a b) n)) :
    Lose 2 a b n r := by
  apply lose_iff.mpr
  intro d _ w
  apply lose_iff.mp l d _ w
  rcases w.2 with h | h | h <;> have := h.1 <;> omega

theorem takeA (a b n d : Nat) (hp : 0 < d) (le : d ≤ a) (l : Lose 2 (a-d) b n (2*d)) :
    Win 2 a b n d := ⟨hp, .inl ⟨le,l⟩⟩

theorem takeB (a b n d : Nat) (hp : 0 < d) (le : d ≤ b) (l : Lose 2 a (b-d) n (2*d)) :
    Win 2 a b n d := ⟨hp, .inr (.inl ⟨le,l⟩)⟩

theorem takeN (a b n d : Nat) (hp : 0 < d) (le : d ≤ n) (l : Lose 2 a b (n-d) (2*d)) :
    Win 2 a b n d := ⟨hp, .inr (.inr ⟨le,l⟩)⟩

open Lean Elab Tactic Meta

private structure Cell where
  -- t = 0 denotes a complement. Otherwise t is the first winning size.
  t : Nat
  loss : Expr
  win : Expr
  deriving Inhabited

private def num := mkNatLit

private def leProof (a b : Nat) : Expr :=
  mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (num a) (num b)
    (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true))

private def Cell.atCap (c : Cell) (a b n r : Nat) : Expr :=
  if c.t == 0 then
    mkApp5 (mkConst ``unlimited) (num a) (num b) (num n) (num r) c.loss
  else
    mkApp7 (mkConst ``lowerCap) (num a) (num b) (num n) (num r) (num (c.t-1))
      (leProof r (c.t-1)) c.loss

private def rowIndex (B N a b n : Nat) := (a * (B+1) + b) * (N+1) + n

private def derive (table : Array Cell) (B N a b n : Nat) : Cell := Id.run do
  let mut prev := mkApp3 (mkConst ``zero) (num a) (num b) (num n)
  for d in [1:max (max a b) n + 1] do
    let mut pr := mkApp5 (mkConst ``step) (num a) (num b) (num n) (num d) prev
    for (size,x,y,z,rule) in #[(a,a-d,b,n,``takeA),(b,a,b-d,n,``takeB),(n,a,b,n-d,``takeN)] do
      let args := #[num size,num x,num y,num z,num d]
      if d > size then
        pr := mkApp pr (mkApp (mkAppN (mkConst ``illegal) args) (leProof (size+1) d))
      else
        let dst := table[rowIndex B N x y z]!
        if dst.t == 0 || dst.t > 2*d then
          return ⟨d,prev,mkApp7 (mkConst rule) (num a) (num b) (num n) (num d)
            (leProof 1 d) (leProof d size) (dst.atCap x y z (2*d))⟩
        pr := mkApp pr (mkApp3 (mkAppN (mkConst ``answered) args)
          (num dst.t) (leProof dst.t (2*d)) dst.win)
    prev := pr
  return ⟨0,prev,default⟩

private def solve (a b n : Nat) : Cell := Id.run do
  let mut table := #[]
  for x in [0:a+1] do
    for y in [0:b+1] do
      for z in [0:n+1] do
        table := table.push (derive table b n x y z)
  return table.back!

elab "prove_loss " a:num b:num n:num r:num : tactic => do
  let c := solve a.getNat b.getNat n.getNat
  let p := c.atCap a.getNat b.getNat n.getNat r.getNat
  (← getMainGoal).assign p
  replaceMainGoal []

-- In the second position a unit move can specifically be taken from the third heap.
set_option maxHeartbeats 0 in
theorem six_369 : Sole 2 6 6 369 369 := by
  apply test369.mpr
  prove_loss 6 6 369 122

set_option maxHeartbeats 0 in
theorem six_377 : Win 2 6 6 377 1 := by
  apply takeN 6 6 377 1 (by decide) (by decide)
  prove_loss 6 6 376 2

#print axioms six_369
#print axioms six_377
end Workshop17.Nim.Examples
