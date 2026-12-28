import EdgeLoss.StrictThird

namespace Marks29

open EdgeLoss EdgeLoss.StrictThird SimpleGraph Finset
open scoped Classical

/-- 根を指定しない。指定した集合上は何度でも無料で変えられる。 -/
inductive Word {V : Type} (G : SimpleGraph V) (S : Set V) :
    Finset V → Finset V → ℕ → Prop
  | change {p q : Finset V} (h : ∀ a, a ∉ S → (a ∈ p ↔ a ∈ q)) :
       Word G S p q 0
  | jump {p q : Finset V} (h : Jump G p q) : Word G S p q 1
  | append {p q r : Finset V} {i j : ℕ}
      (a : Word G S p q i) (b : Word G S q r j) : Word G S p r (i+j)
  | mono {p q : Finset V} {i j : ℕ} (a : Word G S p q i) (h : i ≤ j) :
       Word G S p q j

variable {V : Type} {G : SimpleGraph V} {x w : V} {S : Set V}
         {p q A : Finset V} {k : ℕ}

/-- x,w を自由に変えられれば、任意の根操作を費用以下の通常手で代行できる。 -/
theorem simulate (adj : G.Adj x w) (hx : x ∈ S) (hw : w ∈ S)
    (play : Play G A x p q k) : Word G S p q k := by
  induction play with
  | nil => exact .change (by simp)
  | jump h _ => exact .jump h
  | fill =>
    apply Word.change
    intro a ha
    simp [show a ≠ x by grind]
  | clear =>
    refine Word.mono (i:=0) (Word.change ?_) (by decide)
    intro a ha
    simp [show a ≠ x by grind]
  | @pair p y edge h hy =>
    by_cases hys : y ∈ S
    · refine Word.mono (i:=0) (Word.change ?_) (by decide)
      intro a ha
      simp [show a ≠ x by grind, show a ≠ y by grind]
    have ne : y ≠ w := by grind
    let r := p.erase w
    let t := insert w ((r.erase y).erase x)
    have step : Jump G r t :=
      ⟨y,x,w,edge.symm,adj,by simp [r,ne,hy],by simp [r,adj.ne,h],by simp [r],rfl⟩
    refine Word.append (i:=0) (j:=1) (Word.change ?_) (Word.append (i:=1) (j:=0)
      (Word.jump step) (Word.change ?_))
    all_goals
      intro a ha
      simp [r,t, show a ≠ x by grind, show a ≠ w by grind]
  | @slide p y edge h hy _ =>
    by_cases hys : y ∈ S
    · refine Word.mono (i:=0) (Word.change ?_) (by decide)
      intro a ha
      simp [show a ≠ x by grind, show a ≠ y by grind]
    have ne : y ≠ w := by grind
    let r := insert w p
    let t := insert y ((r.erase w).erase x)
    have step : Jump G r t :=
      ⟨w,x,y,adj.symm,edge,by simp [r],by simp [r,h],by simp [r,hy,ne],rfl⟩
    refine Word.append (i:=0) (j:=1) (Word.change ?_) (Word.append (i:=1) (j:=0)
      (Word.jump step) (Word.change ?_))
    all_goals
      intro a ha
      simp [r,t, show a ≠ x by grind, show a ≠ w by grind]
  | append _ _ h₁ h₂ => exact .append h₁ h₂

/-- 各腕で成り立つ違反の下界を合計。触れた腕ごとに全費用を放棄してよい。 -/
theorem survive (p m a t ε n k j : ℕ) (points : n = p*a + j) (live : 0 < a)
    (loss : a + ε ≤ 5*(m-t)) (cost : ℕ)
    (project : p*m ≤ cost + k*a) :
    n + p*ε + 5*(p*t) ≤ 5*cost + 5*k*a + j := by
  have aux := Nat.mul_le_mul_left p (show a + ε + 5*t ≤ 5*m by
    omega)
  nlinarith

end Marks29

#print axioms Marks29.simulate
#print axioms Marks29.survive
