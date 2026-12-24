import Std

namespace StarPair

inductive Vertex (V A B : Type) where
  | old (v : V)
  | left | right
  | leafA (a : A)
  | leafB (b : B)

open Vertex

variable {V A B : Type} (G : V → V → Prop) (r : V)

def Adj : Vertex V A B → Vertex V A B → Prop
  | .old u, .old v => G u v
  | .old v, .left | .old v, .right
  | .left, .old v | .right, .old v => v = r
  | .left, .leafA _ | .leafA _, .left
  | .right, .leafB _ | .leafB _, .right => True
  | _,_ => False

def Step {W : Type} (E : W → W → Prop) (P Q : W → Prop) : Prop :=
  ∃ x y z, x ≠ z ∧ E x y ∧ E y z ∧ P x ∧ P y ∧ ¬ P z ∧
    ∀ t, Q t ↔ t = z ∨ (P t ∧ t ≠ x ∧ t ≠ y)

def FullGraft (P : V → Prop) : Vertex V A B → Prop
  | .old v => P v
  | _ => True

def DoneGraft (P : V → Prop) (b : A) : Vertex V A B → Prop
  | .old v => P v
  | .left | .right => False
  | .leafA t => t ≠ b
  | .leafB _ => True

private def stage1 (P : V → Prop) (r : V) (a : A) : Vertex V A B → Prop
  | .old v => v = r ∨ P v
  | .left => False
  | .right => True
  | .leafA t => t ≠ a
  | .leafB _ => True

private def stage2 (P : V → Prop) (a : A) : Vertex V A B → Prop
  | .old v => P v
  | .left => True
  | .right => False
  | .leafA t => t ≠ a
  | .leafB _ => True

theorem three_moves (P : V → Prop) (hr : ¬ P r) (a b : A) (hab : a ≠ b) :
    ∃ S T, Step (Adj (A:=A) (B:=B) G r) (FullGraft P) S ∧
      Step (Adj G r) S T ∧ Step (Adj G r) T (DoneGraft P b) := by
  refine ⟨stage1 P r a, stage2 P a, ?_, ?_, ?_⟩
  · refine ⟨.leafA a,.left,.old r,by simp, trivial,rfl,trivial,trivial,hr,?_⟩
    intro t
    cases t <;> simp [stage1, FullGraft]
  · refine ⟨.right,.old r,.left,by simp,rfl,rfl,trivial,Or.inl rfl,by simp [stage1],?_⟩
    intro t
    cases t <;> simp [stage1, stage2]
    grind
  · refine ⟨.leafA b,.left,.leafA a,by simpa using Ne.symm hab,trivial,trivial,Ne.symm hab,
      trivial,by simp [stage2],?_⟩
    intro t
    cases t <;> simp [stage2, DoneGraft]
    grind

theorem independent_end (P : V → Prop) (b : A) (h : ∀ u v, G u v → P u → ¬ P v) :
    ∀ x y : Vertex V A B, Adj G r x y → DoneGraft P b x → ¬ DoneGraft P b y := by
  intro x y
  cases x <;> cases y <;> simp [Adj, DoneGraft] <;> grind

theorem transfer_step (P Q : V → Prop) (b : A) (h : Step G P Q) :
    Step (Adj (A:=A) (B:=B) G r) (DoneGraft P b) (DoneGraft Q b) := by
  obtain ⟨x,y,z,hxz,hxy,hyz,hx,hy,hz,hnext⟩ := h
  refine ⟨.old x,.old y,.old z,by simpa using hxz,hxy,hyz,hx,hy,hz,?_⟩
  intro t
  cases t <;> simp [DoneGraft, hnext]

theorem transfer_before (P Q : V → Prop) (h : Step G P Q) :
    Step (Adj (A:=A) (B:=B) G r) (FullGraft P) (FullGraft Q) := by
  obtain ⟨x,y,z,hxz,hxy,hyz,hx,hy,hz,hnext⟩ := h
  refine ⟨.old x,.old y,.old z,by simpa using hxz,hxy,hyz,hx,hy,hz,?_⟩
  intro t
  cases t <;> simp [FullGraft, hnext]

#print axioms three_moves
#print axioms independent_end
#print axioms transfer_step
#print axioms transfer_before

end StarPair
