import Mathlib.Order.Basic

namespace NineVertices

abbrev Edge := Nat × Nat
abbrev Graph := List Edge

/-- An explicit edge-indexed walk, listing (edge index, destination vertex) at each step. -/
structure Path where
  start : Nat
  steps : List (Nat × Nat)
deriving DecidableEq, Repr

def Path.vertices (p : Path) := p.start :: p.steps.map Prod.snd
def Path.edges (p : Path) := p.steps.map Prod.fst
def Path.finish (p : Path) := p.vertices.getLast!

def follows (g : Graph) (v : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (i,u)::rest =>
    match g[i]? with
    | none => false
    | some (a,b) => ((v == a && u == b) || (v == b && u == a)) && follows g u rest

def Path.valid (g : Graph) (p : Path) : Bool :=
  follows g p.start p.steps && decide p.vertices.Nodup && decide p.edges.Nodup

def nondecreasing {α : Type*} [LE α] (w : Nat → α) : List Nat → Prop
  | x::y::rest => w x ≤ w y ∧ nondecreasing w (y::rest)
  | _ => True

def structural (g : Graph) (p q : Path) : Bool :=
  p.valid g && q.valid g && p.start == q.start && p.finish == q.finish &&
    decide (p.vertices ≠ q.vertices)

def obstruction {α : Type*} [LE α] (g : Graph) (w : Nat → α) : Prop :=
  ∃ p q : Path, structural g p q = true ∧ nondecreasing w p.edges ∧ nondecreasing w q.edges

/-- Formulation of a good edge labeling in terms of vertex sequences of simple paths. -/
def Good {α : Type*} [LE α] (g : Graph) (w : Nat → α) : Prop :=
  ∀ p q : Path, p.valid g = true → q.valid g = true →
    p.start = q.start → p.finish = q.finish →
    nondecreasing w p.edges → nondecreasing w q.edges → p.vertices = q.vertices

theorem not_good {α : Type*} [LE α] {g : Graph} {w : Nat → α} (h : obstruction g w) :
    ¬ Good g w := by
  obtain ⟨p,q,edges,up,down⟩ := h
  simp only [structural,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at edges
  obtain ⟨⟨⟨⟨hp,hq⟩,hs⟩,ht⟩,different⟩ := edges
  intro unique
  exact different (unique p q hp hq hs ht up down)

end NineVertices
