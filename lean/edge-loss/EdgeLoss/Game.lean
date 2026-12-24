module

public import EdgeLoss.Classes

@[expose] public section

/-! The event whose probability is studied. There is no probability measure
on vertex-labelled graphs in this definition. Every isomorphism class counts
once, regardless of how many edges cause a loss. -/

noncomputable section
namespace EdgeLoss
open SimpleGraph Finset Counting
open scoped Classical

variable {V : Type} [Fintype V]

/-- A legal jump, with the landing vertex recorded last. -/
def Jump (G : SimpleGraph V) (p q : Finset V) : Prop :=
  ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ a ∈ p ∧ b ∈ p ∧ c ∉ p ∧
    q = insert c ((p.erase a).erase b)

/-- Start with exactly one hole, allow zero jumps, and finish only when
no further jump is possible. -/
def Finish (G : SimpleGraph V) (p : Finset V) : Prop :=
  (∃ x : V, Relation.ReflTransGen (Jump G) (univ.erase x) p) ∧
  ¬ ∃ q, Jump G p q

def F (G : SimpleGraph V) : ℕ :=
  (univ.filter (Finish G)).sup Finset.card

theorem le_F {G : SimpleGraph V} {p : Finset V} (h : Finish G p) : p.card ≤ F G :=
  le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem F_le {G : SimpleGraph V} {k : ℕ} (h : ∀ p, Finish G p → p.card ≤ k) :
    F G ≤ k := Finset.sup_le fun p hp => h p (mem_filter.mp hp).2

def Loss (k : ℕ) (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ e ∈ G.edgeSet, (G.deleteEdges {e}).Connected ∧
    F (G.deleteEdges {e}) + k ≤ F G

def exceptions (k n : ℕ) : Set (Class n) :=
  {c | ∃ G, toClass G = c ∧ Loss k G}

def ED (k n : ℕ) : ℕ := Nat.card (exceptions k n)

/-- Exceptional input, with a smaller threshold so that removing a single
edge or an independent set does not exhaust the margin. -/
def EmptyCut {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ A B : Finset (Fin n), A.card = n/50000 ∧ B.card = n/50000 ∧
    Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y

abbrev Core (n : ℕ) := {G : SimpleGraph (Fin n) //
  ¬ EmptyCut G ∧ ∀ x, n / 100 < (G.neighborSet x).ncard}

end EdgeLoss
