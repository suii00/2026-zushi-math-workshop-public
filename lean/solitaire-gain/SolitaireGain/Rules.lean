import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.Powerset

/-! Fool's solitaire on a finite simple graph. -/

noncomputable section
namespace EdgeLoss
open Finset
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

end EdgeLoss
