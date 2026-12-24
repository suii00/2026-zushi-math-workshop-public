module

public import EdgeLoss.Game
public import EdgeLoss.Path

@[expose] public section

/-! ## The board of Section 4 and its projection onto the potential model -/

noncomputable section
namespace EdgeLoss.Gadget
open EdgeLoss.Path Finset
open scoped Classical goldenRatio

variable {l m : ℕ} {Q : Type} {G : SimpleGraph Q} {c : Q} {keep : Bool}

/-- Two labelled leaves per root, with one root for each side and index. -/
abbrev Node (l m : ℕ) (Q : Type) := V l Q ⊕ (Index m × Option Bool)
abbrev sp (v : V l Q) : Node l m Q := .inl v
abbrev root (i : Index m) : Node l m Q := .inr (i, none)
abbrev leaf (i : Index m) (f : Bool) : Node l m Q := .inr (i, some f)

inductive Edge (G : SimpleGraph Q) (c : Q) (keep : Bool) : Node l m Q → Node l m Q → Prop
  | spine {x y : V l Q} (h : Adj G c x y) : Edge G c keep (sp x) (sp y)
  | toHub (i : Index m) {v : V l Q} (e : v = hub i.1) : Edge G c keep (root i) (sp v)
  | fromHub {v : V l Q} (i : Index m) (e : v = hub i.1) : Edge G c keep (sp v) (root i)
  | toLeaf (i : Index m) (f : Bool) : Edge G c keep (root i) (leaf i f)
  | fromLeaf (i : Index m) (f : Bool) : Edge G c keep (leaf i f) (root i)
  | bridge (h : Bool) (e : keep = true) : Edge G c keep (sp (hub h)) (sp (hub (!h)))

theorem Edge.symm {x y : Node l m Q} (a : Edge G c keep x y) : Edge G c keep y x := by
  cases a with
  | spine h => exact .spine h.symm
  | toHub i e => exact .fromHub i e
  | fromHub i e => exact .toHub i e
  | toLeaf i f => exact .fromLeaf i f
  | fromLeaf i f => exact .toLeaf i f
  | bridge h e => simpa using (Edge.bridge (l := l) (m := m) (G := G) (c := c) (!h) e)

private theorem link_ne {x y : V l Q} (a : Link G c x y) : x ≠ y := by
  cases a with
  | inside h => simpa [core] using h.ne
  | along i j h => simp [path]; omega
  | _ => simp [hub, d, path, core]

theorem Edge.ne {x y : Node l m Q} (a : Edge G c keep x y) : x ≠ y := by
  cases a with
  | spine h =>
    rcases h with h | h
    · exact fun e => link_ne h (Sum.inl.inj e)
    · exact fun e => link_ne h (Sum.inl.inj e.symm)
  | bridge h _ => cases h <;> simp [sp, hub]
  | _ => simp [sp, root, leaf]

def board (l m : ℕ) (G : SimpleGraph Q) (c : Q) (keep : Bool) :
    SimpleGraph (Node l m Q) where
  Adj := Edge G c keep
  symm := ⟨fun _ _ => Edge.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩


def coreHom (l m : ℕ) (G : SimpleGraph Q) (c : Q) (keep : Bool) :
    SimpleGraph.Hom G (board l m G c keep) where
  toFun x := sp (core x)
  map_rel' h := Edge.spine (.inl (.inside h))

theorem card_node (l m : ℕ) (Q : Type) [Fintype Q] :
    Fintype.card (Node l m Q) = 6 * m + 3 + l + Fintype.card Q := by
  simp [Node, V, Index, Fintype.card_sum, Fintype.card_prod]
  omega


/-- The particular edge whose deletion is tested. -/
def bridge : Sym2 (Node l m Q) := s(sp (hub true), sp (hub false))

theorem bridge_mem : bridge ∈ (board l m G c true).edgeSet :=
  Edge.bridge true rfl

private theorem no_hubs (a b : Bool) :
    ¬ Edge G c false (sp (hub a) : Node l m Q) (sp (hub b)) := by
  intro h
  cases h with
  | spine h => rcases h with h | h <;> cases h
  | bridge _ h => contradiction

theorem delete_bridge :
    (board l m G c true).deleteEdges {bridge} = board l m G c false := by
  ext x y
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, bridge, Sym2.eq_iff]
  change Edge G c true x y ∧ _ ↔ Edge G c false x y
  constructor
  · rintro ⟨a, h⟩
    cases a with
    | bridge u _ => cases u <;> simp at h
    | spine e => exact .spine e
    | fromHub i e => exact .fromHub i e
    | toHub i e => exact .toHub i e
    | toLeaf i f => exact .toLeaf i f
    | fromLeaf i f => exact .fromLeaf i f
  · intro a
    refine ⟨?_, ?_⟩
    · cases a with
      | bridge _ h => contradiction
      | spine e => exact .spine e
      | fromHub i e => exact .fromHub i e
      | toHub i e => exact .toHub i e
      | toLeaf i f => exact .toLeaf i f
      | fromLeaf i f => exact .fromLeaf i f
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact no_hubs _ _ a

/-- Both boards are connected whenever the core is connected and the
path has at least one internal vertex. -/
theorem board_connected (hl : 0 < l) (hc : G.Connected) :
    (board l m G c keep).Connected := by
  cases l with
  | zero => omega
  | succ t =>
    let H := board (t + 1) m G c keep
    have hp (i : Fin (t + 1)) : H.Reachable (sp d) (sp (path i)) := by
      induction i using Fin.induction with
      | zero => exact SimpleGraph.Adj.reachable (Edge.spine (.inl (.first _ rfl)))
      | succ i ih =>
        exact ih.trans (SimpleGraph.Adj.reachable (Edge.spine (.inl (.along _ _ rfl))))
    have hq (q : Q) : H.Reachable (sp d) (sp (core q)) := by
      have hlast : H.Adj (sp (path (Fin.last t))) (sp (core c)) :=
        Edge.spine (.inl (.last _ rfl))
      exact ((hp _).trans hlast.reachable).trans
        ((hc.preconnected c q).map (coreHom _ _ G c keep))
    have hh (b : Bool) : H.Reachable (sp d) (sp (hub b)) :=
      SimpleGraph.Adj.reachable (Edge.spine (.inr (.trunk b)))
    have hr (i : Index m) : H.Reachable (sp d) (root i) :=
      (hh i.1).trans (SimpleGraph.Adj.reachable (Edge.fromHub i rfl))
    have ha (x : Node (t + 1) m Q) : H.Reachable (sp d) x := by
      rcases x with (((_ | b) | (i | q)) | ⟨i, (_ | f)⟩)
      · exact SimpleGraph.Reachable.rfl
      · exact hh b
      · exact hp i
      · exact hq q
      · exact hr i
      · exact (hr i).trans (SimpleGraph.Adj.reachable (Edge.toLeaf i f))
    exact ⟨fun x y => (ha x).symm.trans (ha y)⟩

end EdgeLoss.Gadget
