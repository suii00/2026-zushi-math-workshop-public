import SolitaireGain.Gain
import Mathlib.Tactic.FinCases

/-! A nine-vertex board attaining the gain of two.  To exclude large
terminal positions, work backwards through the legal jumps. -/

namespace EdgeLoss.Nine

open SimpleGraph Finset Relation

abbrev V := Fin 9
abbrev Board := Finset V

def edges : List (V × V) :=
  [(0,1), (1,2), (2,3), (3,4), (0,5), (0,6), (0,7), (1,8), (5,6)]

def adj (x y : V) : Prop := (x,y) ∈ edges ∨ (y,x) ∈ edges

instance : DecidableRel adj := by unfold adj; infer_instance

def G : SimpleGraph V where
  Adj := adj
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨(by decide : ∀ x : V, ¬ adj x x)⟩

def e : Sym2 V := s(5,6)
def H := G.deleteEdges {e}

theorem member : e ∈ G.edgeSet := by
  exact (by decide : adj 5 6)

theorem connected : H.Connected := by
  have tree : ∀ a b : V, (a,b) ∈ edges → s(a,b) ≠ e → H.Adj a b := by
    intro a b ab ne
    exact deleteEdges_adj.mpr ⟨Or.inl ab, ne⟩
  have r1 := (tree 0 1 (by decide) (by decide)).reachable
  have r2 := r1.trans (tree 1 2 (by decide) (by decide)).reachable
  have r3 := r2.trans (tree 2 3 (by decide) (by decide)).reachable
  refine (connected_iff_exists_forall_reachable H).mpr ⟨0, ?_⟩
  intro v
  fin_cases v
  · exact .rfl
  · exact r1
  · exact r2
  · exact r3
  · exact r3.trans (tree 3 4 (by decide) (by decide)).reachable
  · exact (tree 0 5 (by decide) (by decide)).reachable
  · exact (tree 0 6 (by decide) (by decide)).reachable
  · exact (tree 0 7 (by decide) (by decide)).reachable
  · exact r1.trans (tree 1 8 (by decide) (by decide)).reachable

theorem original_connected : G.Connected :=
  connected.mono (deleteEdges_le _)

-- A backwards-closed list containing every independent set of size ≥ 5.
-- Boards record the occupied vertices, with five, six and seven pegs.
def excluded : List Board := [
  {2,4,6,7,8}, {2,4,5,7,8},
  {0,1,4,6,7,8}, {0,1,2,4,6,7}, {0,2,4,5,7,8}, {0,1,2,4,7,8},
  {0,1,2,4,6,8}, {0,2,4,5,6,8}, {0,1,4,5,7,8}, {0,1,2,4,5,7},
  {0,2,4,6,7,8}, {0,1,2,4,5,8},
  {0,1,2,3,6,7,8}, {0,2,3,4,6,7,8}, {1,2,4,5,6,7,8},
  {0,1,2,3,5,7,8}, {0,2,3,4,5,7,8}]

theorem large_independent (p : Board) (ind : G.IsIndepSet (p : Set V))
    (hp : 4 < p.card) : p ∈ excluded := by
  -- Four disjoint edges force four different holes, leaving at most
  -- five pegs. Test only the 16 choices of one hole on each edge.
  have miss (x y : V) (xy : adj x y) : ∃ z ∈ [x,y], z ∉ p := by
    by_cases hx : x ∈ p
    · have edge : G.Adj x y := xy
      exact ⟨y, by simp, fun hy => ind hx hy edge.ne edge⟩
    · exact ⟨x, by simp, hx⟩
  obtain ⟨a, ha, na⟩ := miss 0 7 (by decide)
  obtain ⟨b, hb, nb⟩ := miss 1 8 (by decide)
  obtain ⟨c, hc, nc⟩ := miss 2 3 (by decide)
  obtain ⟨d, hd, nd⟩ := miss 5 6 (by decide)
  let rest (i j k l : V) := (univ : Board) \ {i,j,k,l}
  have all : ∀ i ∈ ([0,7] : List V), ∀ j ∈ ([1,8] : List V),
      ∀ k ∈ ([2,3] : List V), ∀ l ∈ ([5,6] : List V),
      let q := rest i j k l
      q.card = 5 ∧ ((∃ t ∈ edges, t.1 ∈ q ∧ t.2 ∈ q) ∨ q ∈ excluded) := by
    unfold rest
    decide +kernel
  obtain ⟨size, cases⟩ := all a ha b hb c hc d hd
  have sub : p ⊆ rest a b c d := by
    intro v hv
    simp only [rest, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
    grind
  have eq : p = rest a b c d := eq_of_subset_of_card_le sub (by omega)
  rw [← eq] at cases
  apply cases.resolve_left
  rintro ⟨t,ht,hx,hy⟩
  have edge : G.Adj t.1 t.2 := Or.inl ht
  exact ind hx hy edge.ne edge

/-- Undoing a legal jump preserves membership in the exclusion list. -/
theorem predecessor {p q : Board} (jump : Jump G p q) (hq : q ∈ excluded) :
    p ∈ excluded := by
  have closed : ∀ r ∈ excluded, ∀ a ∈ rᶜ, ∀ b ∈ rᶜ, adj a b →
      ∀ c ∈ r, adj b c → insert a (insert b (r.erase c)) ∈ excluded := by
    decide +kernel
  obtain ⟨a,b,c,ab,bc,ha,hb,hc,rfl⟩ := jump_fin.mp jump
  have ac : a ≠ c := fun e => hc (e ▸ ha)
  have r := closed _ hq a (by simp [ac]) b (by simp [bc.ne]) ab c (by simp) bc
  convert r using 1
  ext x
  simp only [mem_insert, mem_erase]
  grind

/-- Every play starts with eight pegs, hence outside the exclusion list. -/
theorem upper : F G ≤ 4 := by
  apply F_le
  intro p hp
  by_contra! big
  have bad := large_independent p (finish_independent original_connected hp) big
  obtain ⟨⟨h, path⟩, no⟩ := hp
  clear big no
  induction path with
  | refl =>
    have small : ∀ q ∈ excluded, q.card < 8 := by decide +kernel
    have := small _ bad
    simp [V] at this
  | tail _ jump ih => exact ih (predecessor jump bad)

-- Start with the hole at 4, jump along (2,3,4), then (0,1,2).
theorem lower : 6 ≤ F H := by
  have edge : ∀ a b : V, H.Adj a b ↔ adj a b ∧ s(a,b) ≠ e :=
    fun _ _ => deleteEdges_adj
  have move {p q : Board} {a b c : V} (ab : adj a b ∧ s(a,b) ≠ e)
      (bc : adj b c ∧ s(b,c) ≠ e) (h : a ∈ p ∧ b ∈ p ∧ c ∉ p ∧
        q = insert c ((p.erase a).erase b)) : Jump H p q := by
    exact jump_fin.mpr ⟨a,b,c,(edge a b).mpr ab,(edge b c).mpr bc,h⟩
  have j₁ : Jump H (univ.erase 4) {0,1,4,5,6,7,8} :=
    move (a := 2) (b := 3) (c := 4) (by decide) (by decide) (by decide)
  have j₂ : Jump H {0,1,4,5,6,7,8} {2,4,5,6,7,8} :=
    move (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  refine (show 6 ≤ ({2,4,5,6,7,8} : Board).card by decide).trans (le_F ?_)
  refine ⟨⟨4,?_⟩, no_jump ?_⟩
  · have eq : @Finset.erase V (fun a b => Classical.propDecidable (a = b)) univ 4 =
        (univ : Board).erase 4 := by
      ext x
      simp only [mem_erase]
    rw [eq]
    exact (ReflTransGen.single j₁).tail j₂
  · have free : ∀ a b : V, a ∈ ({2,4,5,6,7,8} : Board) → b ∈ ({2,4,5,6,7,8} : Board) →
        ¬ (adj a b ∧ s(a,b) ≠ e) := by decide
    exact fun a ha b hb _ ab => free a b ha hb ((edge a b).mp ab)

/-- A single edge deletion on nine vertices raises the maximum from four to six. -/
theorem sharp :
    ∃ (G : SimpleGraph (Fin 9)) (e : Sym2 (Fin 9)), G.Connected ∧ e ∈ G.edgeSet ∧
      (G.deleteEdges {e}).Connected ∧ F G = 4 ∧ F (G.deleteEdges {e}) = 6 := by
  have bound : F H ≤ F G + 2 := gain_le_two G e (by decide) member connected
  have h1 := upper
  have h2 := lower
  refine ⟨G, e, original_connected, member, connected, ?_, ?_⟩
  · omega
  · change F H = 6
    omega

end EdgeLoss.Nine
