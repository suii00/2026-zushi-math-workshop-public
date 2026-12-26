module
public import EdgeLoss.Terminal

@[expose] public section

/-! An eight-vertex tree witnessing the additive constants at a fixed hole.
No native evaluation is used. -/

namespace EdgeLoss.FixedHole

open SimpleGraph Finset

abbrev V := Fin 8
abbrev Board := Finset V

def adjacent (a b : V) : Prop :=
  (a,b) ∈ ([(0,1),(1,2),(2,3),(0,4),(0,5),(3,6),(3,7),
            (1,0),(2,1),(3,2),(4,0),(5,0),(6,3),(7,3)] : List (V × V))

instance : DecidableRel adjacent := by unfold adjacent; infer_instance

def tree : SimpleGraph V where
  Adj := adjacent
  symm := by
    have h : ∀ x y, adjacent x y → adjacent y x := by decide
    exact ⟨h⟩
  loopless := by
    have h : ∀ x, ¬ adjacent x x := by decide
    exact ⟨h⟩

def before : List Board := [
  {1,2,3,4,5,6,7}, {0,3,4,5,6,7}, {1,3,5,6,7}, {1,3,4,6,7},
  {0,2,4,5,7}, {0,2,4,5,6}, {1,2,5,7}, {1,2,5,6}, {1,2,4,7}, {1,2,4,6},
  {0,5,7}, {3,5,7}, {0,5,6}, {3,5,6}, {0,4,7}, {3,4,7}, {0,4,6}, {3,4,6}]

def triples : List (V × V × V) := [
  (1,0,4),(1,0,5),(4,0,1),(4,0,5),(5,0,1),(5,0,4),(0,1,2),(2,1,0),
  (1,2,3),(3,2,1),(2,3,6),(2,3,7),(6,3,2),(6,3,7),(7,3,2),(7,3,6)]

def after (p : Board) (a b c : V) : Board := insert c ((p.erase a).erase b)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem step_iff {p q : Board} :
    Jump tree p q ↔ ∃ a b c : V, (a,b,c) ∈ triples ∧
      a ∈ p ∧ b ∈ p ∧ c ∉ p ∧ q = after p a b c := by
  have eq : ∀ a b c : V, (a,b,c) ∈ triples ↔
      adjacent a b ∧ adjacent b c ∧ a ≠ c := by decide
  have h : ∀ a b c : V, (letI := Classical.typeDecidableEq V
    insert c ((p.erase a).erase b)) = after p a b c := by
    intro a b c
    ext v
    simp only [after,mem_insert,mem_erase]
  constructor
  · rintro ⟨a,b,c,ab,bc,ha,hb,hc,rfl⟩
    exact ⟨a,b,c,(eq _ _ _).2 ⟨ab,bc,fun e => hc (e ▸ ha)⟩,ha,hb,hc,h a b c⟩
  · rintro ⟨a,b,c,tr,ha,hb,hc,rfl⟩
    obtain ⟨ab,bc,_⟩ := (eq _ _ _).1 tr
    exact ⟨a,b,c,ab,bc,ha,hb,hc,(h a b c).symm⟩

private theorem closed : ∀ p ∈ before, ∀ t ∈ triples,
    t.1 ∈ p → t.2.1 ∈ p → t.2.2 ∉ p →
    (after p t.1 t.2.1 t.2.2).card ≤ 2 ∨ after p t.1 t.2.1 t.2.2 ∈ before := by
  decide

private theorem can_move : ∀ p ∈ before, ∃ t ∈ triples,
    t.1 ∈ p ∧ t.2.1 ∈ p ∧ t.2.2 ∉ p := by decide

theorem upper {q : Board} (path : Relation.ReflTransGen (Jump tree) (univ.erase 0) q)
    (no : ¬ ∃ r, Jump tree q r) : q.card ≤ 2 := by
  have bound : q.card ≤ 2 ∨ q ∈ before := by
    clear no
    induction path with
    | refl => right; decide
    | @tail p q _ jump ih =>
      obtain ⟨a,b,c,tr,ha,hb,hc,rfl⟩ := step_iff.mp jump
      rcases ih with small | mem
      · left
        have ab : a ≠ b := (show tree.Adj a b from (by
          have h : ∀ a b c : V, (a,b,c) ∈ triples → adjacent a b := by decide
          exact h a b c tr)).ne
        have := card_erase_add_one ha
        have := card_erase_add_one (show b ∈ p.erase a by simp [ab.symm,hb])
        unfold after
        rw [card_insert_of_notMem (by simp [hc])]
        omega
      · exact closed p mem (a,b,c) tr ha hb hc
  exact bound.resolve_right (fun mem => by
    obtain ⟨⟨a,b,c⟩,tr,ha,hb,hc⟩ := can_move q mem
    exact no ⟨_,step_iff.mpr ⟨a,b,c,tr,ha,hb,hc,rfl⟩⟩)

theorem example_path :
    Relation.ReflTransGen (Jump tree) (univ.erase 0) ({1,7} : Board) ∧
    ¬ ∃ r, Jump tree {1,7} r := by
  have j₁ : Jump tree (univ.erase 0) {0,3,4,5,6,7} :=
    step_iff.mpr ⟨2,1,0,by decide⟩
  have j₂ : Jump tree {0,3,4,5,6,7} {1,3,5,6,7} :=
    step_iff.mpr ⟨4,0,1,by decide⟩
  have j₃ : Jump tree {1,3,5,6,7} {1,2,5,7} :=
    step_iff.mpr ⟨6,3,2,by decide⟩
  have j₄ : Jump tree {1,2,5,7} {0,5,7} :=
    step_iff.mpr ⟨2,1,0,by decide⟩
  have j₅ : Jump tree {0,5,7} {1,7} :=
    step_iff.mpr ⟨5,0,1,by decide⟩
  refine ⟨((((Relation.ReflTransGen.single j₁).tail j₂).tail j₃).tail j₄).tail j₅, ?_⟩
  have bad : ∀ t ∈ triples, t.1 ∈ ({1,7} : Board) → t.2.1 ∉ ({1,7} : Board) := by decide
  rintro ⟨r,j⟩
  obtain ⟨a,b,c,tr,ha,hb,_⟩ := step_iff.mp j
  exact bad (a,b,c) tr ha hb

theorem independence : tree.indepNum = 5 := by
  apply le_antisymm
  · obtain ⟨s,hs⟩ := exists_isNIndepSet_indepNum (G := tree)
    rw [isNIndepSet_iff] at hs
    have lim : ∀ p ∈ ((univ : Board).powerset : Finset Board),
        (0 ∈ p → 4 ∉ p) → (1 ∈ p → 2 ∉ p) → (3 ∈ p → 6 ∉ p) → p.card ≤ 5 := by
      decide
    rw [← hs.2]
    exact lim s (mem_powerset.mpr (subset_univ _))
      (fun a b => hs.1 a b (by decide : (0:V) ≠ 4) (by decide : adjacent 0 4))
      (fun a b => hs.1 a b (by decide : (1:V) ≠ 2) (by decide : adjacent 1 2))
      (fun a b => hs.1 a b (by decide : (3:V) ≠ 6) (by decide : adjacent 3 6))
  · let s : Board := {1,4,5,6,7}
    have i : tree.IsIndepSet (s : Set V) := by
      have h : ∀ a b : V, a ∈ s → b ∈ s → ¬ adjacent a b := by decide
      exact fun a ha b hb _ => h a b ha hb
    exact (show 5 ≤ s.card by decide).trans i.card_le_indepNum

theorem connected : tree.Connected := by
  have r01 : tree.Adj 0 1 := (by decide : adjacent 0 1)
  have r12 : tree.Adj 1 2 := (by decide : adjacent 1 2)
  have r23 : tree.Adj 2 3 := (by decide : adjacent 2 3)
  have r2 := r01.reachable.trans r12.reachable
  have r3 := r2.trans r23.reachable
  have reach : ∀ v : V, tree.Reachable 0 v := by
    intro v
    fin_cases v
    · exact .rfl
    · exact r01.reachable
    · exact r2
    · exact r3
    · exact (show tree.Adj 0 4 from (by decide : adjacent 0 4)).reachable
    · exact (show tree.Adj 0 5 from (by decide : adjacent 0 5)).reachable
    · exact r3.trans (show tree.Adj 3 6 from (by decide : adjacent 3 6)).reachable
    · exact r3.trans (show tree.Adj 3 7 from (by decide : adjacent 3 7)).reachable
  exact (connected_iff_exists_forall_reachable tree).mpr ⟨0,reach⟩

theorem free : F tree = 5 := by
  refine le_antisymm ((F_le_indepNum connected).trans_eq independence) ?_
  have j₁ : Jump tree (univ.erase 1) {0,1,4,5,6,7} :=
    step_iff.mpr ⟨3,2,1,by decide⟩
  have j₂ : Jump tree {0,1,4,5,6,7} {2,4,5,6,7} :=
    step_iff.mpr ⟨0,1,2,by decide⟩
  have h : Finish tree {2,4,5,6,7} := by
    refine ⟨⟨1,?_⟩,?_⟩
    · have eq : @Finset.erase V (fun a b => Classical.propDecidable (a = b)) univ 1 =
          (univ : Board).erase 1 := by
        ext x
        simp only [mem_erase]
      rw [eq]
      exact (Relation.ReflTransGen.single j₁).tail j₂
    · have bad : ∀ t ∈ triples, t.1 ∈ ({2,4,5,6,7} : Board) → t.2.1 ∉ ({2,4,5,6,7} : Board) :=
        by decide
      rintro ⟨r,j⟩
      obtain ⟨a,b,c,tr,ha,hb,_⟩ := step_iff.mp j
      exact bad (a,b,c) tr ha hb
  exact (show 5 ≤ ({2,4,5,6,7} : Board).card by decide).trans (le_F h)

/-- The maximum falls from five to two when the hole is specified. -/
theorem sharp :
    tree.Connected ∧ tree.indepNum = 5 ∧ F tree = 5 ∧
    (∀ q, Relation.ReflTransGen (Jump tree) (univ.erase 0) q →
      (¬ ∃ r, Jump tree q r) → q.card ≤ 2) ∧
    ∃ q, Relation.ReflTransGen (Jump tree) (univ.erase 0) q ∧
      (¬ ∃ r, Jump tree q r) ∧ q.card = 2 := by
  exact ⟨connected,independence,free,fun _ => upper,_,example_path.1,example_path.2,by decide⟩

end EdgeLoss.FixedHole
