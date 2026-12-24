module

public import EdgeLoss.Gadget
public import EdgeLoss.Terminal

@[expose] public section

/-!
# From actual jumps to the lower bound on the loss

The projection forgets only which of the two leaves of a root is occupied.
Every jump of the board after deleting the hub edge projects to a move in
the potential argument. Both the number of pegs and independence are tracked.
-/

noncomputable section
namespace EdgeLoss.Gadget
open EdgeLoss.Path Finset Function
open scoped Classical goldenRatio

variable {l m : ℕ} {Q : Type} [Fintype Q] {G : SimpleGraph Q} {c : Q}
  {p q : Finset (Node l m Q)}

def emptyLeaves (p : Finset (Node l m Q)) (i : Index m) : Fin 3 :=
  ⟨(if leaf i true ∈ p then 0 else 1) + (if leaf i false ∈ p then 0 else 1),
    by split_ifs <;> decide⟩

def project (p : Finset (Node l m Q)) : Board l m Q :=
  (univ.filter (fun v => sp v ∈ p), fun i => (decide (root i ∈ p), emptyLeaves p i))

@[simp] private theorem mem_project (v : V l Q) :
    v ∈ (project p).1 ↔ sp v ∈ p := by simp [project]

private theorem project_sp (v : V l Q) :
    project (insert (sp v) p) = (insert v (project p).1, (project p).2) := by
  refine Prod.ext ?_ ?_
  · ext
    simp [sp]
  · funext i
    simp [project, emptyLeaves, root, leaf, sp]

private theorem project_root (i : Index m) :
    project (insert (root i) p) =
      ((project p).1, update (project p).2 i (true, ((project p).2 i).2)) := by
  refine Prod.ext ?_ ?_
  · ext
    simp [root, sp]
  · funext j
    by_cases hj : j = i
    · subst j
      simp [project, emptyLeaves, root, leaf]
    · simp [project, emptyLeaves, root, leaf, hj]

private def pred3 (j : Fin 3) : Fin 3 := ⟨j.val - 1, by omega⟩

private theorem project_leaf (i : Index m) (f : Bool) (h : leaf i f ∉ p) :
    project (insert (leaf i f) p) =
      ((project p).1, update (project p).2 i
        (((project p).2 i).1, pred3 (((project p).2 i).2))) := by
  refine Prod.ext ?_ ?_
  · ext
    simp [leaf, sp]
  · funext j
    by_cases hj : j = i
    · subst j
      cases f <;>
        simp [project, emptyLeaves, pred3, root, leaf, show (Sum.inr (i, some _) : Node l m Q) ∉ p from h]
    · simp [project, emptyLeaves, root, leaf, hj]

omit [Fintype Q] in
private theorem hole_pred (i : Index m) (f : Bool) (h : leaf i f ∉ p) :
    (emptyLeaves p i).val = (pred3 (emptyLeaves p i)).val + 1 := by
  cases f <;> simp [pred3, emptyLeaves, h, add_comm]

private theorem unmark (i : Index m) (h : root i ∉ p) :
    update (project p).2 i (false, emptyLeaves p i) = (project p).2 := by
  rw [show (false, emptyLeaves p i) = (project p).2 i by simp [project, h]]
  exact update_eq_self _ _


omit [Fintype Q] in
private theorem at_hub {v : V l Q} {h : Bool} (a : Adj G c (hub h) v) : v = d := by
  rcases a with a | a <;> cases a
  rfl

private theorem project_move {x y z : Node l m Q}
    (a : Edge G c false x y) (b : Edge G c false y z)
    (hx : x ∉ p) (hy : y ∉ p) (hz : z ∉ p) (ne : x ≠ z) :
    Move G c (project (insert x (insert y p))) (project (insert z p)) := by
  cases a with
  | spine a =>
    cases b with
    | spine b =>
      simp only [project_sp]
      apply Move.spine _ _ _ _ _ a b
      · exact fun e => (Edge.spine (m := m) (keep := false) a).ne (congrArg sp e)
      · exact fun e => ne (congrArg sp e)
      · exact fun e => (Edge.spine (m := m) (keep := false) b).ne (congrArg sp e)
      all_goals simpa
    | fromHub i e =>
      subst_vars
      have he := at_hub a.symm
      subst_vars
      have h := Move.dHubRoot (project p).1 (project p).2 i (emptyLeaves p i)
        (by simpa using hy) (by simpa using hx) (G := G) (c := c)
      rw [unmark _ hz] at h
      simpa only [project_sp, project_root] using! h
    | bridge _ e => contradiction
  | fromHub i e =>
    subst_vars
    cases b with
    | toHub i e => subst_vars; exact (ne rfl).elim
    | toLeaf i f =>
      have h := Move.hubRootLeaf (project p).1 (project p).2 i _ _
        (hole_pred _ _ hz) (by simpa using hx) (G := G) (c := c)
      have hi : ((project p).2 i).1 = false := by simp [project, hy]
      simpa only [project_sp, project_root, project_leaf _ _ hz, hi] using! h
  | toHub i e =>
    subst_vars
    cases b with
    | spine b =>
      have he := at_hub b
      subst_vars
      have h := Move.rootHubD (project p).1 (project p).2 i (emptyLeaves p i)
        (by simpa using hy) (by simpa using hz) (G := G) (c := c)
      rw [unmark _ hx] at h
      simpa only [project_sp, project_root] using! h
    | fromHub j e =>
      have nij : j ≠ i := by rintro rfl; contradiction
      have side : j.1 = i.1 := (Option.some.inj (Sum.inl.inj e)).symm
      have h := Move.rootHubRoot (project p).1 (project p).2 i j (emptyLeaves p i)
        (emptyLeaves p j) nij side (by simpa using hy) (G := G) (c := c)
      rw [update_comm nij.symm, unmark _ hz, unmark _ hx] at h
      simpa only [project_sp, project_root] using! h
    | bridge _ e => contradiction
  | fromLeaf i f =>
    cases b with
    | toHub i e =>
      subst_vars
      have h := Move.leafRootHub (project p).1 (project p).2 i _ _
        (hole_pred _ _ hx) (by simpa using hz) (G := G) (c := c)
      rw [unmark _ hy] at h
      rw [insert_comm, project_root, project_leaf _ _ hx, project_sp]
      simpa only [update_self, update_idem] using! h
    | toLeaf i g =>
      have hi : ((project p).2 i).1 = false := by simp [project, hy]
      have hj : ((project p).2 i).2 = 2 := by
        cases f <;> cases g <;> simp [project, emptyLeaves, hx, hz] at ne ⊢
      rw [insert_comm, project_root, project_leaf _ _ hx, project_leaf _ _ hz]
      simp only [update_self, update_idem, hi, hj]
      exact Move.leafRootLeaf _ _ _
  | toLeaf i f =>
    cases b
    exact (ne rfl).elim
  | bridge _ e => contradiction



/-- A projection theorem for every actual jump, with no premise about
its location in the gadget. -/
theorem project_jump (h : Jump (board l m G c false) p q) :
    Move G c (project p) (project q) := by
  obtain ⟨x, y, z, a, b, hx, hy, hz, hq⟩ := h
  let s := (p.erase x).erase y
  have hxy := a.ne
  have hxz : x ≠ z := by rintro rfl; contradiction
  have hp : p = insert x (insert y s) := by
    rw [show insert y s = p.erase x from insert_erase (mem_erase.mpr ⟨hxy.symm, hy⟩),
        insert_erase hx]
  have hq' : q = insert z s := by ext; simp [hq, s]
  rw [hp, hq']
  exact project_move a b (by simp [s]) (by simp [s]) (by simp [s, hz]) hxz

theorem project_play (h : Relation.ReflTransGen (Jump (board l m G c false)) p q) :
    Relation.ReflTransGen (Move G c) (project p) (project q) := by
  induction h with
  | refl => exact .refl
  | tail _ a ih => exact ih.tail (project_jump a)

/-- Every independent set gives an independent state, including each
root's two leaves and its parent hub. -/
theorem project_independent (h : (board l m G c false).IsIndepSet (p : Set _)) :
    Independent G c (project p) := by
  have avoid {x y : Node l m Q} (hx : x ∈ p) (a : Edge G c false x y) : y ∉ p :=
    fun hy => h hx hy a.ne a
  constructor
  · intro x hx y hy a
    exact avoid ((mem_project x).mp hx) (.spine a) ((mem_project y).mp hy)
  · intro i hi
    have hi' : root i ∈ p := by simpa [project] using hi
    have ha := avoid hi' (.toLeaf i true)
    have hb := avoid hi' (.toLeaf i false)
    exact ⟨by simp [project, emptyLeaves, ha, hb],
      fun hh => avoid hi' (.toHub i rfl) ((mem_project _).mp hh)⟩

theorem project_pegs (p : Finset (Node l m Q)) : pegs (project p) = p.card := by
  have h : (∑ x : Node l m Q, if x ∈ p then (1 : ℕ) else 0) = p.card := by simp
  rw [← h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  unfold pegs
  congr 1
  · simp [project, sp]
  · refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_option, Fintype.sum_bool]
    change branchPegs ((project p).2 i) = (if root i ∈ p then 1 else 0) +
      ((if leaf i true ∈ p then 1 else 0) + (if leaf i false ∈ p then 1 else 0))
    simp only [branchPegs, project, emptyLeaves]
    split_ifs <;> simp_all

private theorem total_slots (p : Finset (Node l m Q)) :
    ((univ \ (project p).1).card + holes (project p).2) + pegs (project p) =
      Fintype.card (Node l m Q) := by
  have hb : holes (project p).2 + (∑ i, branchPegs ((project p).2 i)) = 6 * m := by
    unfold holes
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i : Index m, (3 : ℕ) := by
        refine sum_congr rfl fun i _ => ?_
        unfold branchPegs
        cases ((project p).2 i).1 <;> simp <;> omega
      _ = 6 * m := by simp [Index, Fintype.card_prod]; omega
  rw [card_sdiff_of_subset (subset_univ _), card_univ, card_node]
  have hs := card_le_univ (project p).1
  have hv : Fintype.card (V l Q) = 3 + l + Fintype.card Q := by
    simp [V, Fintype.card_sum]
    omega
  unfold pegs
  omega

theorem project_start (x : Node l m Q) : OneHole (project (univ.erase x)) := by
  have h := total_slots (univ.erase x)
  rw [project_pegs] at h
  have he := card_erase_add_one (mem_univ x)
  rw [card_univ] at he
  unfold OneHole
  omega


/-- The bound holds for the maximum over all starts and all terminal
plays on the graph with the hub edge removed. The core is arbitrary
apart from connectedness. The logarithm uses the full board order. -/
theorem after_bound {k : ℕ} (hm : 3 * k + 8 ≤ 2 * m) (hp : 0 < l) (hc : G.Connected)
    (hl : Real.logb φ (↑(6 * m + 3 + l + Fintype.card Q : ℕ)) + 4 ≤ (l : ℝ) + 1) :
    F (board l m G c false) + k ≤ 4 * m + (l + 1) / 2 + G.indepNum := by
  have hk : k ≤ 4 * m + (l + 1) / 2 + G.indepNum := by omega
  rw [← Nat.le_sub_iff_add_le hk]
  apply F_le
  intro p h
  have hind := project_independent (finish_independent (board_connected hp hc) h)
  obtain ⟨x, hj⟩ := h.1
  have hj' : Relation.ReflTransGen (Jump (board l m G c false)) (univ.erase x) p := by
    convert hj using 1
    ext
    simp
  rw [Nat.le_sub_iff_add_le hk, ← project_pegs]
  exact terminal_loss hm (by omega) (by omega) hl (project_start x) (project_play hj') hind

#print axioms project_jump
#print axioms after_bound

end EdgeLoss.Gadget
