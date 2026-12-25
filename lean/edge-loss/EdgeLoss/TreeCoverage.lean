module

public import EdgeLoss.TreeReplay

@[expose] public section

/-!
# Targets for replaying tree certificates

Starting from an arbitrary graph and a set of compulsory vertices,
enumerate every admissible target by adjoining one vertex at a time.
The parent relation of a rooted tree determines both inputs.
-/

namespace EdgeLoss.TreeReplay

open Finset

variable {V : Type} [DecidableEq V]

/-- A compulsory vertex must be included. Otherwise the choices not
containing the new vertex come before those containing it. -/
def goals (H : SimpleGraph V) [DecidableRel H.Adj] (L : Finset V) :
    List V → List (Finset V)
  | [] => [∅]
  | x :: xs =>
    let prior := goals H L xs
    (if x ∈ L then [] else prior) ++
      (prior.filter fun Q => decide (∀ y ∈ Q, ¬H.Adj x y)).map (insert x)

private theorem indep_insert {H : SimpleGraph V} {x : V} {Q : Finset V} :
    H.IsIndepSet (↑(insert x Q : Finset V) : Set V) ↔
      H.IsIndepSet (↑Q : Set V) ∧ ∀ y ∈ Q, ¬H.Adj x y := by
  constructor
  · intro h
    exact ⟨fun ⦃_⦄ ha ⦃_⦄ hb ne => h (mem_insert_of_mem ha) (mem_insert_of_mem hb) ne,
      fun y hy e => h (mem_insert_self _ _) (mem_insert_of_mem hy) e.ne e⟩
  · rintro ⟨h,k⟩ a ha b hb ne
    rcases mem_insert.mp ha with rfl | ia <;> rcases mem_insert.mp hb with rfl | ib
    · exact (ne rfl).elim
    · exact k _ ib
    · exact fun e => k _ ia e.symm
    · exact h ia ib ne

theorem mem_goals {H : SimpleGraph V} [DecidableRel H.Adj] {L Q : Finset V}
    {xs : List V} (nd : xs.Nodup) :
    Q ∈ goals H L xs ↔ Q ⊆ xs.toFinset ∧ (∀ x ∈ L, x ∈ xs → x ∈ Q) ∧
      H.IsIndepSet (↑Q : Set V) := by
  induction xs generalizing Q with
  | nil =>
    simp only [goals,List.mem_singleton,List.toFinset_nil,subset_empty]
    constructor
    · rintro rfl
      exact ⟨rfl,fun _ _ h => (List.not_mem_nil h).elim,fun ⦃_⦄ ha => (notMem_empty _ ha).elim⟩
    · exact fun h => h.1
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have skip : Q ∈ (if x ∈ L then [] else goals H L xs) ↔
        x ∉ L ∧ Q ∈ goals H L xs := by
      by_cases h : x ∈ L <;> simp [h]
    simp only [goals,List.mem_append,skip,List.mem_map,List.mem_filter,decide_eq_true_eq,
      List.toFinset_cons]
    constructor
    · rintro (⟨hx,h⟩ | ⟨S,⟨hs,nonadj⟩,rfl⟩)
      · obtain ⟨sub,inc,ind⟩ := (ih tail).mp h
        refine ⟨sub.trans (subset_insert _ _),?_,ind⟩
        intro y hy hm
        rcases List.mem_cons.mp hm with rfl|hm
        · exact (hx hy).elim
        · exact inc y hy hm
      · obtain ⟨sub,inc,ind⟩ := (ih tail).mp hs
        refine ⟨insert_subset_insert x sub,?_,indep_insert.mpr ⟨ind,nonadj⟩⟩
        intro y hy hm
        rcases List.mem_cons.mp hm with rfl|hm
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (inc y hy hm)
    · rintro ⟨sub,inc,ind⟩
      by_cases hx : x ∈ Q
      · right
        have eq := insert_erase hx
        rw [← eq] at ind
        obtain ⟨h,k⟩ := indep_insert.mp ind
        refine ⟨Q.erase x,⟨(ih tail).mpr ⟨?_,?_,h⟩,k⟩,eq⟩
        · intro y hy
          obtain ⟨ne,mem⟩ := mem_erase.mp hy
          exact (mem_insert.mp (sub mem)).resolve_left ne
        · intro y hy hm
          exact mem_erase.mpr ⟨fun e => fresh (e ▸ hm),inc y hy (List.mem_cons_of_mem _ hm)⟩
      · left
        refine ⟨fun h => hx (inc _ h (List.mem_cons_self ..)), (ih tail).mpr ⟨?_,?_,ind⟩⟩
        · intro y hy
          exact (mem_insert.mp (sub hy)).resolve_left (fun e => hx (e ▸ hy))
        · exact fun y hy hm => inc y hy (List.mem_cons_of_mem _ hm)

variable {n : ℕ}

/-- R y x says x is the parent of y. A self-loop at the root is ignored. -/
def leafTargets (R : Fin n → Fin n → Prop) [DecidableRel R] : List (Finset (Fin n)) :=
  goals (SimpleGraph.fromRel R) (univ.filter fun x => ∀ y, y ≠ x → ¬R y x)
    (List.finRange n).reverse

theorem mem_leafTargets {R : Fin n → Fin n → Prop} [DecidableRel R]
    {Q : Finset (Fin n)} : Q ∈ leafTargets R ↔
    (∀ x, (∀ y, y ≠ x → ¬R y x) → x ∈ Q) ∧
    (SimpleGraph.fromRel R).IsIndepSet (↑Q : Set (Fin n)) := by
  unfold leafTargets
  rw [mem_goals (List.nodup_reverse.mpr (List.nodup_finRange n))]
  have h : (List.finRange n).reverse.toFinset = univ := by ext; simp
  simp [h]

/-- Match goals and certificates in order, rejecting either kind of surplus. -/
def batch (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (x : Fin n) :
    List (Finset (Fin n)) → List (Cert (Fin n)) → Bool
  | [], [] => true
  | Q :: qs, c :: cs => verify H x Q c && batch H x qs cs
  | _, _ => false

private theorem of_batch {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {x : Fin n}
    {qs : List (Finset (Fin n))} {cs : List (Cert (Fin n))} {Q : Finset (Fin n)}
    (ok : batch H x qs cs = true) (mem : Q ∈ qs) : ∃ c ∈ cs, verify H x Q c = true := by
  induction qs generalizing cs with
  | nil => simp at mem
  | cons P ps ih =>
    cases cs with
    | nil => simp [batch] at ok
    | cons c cs =>
      rw [batch,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl|h
      · exact ⟨c,List.mem_cons_self ..,ok.1⟩
      · obtain ⟨d,hd,hv⟩ := ih ok.2 h
        exact ⟨d,List.mem_cons_of_mem _ hd,hv⟩

/-- An accepted batch supplies both words for every independent target
containing all leaves, for any given parent relation. -/
theorem batch_sound {R : Fin n → Fin n → Prop} [DecidableRel R]
    {x : Fin n} {cs : List (Cert (Fin n))}
    (ok : batch (SimpleGraph.fromRel R) x (leafTargets R) cs = true)
    {Q : Finset (Fin n)} (leaves : ∀ v, (∀ y, y ≠ v → ¬R y v) → v ∈ Q)
    (ind : (SimpleGraph.fromRel R).IsIndepSet (↑Q : Set (Fin n))) :
    ∃ c ∈ cs, TreeWords.Bounds n (decide (x ∈ Q)) (word c.full) (word c.alt) ∧
      Realizes (SimpleGraph.fromRel R) x univ Q (word c.full) ∧
      Realizes (SimpleGraph.fromRel R) x (start c.hole) Q (word c.alt) ∧
      (c.hole = none ∨ TreeWords.Ready (word c.alt)) := by
  obtain ⟨c,hc,v⟩ := of_batch ok (mem_leafTargets.mpr ⟨leaves,ind⟩)
  exact ⟨c,hc,by simpa only [Fintype.card_fin] using verify_sound v⟩

/-- On two vertices an empty alternative starting with a hole at
the root gives the right target and costs. It lacks the prefix. -/
example :
    let R := fun _ y : Fin 2 => y = 0
    let H := SimpleGraph.fromRel R
    let gs := leafTargets R
    gs = [{1}] ∧
    batch H 0 gs [⟨[.emit],none,[.emit]⟩] = true ∧
    check H 0 {1} (start (some 0)) [] = true ∧
    costs 2 false [.E] [] = true ∧
    batch H 0 gs [⟨[.emit],some 0,[]⟩] = false := by
  decide +kernel

end EdgeLoss.TreeReplay
