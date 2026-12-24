module

public import EdgeLoss.Odd

@[expose] public section

/-!
# Continuing after the bridge is deleted

No jump after the hub switch uses the bridge or a leaf. Clearing
the same leaves from every position preserves the remaining play.
-/

noncomputable section
namespace EdgeLoss.Gadget

open Finset Relation
open scoped Classical

variable {l m : ℕ} {Q : Type} [Fintype Q] {G : SimpleGraph Q} {c : Q}
  {S : Finset (Node l m Q)}

private theorem clear_common {V : Type} [DecidableEq V] {H : SimpleGraph V} {p q T : Finset V}
    (hj : Jump H p q) (hp : T ⊆ p) (hq : T ⊆ q) :
    Jump H (p \ T) (q \ T) := by
  obtain ⟨x,y,z,e,f,hx,hy,hz,rfl⟩ := hj
  have hn : z ∉ T := fun h => hz (hp h)
  have hxz : x ≠ z := by rintro rfl; contradiction
  have hyz : y ≠ z := by rintro rfl; contradiction
  refine ⟨x,y,z,e,f,mem_sdiff.mpr ⟨hx,?_⟩,mem_sdiff.mpr ⟨hy,?_⟩,?_,?_⟩
  · intro h
    simpa [hxz] using hq h
  · intro h
    simpa [hyz] using hq h
  · exact fun h => hz (mem_sdiff.mp h).1
  · ext v
    simp only [mem_sdiff,mem_insert,mem_erase]
    grind

private theorem in_track (hS : ∀ v ∈ S, ∃ i f, v = leaf i f)
    {j : ℕ} {b : Bool} {z : Prop} : S ⊆ track l m c j b z := by
  intro v hv
  obtain ⟨i,f,rfl⟩ := hS v hv
  simp [leaf,track,position]

private theorem in_odd (hS : ∀ v ∈ S, ∃ i f, v = leaf i f)
    {p : Finset Q} : S ⊆ oddPos l m p := by
  intro v hv
  obtain ⟨i,f,rfl⟩ := hS v hv
  simp [leaf,oddPos,position]

private theorem continue_track (hS : ∀ v ∈ S, ∃ i f, v = leaf i f)
    {j : ℕ} (hj : 1 ≤ j) (hend : 2*j ≤ l + 1) :
    ReflTransGen (Jump (board l m G c false))
      (track l m c 0 true False \ S) (track l m c j false False \ S) := by
  induction j, hj using Nat.le_induction with
  | base =>
    have jump := track_move (keep := false) (G := G) (c := c) (m := m)
      (j := 0) (l := l) (by omega) true
    rw [eq_self] at jump
    exact (ReflTransGen.single (clear_common jump (in_track hS) (in_track hS))).tail
      (clear_common via_d (in_track hS) (in_track hS))
  | succ j hj ih =>
    have jump := track_move (keep := false) (G := G) (c := c) (m := m)
      (j := j) (l := l) (by omega) false
    rw [eq_false (by omega : ¬ j = 0)] at jump
    exact (ih (by omega)).tail (clear_common jump (in_track hS) (in_track hS))

/-- After clearing the roots, the specified leaf holes stay empty
through the path moves, the jump from the core and the core play. -/
theorem continue_odd {p : Finset Q} {x : Q}
    (hl : Even l) (hp : 2 ≤ l) (hx : G.Adj x c)
    (hplay : ReflTransGen (Jump G) ((univ.erase x).erase c) p)
    (hS : ∀ v ∈ S, ∃ i f, v = leaf i f) :
    ReflTransGen (Jump (board l m G c false))
      (track l m c 0 true False \ S) (oddPos l m p \ S) := by
  have ht := continue_track (G := G) (c := c) hS (j := l/2) (by omega) (by omega)
  have hj := ht.tail (clear_common (bridge_jump hl hp hx) (in_track hS) (in_odd hS))
  apply hj.trans
  induction hplay with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (clear_common (lift_odd h) (in_odd hS) (in_odd hS))

open EdgeLoss.Path

/-- Replace the peg at the first hub by the peg at d. -/
def hold (S P : Finset (Node l m Q)) :=
  insert (sp d) (P \ insert (sp (hub false)) S)

omit [Fintype Q] in
private lemma holding {p q : Finset (Node l m Q)}
    (h : Jump (board l m G c false) p q)
    (hp : insert (sp (hub false)) S ⊆ p) (hq : insert (sp (hub false)) S ⊆ q)
    (ap : sp d ∉ p) (aq : sp d ∉ q) :
    Jump (board l m G c false) (hold S p) (hold S q) := by
  have np : sp d ∉ p \ insert (sp (hub false)) S := fun h => ap (mem_sdiff.mp h).1
  have nq : sp d ∉ q \ insert (sp (hub false)) S := fun h => aq (mem_sdiff.mp h).1
  obtain ⟨x,y,z,e,f,hx,hy,hz,eq⟩ := clear_common h hp hq
  have dx : sp d ≠ x := by rintro h; exact np (h.symm ▸ hx)
  have dy : sp d ≠ y := by rintro h; exact np (h.symm ▸ hy)
  have dz : z ≠ sp d := by rintro rfl; rw [eq] at nq; simp at nq
  refine ⟨x,y,z,e,f,mem_insert_of_mem hx,mem_insert_of_mem hy,?_,?_⟩
  · exact fun h' => hz ((mem_insert.mp h').resolve_left dz)
  · unfold hold
    rw [eq]
    ext
    simp only [mem_insert,mem_erase]
    grind

theorem continue_rescue {p : Finset Q} {x : Q}
    (hl : Even l) (hp : 2 ≤ l) (hx : G.Adj x c)
    (hplay : ReflTransGen (Jump G) ((univ.erase x).erase c) p)
    (hS : ∀ v ∈ S, ∃ i f, v = leaf i f) :
    ReflTransGen (Jump (board l m G c false))
      (track l m c 0 false False \ insert (sp (hub false)) S) (hold S (oddPos l m p)) := by
  have tr {j : ℕ} {z : Prop} : insert (sp (hub false)) S ⊆ track l m c j false z :=
    insert_subset (by simp [track,position,sp,hub]) (in_track hS)
  have od {q : Finset Q} : insert (sp (hub false)) S ⊆ oddPos l m q :=
    insert_subset (by simp [oddPos,position,sp,hub]) (in_odd hS)
  have nt {j : ℕ} : sp d ∉ track l m c j false False := by simp [track,position,sp,d]
  have no {q : Finset Q} : sp d ∉ oddPos l m q := by simp [oddPos,position,sp,d]
  have aux {j : ℕ} (hj : 1 ≤ j) (hj' : 2*j ≤ l) :
      ReflTransGen (Jump (board l m G c false))
        (track l m c 0 false False \ insert (sp (hub false)) S)
        (hold S (track l m c j false False)) := by
    induction j, hj using Nat.le_induction with
    | base =>
      have h := track_move (keep := false) (G := G) (c := c) (m := m) (j := 0) (l := l)
        (by omega) false
      rw [eq_self] at h
      have eq : hold S (track l m c 1 false False) =
          track l m c 1 false True \ insert (sp (hub false)) S := by
        have nd : sp d ∉ S := by
          intro h
          obtain ⟨_,_,e⟩ := hS _ h
          cases e
        ext v
        rcases v with ((_ | b) | (i | y)) | ⟨⟨b,i⟩, _ | f⟩ <;>
          simp [hold,track,position,sp,d,hub,show Sum.inl (Sum.inl none) ∉ S from nd]
      rw [eq]
      exact .single (clear_common h tr tr)
    | succ j hj ih =>
      have h := track_move (keep := false) (G := G) (c := c) (m := m)
        (j := j) (l := l) (by omega) false
      rw [eq_false (by omega : ¬ j = 0)] at h
      exact (ih (by omega)).tail (holding h tr tr nt nt)
  have first := aux (j := l/2) (by omega) (by omega)
  apply (first.tail (holding (bridge_jump hl hp hx) tr od nt no)).trans
  induction hplay with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (holding (lift_odd h) od od no no)

#print axioms continue_odd
#print axioms continue_rescue
end EdgeLoss.Gadget
end
