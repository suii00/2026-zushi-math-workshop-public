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

#print axioms continue_odd

end EdgeLoss.Gadget
end
