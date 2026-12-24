import Std

namespace CircularNimOdd

structure Position where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  deriving DecidableEq

inductive Edge where
  | ab | bc | cd | de | ef | fa
  deriving DecidableEq

def Edge.all : List Edge := [.ab, .bc, .cd, .de, .ef, .fa]

def heights (x : Position) : Edge → Nat × Nat
  | .ab => (x.a, x.b)
  | .bc => (x.b, x.c)
  | .cd => (x.c, x.d)
  | .de => (x.d, x.e)
  | .ef => (x.e, x.f)
  | .fa => (x.f, x.a)

def replace (x : Position) (u v : Nat) : Edge → Position
  | .ab => { x with a := u, b := v }
  | .bc => { x with b := u, c := v }
  | .cd => { x with c := u, d := v }
  | .de => { x with d := u, e := v }
  | .ef => { x with e := u, f := v }
  | .fa => { x with f := u, a := v }

/-- Choose consecutive heaps on the six-cycle. Neither increases and at least one decreases. -/
def Move (x y : Position) : Prop :=
  ∃ edge u v, u ≤ (heights x edge).1 ∧ v ≤ (heights x edge).2 ∧
    (u < (heights x edge).1 ∨ v < (heights x edge).2) ∧ y = replace x u v edge

def total (x : Position) : Nat := x.a + x.b + x.c + x.d + x.e + x.f

theorem move_decreases {x y : Position} (h : Move x y) : total y < total x := by
  obtain ⟨edge, u, v, hu, hv, hlt, rfl⟩ := h
  cases edge <;> simp only [heights, replace, total] at * <;> omega

/-- Normal-play losing positions in the unbounded game. -/
def losing (x : Position) : Prop := ∀ y, Move x y → ¬ losing y
termination_by total x
decreasing_by exact move_decreases (by assumption)

theorem zero_terminal (y : Position) : ¬ Move ⟨0,0,0,0,0,0⟩ y := by
  rintro ⟨edge, u, v, _, _, hlt, _⟩
  cases edge <;> simp [heights] at hlt

def moves (x : Position) : List Position :=
  Edge.all.flatMap fun edge =>
    let (a,b) := heights x edge
    (List.range (a+1)).flatMap fun u =>
      (List.range (b+1)).flatMap fun v =>
        if u < a ∨ v < b then [replace x u v edge] else []

private theorem mem_moves {x y : Position} : y ∈ moves x ↔ Move x y := by
  have edge_mem (edge : Edge) : edge ∈ Edge.all := by cases edge <;> decide
  simp only [moves, Move, List.mem_flatMap, List.mem_range, edge_mem, true_and]
  constructor
  · rintro ⟨edge, u, hu, v, hv, hy⟩
    split at hy
    · exact ⟨edge, u, v, by omega, by omega, by assumption, by simpa using hy⟩
    · simp at hy
  · rintro ⟨edge, u, v, hu, hv, hlt, rfl⟩
    exact ⟨edge, u, by omega, v, by omega, by simp [hlt]⟩

def InBox (x : Position) : Prop :=
  x.a < 2 ∧ x.b < 4 ∧ x.c < 2 ∧ x.d < 7 ∧ x.e < 2 ∧ x.f < 8

theorem downward_closed {x y : Position} (hx : InBox x) (h : Move x y) : InBox y := by
  obtain ⟨edge, u, v, hu, hv, _, rfl⟩ := h
  cases edge <;> simp only [heights, replace, InBox] at * <;> omega

private def box : List Position :=
  (List.range 2).flatMap fun a =>
    (List.range 4).flatMap fun b =>
      (List.range 2).flatMap fun c =>
        (List.range 7).flatMap fun d =>
          (List.range 2).flatMap fun e =>
            (List.range 8).map fun f => ⟨a,b,c,d,e,f⟩

private theorem in_box {x : Position} (hx : InBox x) : x ∈ box := by
  rcases hx with ⟨ha, hb, hc, hd, he, hf⟩
  cases x
  simp only [box, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨_, ha, _, hb, _, hc, _, hd, _, he, _, hf, rfl⟩

/-- Bit i is the candidate outcome, using the mixed radix sizes of box in row order. -/
private def packed : Nat :=
  139547556074869115976420690682511572488322972059342232993713507219653907050026524747131792365667688439398273304861885701579566616891935756420475220436316731455787593090949963673292318360678082270596974160155598337822308833751795618882323025713629812616235185028117358766335571711986251049295934995806546723963817591203266373428260192291333642725822981538674082593530114922496203783710393938916172167330939294341063079231113445772069049727462609753512995735878325783387769917006042113927666283472039767409672028143928449103273083864612995073

private def candidate (x : Position) : Bool :=
  packed.testBit (((((x.a * 4 + x.b) * 2 + x.c) * 7 + x.d) * 2 + x.e) * 8 + x.f)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem box_size : box.length = 1792 := by decide +kernel

private theorem all_cells_checked :
    box.all (fun x => candidate x == !(moves x).any candidate) = true := by
  decide +kernel

private theorem candidate_rule {x : Position} (hx : InBox x) :
    candidate x = true ↔ ∀ y, Move x y → candidate y ≠ true := by
  have h := List.all_eq_true.mp all_cells_checked x (in_box hx)
  simp only [beq_iff_eq] at h
  rw [h]
  simp [mem_moves]

/-- The checked table gives the true outcome at every state of the downward-closed box. -/
theorem candidate_correct (x : Position) (hx : InBox x) : losing x ↔ candidate x = true := by
  generalize hn : total x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    rw [losing, candidate_rule hx]
    constructor
    · intro h y hy ht
      exact h y hy ((ih (total y) (by rw [← hn]; exact move_decreases hy)
        y (downward_closed hx hy) rfl).mpr ht)
    · intro h y hy ht
      exact h y hy ((ih (total y) (by rw [← hn]; exact move_decreases hy)
        y (downward_closed hx hy) rfl).mp ht)

def witness : Position := ⟨1,3,1,6,1,7⟩

theorem odd_losing_witness : total witness = 19 ∧ total witness % 2 = 1 ∧ losing witness := by
  refine ⟨by decide, by decide, (candidate_correct witness (by simp [InBox, witness])).mpr ?_⟩
  decide +kernel

theorem exists_odd_losing : ∃ x : Position, total x % 2 = 1 ∧ losing x :=
  ⟨witness, odd_losing_witness.2⟩

#print axioms odd_losing_witness
#print axioms exists_odd_losing

end CircularNimOdd
