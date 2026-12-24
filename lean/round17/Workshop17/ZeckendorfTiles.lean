/-
Problem 03, Sections 2–5. The exact tiling of the nonnegative integers
and the concrete peak positions of the 28 rows.
-/
import Workshop17.Zeckendorf

namespace Workshop17.Zeckendorf

inductive Tile where
  | P | S | O | E
  deriving DecidableEq, Repr

open Tile

def width : Tile → Nat
  | P => 369
  | S => 233
  | O | E => 377

noncomputable def kind (x : Nat) : Tile :=
  if x = 0 then P else if index x = 14 then S else if index x % 2 = 1 then O else E

def start (x : Nat) : Nat := x - 8

def Edge : Tile → Tile → Prop
  | P, S | S, O | O, S | O, E | E, S => True
  | _, _ => False

theorem width_min (t : Tile) : 233 ≤ width t := by cases t <;> decide

theorem fib13 : F 13 = 233 := by decide
theorem fib14 : F 14 = 377 := by decide
theorem fib15 : F 15 = 610 := by decide

theorem positive14 {x : Nat} (hx : Z 14 x) (pos : 0 < x) : 377 ≤ x := by
  have h := hx.minimal pos
  rwa [fib14] at h

theorem kind_zero : kind 0 = P := by simp [kind]

theorem kind_P {x : Nat} : kind x = P ↔ x = 0 := by
  unfold kind
  split
  · simp_all
  · split <;> (try split) <;> simp_all

theorem kind_S {x : Nat} (pos : 0 < x) (i : index x = 14) : kind x = S := by
  simp [kind, Nat.ne_of_gt pos, i]

theorem kind_O {x : Nat} (pos : 0 < x) (i : 14 < index x) (o : index x % 2 = 1) :
    kind x = O := by simp [kind, Nat.ne_of_gt pos, Nat.ne_of_gt i, o]

theorem kind_E {x : Nat} (pos : 0 < x) (i : 14 < index x) (o : index x % 2 = 0) :
    kind x = E := by simp [kind, Nat.ne_of_gt pos, Nat.ne_of_gt i, o]

theorem Next.unique {k x y z : Nat} (a : Next k x y) (b : Next k x z) :
    y = z :=
  Nat.le_antisymm (a.2.2.2 z b.2.1 b.2.2.1) (b.2.2.2 y a.2.1 a.2.2.1)

theorem has_next {k x : Nat} (hk : 2 ≤ k) (hx : Z k x) : ∃ y, Next k x y := by
  rcases hx.split with hi | ⟨t,ht,eq⟩
  · exact ⟨_,(next_high hk hi).1⟩
  · exact ⟨_,(next_low (x := x) (k := k) (t := t) ⟨hk,ht,eq⟩).1⟩

/-- No other lengths or ordered pairs of neighboring tiles can occur. -/
theorem next14 {x y : Nat} (h : Next 14 x y) :
    start y = start x + width (kind x) ∧ Edge (kind x) (kind y) := by
  have hx := h.1
  have xy := h.2.2.1
  have yp : 0 < y := by omega
  by_cases hz : x = 0
  · subst x
    have eq := h.unique (next_high (k := 14) (by decide) (.zero _)).1
    rw [Nat.zero_add] at eq
    have yi : index y = 14 := by rw [eq]; exact (First.single (by decide)).index_eq
    rw [kind_zero, kind_S yp yi, eq, fib14]
    exact ⟨rfl,trivial⟩
  have xp : 0 < x := by omega
  have xm := positive14 hx xp
  have a := first_of_pos xp
  have ix := a.upper hx
  by_cases low : index x = 14
  · rw [low] at a
    obtain ⟨hn, j, t, b, ge, par⟩ := next_low a
    have eq := h.unique hn
    rw [← eq] at b
    have yi := b.index_eq
    rw [kind_S xp low, kind_O yp (by omega) (by omega)]
    rw [show F (14-1) = 233 from fib13] at eq
    exact ⟨by unfold start; simp only [width]; omega, trivial⟩
  have hi : Z 15 x := a.mem.weaken (by omega)
  obtain ⟨hn,j,t,b,ge,par⟩ := next_high (k := 14) (by decide) hi
  have eq := h.unique hn
  rw [← eq] at b
  have yi := b.index_eq
  have hlen : start y = start x + 377 := by
    rw [fib14] at eq
    unfold start; omega
  by_cases odd : index x % 2 = 1
  · rw [kind_O xp (by omega) odd]
    by_cases ylow : index y = 14
    · rw [kind_S yp ylow]; exact ⟨hlen,trivial⟩
    · rw [kind_E yp (by omega) (by omega)]; exact ⟨hlen,trivial⟩
  · have head : First y 14 x := ⟨by decide, a.mem.weaken (by omega), eq⟩
    rw [kind_E xp (by omega) (by omega),kind_S yp head.index_eq]
    exact ⟨hlen,trivial⟩

/-- The tile starting at x-8 contains n (the first tile starts at 0). -/
def Covers (x n : Nat) : Prop :=
  Z 14 x ∧ start x ≤ n ∧ n < start x + width (kind x)

theorem covering (n : Nat) : ∃ x, Covers x n := by
  induction n with
  | zero => exact ⟨0,.zero _,Nat.le_refl _,by rw [kind_zero]; decide⟩
  | succ n ih =>
    obtain ⟨x, hx, xl, xu⟩ := ih
    by_cases high : n+1 < start x + width (kind x)
    · exact ⟨x,hx,by omega,high⟩
    obtain ⟨y, hy⟩ := has_next (by decide) hx
    have := (next14 hy).1
    have := width_min (kind y)
    exact ⟨y,hy.2.1,by omega,by omega⟩

theorem ends_before {x y : Nat} (hx : Z 14 x) (hy : Z 14 y) (lt : x < y) :
    start x + width (kind x) ≤ start y := by
  obtain ⟨z, hz⟩ := has_next (by decide) hx
  have := hz.2.2.2 y hy lt
  rw [← (next14 hz).1]
  unfold start; omega

theorem Covers.unique {x y n : Nat} (a : Covers x n) (b : Covers y n) : x = y := by
  rcases Nat.lt_trichotomy x y with h | h | h
  · have := ends_before a.1 b.1 h
    have := a.2.2; have := b.2.1; omega
  · exact h
  · have := ends_before b.1 a.1 h
    have := a.2.1; have := b.2.2; omega


/-- The predecessor used in an adjacent-table certificate always exists
for x ≠ 0, even at the left boundary of S. -/
theorem predecessor {x : Nat} (hx : Z 14 x) (xp : 0 < x) : ∃ y, Next 14 y x := by
  have xm := positive14 hx xp
  have sp : 0 < start x := by unfold start; omega
  obtain ⟨y, hy, lo, up⟩ := covering (start x - 1)
  have yx : y < x := by unfold start at *; omega
  obtain ⟨z, hz⟩ := has_next (by decide) hy
  have := hz.2.2.2 x hx yx
  have := (next14 hz).1
  have eq : z = x := by
    by_cases lt : z < x
    · have := ends_before hz.2.1 hx lt
      have := width_min (kind z)
      omega
    · omega
  exact ⟨y,eq ▸ hz⟩

theorem pair_coordinates {x n : Nat} (h : Covers x n) (hp : 0 < x) :
    ∃ y, Next 14 y x ∧ Edge (kind y) (kind x) ∧
      n = start y + (width (kind y) + (n - start x)) ∧
      n - start x < width (kind x) := by
  obtain ⟨y,hy⟩ := predecessor h.1 hp
  obtain ⟨sz,edge⟩ := next14 hy
  have := h.2.1; have := h.2.2
  exact ⟨y,hy,edge,by omega,by omega⟩

/-- Every cell reached by a backward jump inside the certified radius
is in precisely the current or the preceding tile. -/
theorem local_jump {x y u d : Nat} (h : Next 14 y x) (hu : u < width (kind x))
    (hd : d ≤ width (kind y) + u) :
    d ≤ start x + u ∧
    ((d ≤ u ∧ Covers x (start x + u - d) ∧ start x + u - d = start x + (u-d)) ∨
     (u < d ∧ Covers y (start x + u - d) ∧
        start x + u - d = start y + (width (kind y) + u - d))) := by
  have := (next14 h).1
  refine ⟨by omega, ?_⟩
  by_cases le : d ≤ u
  · exact .inl ⟨le,⟨h.2.1,by omega,by omega⟩,by omega⟩
  · exact .inr ⟨by omega,⟨h.1,by omega,by omega⟩,by omega⟩

/-- Absolute position of a peak when each tile stores a local position. -/
noncomputable def peak (pos : Tile → Nat) (x : Nat) : Nat :=
  start x + pos (kind x)

/-- P begins at 0. The other tiles begin at x−8. Adding 8 to all
displacements gives the nonnegative coordinates used in comparisons. -/
def adjusted (pos : Tile → Nat) (t : Tile) : Nat :=
  pos t + (if t = P then 8 else 0)

structure Admissible (pos : Tile → Nat) : Prop where
  fits : ∀ t, pos t < width t
  close : ∀ t u, adjusted pos t ≤ adjusted pos u + 17

theorem adjusted_eq {x : Nat} (pos : Tile → Nat) (hx : Z 14 x) :
    peak pos x + 8 = x + adjusted pos (kind x) := by
  by_cases e : x = 0
  · subst x; simp [peak, start, adjusted, kind_zero]
  · have := positive14 hx (by omega)
    unfold peak start adjusted
    rw [ite_eq_right (mt kind_P.mp e)]
    omega

theorem Admissible.spread {pos : Tile → Nat} (h : Admissible pos) :
    Spread 14 17 (peak pos) := by
  intro x y hx hy
  have := adjusted_eq pos hx
  have := adjusted_eq pos hy
  have := h.close (kind x) (kind y)
  omega

theorem Admissible.peak_rule {pos : Tile → Nat} (h : Admissible pos) :
    ParentRule 14 (peak pos) := stability14 h.spread

theorem Admissible.in_tile {pos : Tile → Nat} (h : Admissible pos)
    {x : Nat} (hx : Z 14 x) : Covers x (peak pos x) := by
  have := h.fits (kind x)
  unfold peak
  exact ⟨hx,by omega,by omega⟩

/-- The actual three interval tests of manuscript Section 5.2. -/
def InBounds (t : Tile) (v : Nat) : Prop :=
  match t with
  | P => False -- P has threshold infinity, not a finite number
  | S => 360 ≤ v ∧ v ≤ 394
  | O | E => 593 ≤ v

theorem Admissible.bounds {pos : Tile → Nat} (h : Admissible pos)
    {x : Nat} (hx : Z 14 x) (xp : 0 < x) :
    InBounds (kind x) (peak pos x - peak pos (parent x)) := by
  have a := first_of_pos xp
  have hpar := parent_mem hx xp
  have := h.spread hx hpar
  have := h.spread hpar hx
  have := a.eq
  have := a.upper hx
  by_cases low : index x = 14
  · have hval : F (index x) = 377 := by rw [low, fib14]
    rw [kind_S xp low]
    simp only [InBounds]
    omega
  have ge := fib_mono (i := 15) (j := index x) (by omega)
  rw [fib15] at ge
  by_cases odd : index x % 2 = 1
  · rw [kind_O xp (by omega) odd]; simp only [InBounds]; omega
  · rw [kind_E xp (by omega) (by omega)]; simp only [InBounds]; omega


/-- Local positions of the four exceptional layouts in Section 3. -/
def layout (a b c : Nat) (t : Tile) : Nat :=
  match a,b with
  | 1,6 => if t = P then 3 else 24
  | 3,6 => if t = P then 1 else 26
  | 4,6 => if t = P then 10 else if t = O then 18 else 17
  | 6,6 => 0
  | _,_ => if t = P then c else c+8

theorem layout_ok (a b c : Nat) (hc : c ≤ 35) :
    Admissible (layout a b c) := by
  constructor
  · intro t
    unfold layout
    split <;> cases t <;> simp [width] <;> omega
  · intro t u
    unfold adjusted layout
    split <;> cases t <;> cases u <;> simp <;> omega

theorem six_at_fib {j : Nat} (hj : 14 ≤ j) :
    let p := peak (layout 6 6 0)
    p (F j) = F j - 8 ∧ p (parent (F j)) = 0 ∧
      PeakWin p (F j) 0 ∧ ∀ ⦃y⦄, Z 14 y → PeakWin p (F j) y → y = 0 := by
  have h0 : parent (F j) = 0 := (First.single (by omega)).parent_eq
  have a := (layout_ok 6 6 0 (by decide)).peak_rule
  have z := Z.single hj
  have h := a.2 z (fib_pos (by omega))
  rw [h0] at h
  refine ⟨rfl,by rw [h0]; rfl,h.1,?_⟩
  intro y hy win
  by_cases eq : y = 0
  · exact eq
  have := a.1 (.zero _) hy (by omega)
  have := h.2 hy win
  omega

end Workshop17.Zeckendorf
