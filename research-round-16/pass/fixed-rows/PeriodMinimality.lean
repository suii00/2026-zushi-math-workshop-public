import PeriodicRows

namespace PassNim.FixedRows

def HasShift (f : Nat → Nat) (start period : Nat) : Prop :=
  ∀ b ≥ start, f (b+period) = f b + period

structure LeastRow (r : Row) : Prop where
  positive : 0 < r.period
  holds : HasShift r.atHeap r.start r.period
  divides : ∀ t p, HasShift r.atHeap t p → r.period ∣ p
  earliest : ∀ t p, 0 < p → HasShift r.atHeap t p → r.start ≤ t

theorem HasShift.mul {f : Nat → Nat} {t p : Nat} (h : HasShift f t p) (j : Nat) :
    HasShift f t (p*j) := by
  induction j with
  | zero => intro b hb; simp
  | succ j ih =>
    intro b hb
    rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega), ih _ hb]
    omega

private theorem period_divides (r : Row) (pos : 0 < r.period)
    (witness : ∀ d, 0 < d → d < r.period →
      ∃ x, r.start ≤ x ∧ 32 ≤ x ∧ r.atHeap (x+d) ≠ r.atHeap x+d)
    (t p : Nat) (shift : HasShift r.atHeap t p) : r.period ∣ p := by
  apply Nat.dvd_of_mod_eq_zero
  apply Classical.byContradiction
  intro bad
  let d := p % r.period
  obtain ⟨x, beginAt, bias, differs⟩ := witness d (by dsimp [d]; omega) (Nat.mod_lt _ pos)
  have tall : t ≤ r.period*t := Nat.le_mul_of_pos_left _ pos
  have first := r.shift (b := x) (p := r.period*t) beginAt bias ⟨_,rfl⟩
  have last := r.shift (b := x+d) (p := r.period*(t+p/r.period)) (by omega) (by omega)
    ⟨_,rfl⟩
  have h := shift (x+r.period*t) (by omega)
  have split := Nat.mod_add_div p r.period
  dsimp [d] at last differs
  rw [Nat.mul_add] at last
  rw [show x+r.period*t+p=x+p%r.period+(r.period*t+r.period*(p/r.period)) by omega,
    last, first] at h
  omega

private theorem earliest_start (r : Row) (pos : 0 < r.period)
    (holds : HasShift r.atHeap r.start r.period)
    (last : 0 < r.start → r.atHeap (r.start-1+r.period) ≠ r.atHeap (r.start-1)+r.period)
    (t p : Nat) (hp : 0 < p) (shift : HasShift r.atHeap t p) (divides : r.period ∣ p) :
    r.start ≤ t := by
  apply Nat.le_of_not_gt
  intro before
  obtain ⟨j, rfl⟩ := divides
  cases j with
  | zero => simp at hp
  | succ j =>
    have h := shift (r.start-1) (by omega)
    have he := holds.mul j (r.start-1+r.period) (by omega)
    rw [Nat.mul_succ, show r.start-1+(r.period*j+r.period)=r.start-1+r.period+r.period*j by
      omega, he] at h
    exact last (by omega) (by omega)

def minimumTest (r : Row) (width witnesses : Nat) : Bool :=
  decide (0 < r.period) &&
  (List.range (32-r.start)).all (fun i =>
    r.atHeap (r.start+i+r.period) == r.atHeap (r.start+i)+r.period) &&
  (r.start == 0 || r.atHeap (r.start-1+r.period) != r.atHeap (r.start-1)+r.period) &&
  (List.range (r.period-1)).all fun j =>
    let x := max 32 r.start + (witnesses >>> (width*j)) % (2^width)
    r.atHeap (x+(j+1)) != r.atHeap x+(j+1)

theorem least_of_test (r : Row) (width witnesses : Nat)
    (h : minimumTest r width witnesses = true) : LeastRow r := by
  simp only [minimumTest, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨pos,small⟩,last⟩,all⟩ := h
  have holds : HasShift r.atHeap r.start r.period := by
    intro b hb
    by_cases bias : 32 ≤ b
    · exact r.shift hb bias (Nat.dvd_refl _)
    · have h := List.all_eq_true.1 small (b-r.start) (List.mem_range.2 (by omega))
      simpa [Nat.add_sub_of_le hb] using h
  have divides := period_divides r pos (by
    intro d hd small
    let j := d-1
    let x := max 32 r.start + (witnesses >>> (width*j)) % (2^width)
    have h := List.all_eq_true.1 all j (List.mem_range.2 (by dsimp [j]; omega))
    have ex : j+1 = d := by dsimp [j]; omega
    change (r.atHeap (x+(j+1)) != r.atHeap x+(j+1)) = true at h
    rw [bne_iff_ne, ex] at h
    exact ⟨x, Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right ..),
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right ..), h⟩)
  exact ⟨pos, holds, divides, fun t p hp h => earliest_start r pos holds
    (fun hpos => last.resolve_left (by omega)) t p hp h (divides _ _ h)⟩

def GameShift (a t p : Nat) : Prop :=
  ∀ b ≥ t, ∀ c, Losing true a b c ↔ Losing true a (b+p) (c+p)

structure LeastGamePeriod (a start period : Nat) : Prop where
  positive : 0 < period
  holds : GameShift a start period
  divides : ∀ t p, GameShift a t p → period ∣ p
  earliest : ∀ t p, 0 < p → GameShift a t p → start ≤ t

theorem game_shift_iff {a : Nat} {f : Nat → Nat}
    (link : ∀ b c, Losing true a b c ↔ f b=c) (t p : Nat) :
    GameShift a t p ↔ HasShift f t p := by
  constructor
  · intro hg b hb
    exact (link _ _).1 ((hg b hb _).1 ((link _ _).2 rfl))
  · intro hf b hb c
    rw [link, link, hf b hb, Nat.add_right_cancel_iff]

theorem least_game_period {a : Nat} {r : Row} (least : LeastRow r)
    (link : ∀ b c, Losing true a b c ↔ r.atHeap b=c) :
    LeastGamePeriod a r.start r.period :=
  ⟨least.positive, (game_shift_iff link _ _).2 least.holds,
    fun t p h => least.divides t p ((game_shift_iff link _ _).1 h),
    fun t p hp h => least.earliest t p hp ((game_shift_iff link _ _).1 h)⟩

#print axioms least_of_test
#print axioms least_game_period
end PassNim.FixedRows
