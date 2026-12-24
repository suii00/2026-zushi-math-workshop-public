/-
Problem 03. From the finite certificate to the actual game predicate.
No conclusion in this file assumes a recurrence beyond the individual
finite tests in Certificate. Supplying the certificate is separate.
-/
import Workshop17.ZeckendorfLocal
import Workshop17.Fibonacci

namespace Workshop17.Zeckendorf
open Tile

abbrev Layout := Nat → Nat → Tile → Nat

def Entry (T : Table) (pos : Layout) (a b x u r : Nat) : Prop :=
  if T a b (kind x) u = 0 then
    x = 0 ∨ r < peak (pos a b) x - peak (pos a b) (parent x)
  else r < T a b (kind x) u

/-- The proposed infinite classification from the four finite tables. -/
def Pred (T : Table) (pos : Layout) (a b n r : Nat) : Prop :=
  ∃ x, Covers x n ∧ Entry T pos a b x (n-start x) r

def ModelWin (T : Table) (pos : Layout) (a b n d : Nat) : Prop :=
  0 < d ∧ (d ≤ a ∧ Pred T pos (a-d) b n (2*d) ∨
           d ≤ b ∧ Pred T pos a (b-d) n (2*d) ∨
           d ≤ n ∧ Pred T pos a b (n-d) (2*d))

/-- Realize the preceding tile, or a dummy tile when x is zero. -/
def Frame (y x : Nat) : Prop := (y = 0 ∧ x = 0) ∨ Next 14 y x

theorem frame_for {x : Nat} (hx : Z 14 x) : ∃ y, Frame y x := by
  by_cases h : x = 0
  · exact ⟨0, .inl ⟨rfl,h⟩⟩
  obtain ⟨y,hy⟩ := predecessor hx (by omega)
  exact ⟨y,.inr hy⟩

theorem Frame.window {x y : Nat} (h : Frame y x) : window (kind y) (kind x) := by
  rcases h with ⟨rfl,rfl⟩ | hn
  · exact .inr ⟨kind_zero,kind_zero⟩
  · exact .inl (next14 hn).2

variable {T : Table} {pos : Layout} {on : Nat → Nat → Bool}
variable {x y z n a b r d u : Nat}

theorem Covers.offset (h : Covers x n) : n-start x < width (kind x) := by
  have := h.2.1; have := h.2.2; omega

theorem Frame.enough (h : Frame y x) (c : Covers x n)
    (hd : d ≤ room (kind y) (kind x) + (n-start x)) : d ≤ n := by
  have := c.2.1
  rcases h with ⟨rfl,rfl⟩ | hn
  · simp [kind_zero,room,start] at hd; exact hd
  · have := (next14 hn).1
    unfold room at hd
    split at hd <;> omega

theorem Frame.backward (h : Frame y x) (c : Covers x n)
    (hd : d ≤ room (kind y) (kind x) + (n-start x)) :
    ∃ z, Covers z (n-d) ∧
      target (kind y) (kind x) (n-start x) d = (kind z, n-d-start z) := by
  have lo := c.2.1
  have hi := c.2.2
  by_cases short : d ≤ n-start x
  · refine ⟨x, ⟨c.1, by omega, by omega⟩, ?_⟩
    rw [target,ite_eq_left short,show n-start x-d=n-d-start x by omega]
  rcases h with ⟨rfl,rfl⟩ | hn
  · simp [kind_zero,room,start] at hd short; omega
  · have sz := (next14 hn).1
    have dist : d ≤ width (kind y) + (n-start x) := by
      unfold room at hd; split at hd <;> omega
    refine ⟨y, ⟨hn.1, by omega, by omega⟩, ?_⟩
    rw [target,ite_eq_right short,show width (kind y)+(n-start x)-d = n-d-start y by omega]

theorem pred_iff (c : Covers x n) :
    Pred T pos a b n r ↔ Entry T pos a b x (n-start x) r := by
  constructor
  · rintro ⟨y,hy,he⟩
    have := hy.unique c
    subst y; exact he
  · exact fun h => ⟨x,c,h⟩

theorem Admissible.interval (p : Admissible (pos a b)) (hx : Z 14 x) :
    (certain (kind x) (T a b (kind x) u) r → Entry T pos a b x u r) ∧
    (Entry T pos a b x u r → possible (kind x) (T a b (kind x) u) r) := by
  unfold Entry certain possible
  by_cases e : T a b (kind x) u = 0
  · rw [ite_eq_left e,ite_eq_left e,ite_eq_left e]
    by_cases zero : x = 0
    · subst x; simp [kind_zero]
    have h := p.bounds hx (by omega)
    cases t : kind x <;> rw [t] at h <;> simp [InBounds,zero] at h ⊢ <;> omega
  · simp [e]

namespace Certificate

variable (cert : Certificate T on pos)
include cert

theorem get_checked (ha : a ≤ 6) (hb : b ≤ 6) (h : Frame y x) (c : Covers x n) :
    Checked T (kind y) (kind x) a b (n-start x) :=
  cert.cells _ _ ha hb _ _ h.window _ c.offset

theorem bounded (ha : a ≤ 6) (hb : b ≤ 6) (c : Covers x n) :
    T a b (kind x) (n-start x) ≤ 256 := by
  obtain ⟨y,hy⟩ := frame_for c.1
  exact (cert.get_checked ha hb hy c).1

theorem certain_pred (ha : a ≤ 6) (hb : b ≤ 6) (c : Covers x n)
    (h : certain (kind x) (T a b (kind x) (n-start x)) r) : Pred T pos a b n r :=
  (pred_iff c).mpr (((cert.valid _ _ ha hb).interval c.1).1 h)

theorem pred_possible (ha : a ≤ 6) (hb : b ≤ 6) (c : Covers x n)
    (h : Pred T pos a b n r) : possible (kind x) (T a b (kind x) (n-start x)) r :=
  ((cert.valid _ _ ha hb).interval c.1).2 ((pred_iff c).mp h)

theorem guaranteed_win (ha : a ≤ 6) (hb : b ≤ 6) (fr : Frame y x)
    (c : Covers x n) (hp : 0 < d)
    (g : guaranteed T (kind y) (kind x) a b (n-start x) d) :
    ModelWin T pos a b n d := by
  refine ⟨hp,?_⟩
  rcases g with ⟨le,h⟩ | ⟨le,h⟩ | ⟨le,h⟩
  · exact .inl ⟨le,cert.certain_pred (by omega) hb c h⟩
  · exact .inr (.inl ⟨le,cert.certain_pred ha (by omega) c h⟩)
  · obtain ⟨z,hz,eq⟩ := fr.backward c le
    rw [eq] at h
    exact .inr (.inr ⟨fr.enough c le,cert.certain_pred ha hb hz h⟩)


theorem peak_cell (ha : a ≤ 6) (hb : b ≤ 6) (c : Covers x n) :
    T a b (kind x) (n-start x) = 0 ↔
      on a b = true ∧ n = peak (pos a b) x := by
  rw [cert.pattern a b ha hb _ _ c.offset]
  have := c.2.1
  unfold peak
  apply and_congr_right; intro _; omega

theorem at_peak (ha : a ≤ 6) (hb : b ≤ 6) (live : on a b = true) (hx : Z 14 x) :
    Pred T pos a b (peak (pos a b) x) r ↔
      x = 0 ∨ r < peak (pos a b) x - peak (pos a b) (parent x) := by
  have c := (cert.valid a b ha hb).in_tile hx
  rw [pred_iff c, Entry, ite_eq_left ((cert.peak_cell ha hb c).mpr ⟨live,rfl⟩)]

theorem win_at_peak (ha : a ≤ 6) (hb : b ≤ 6) (live : on a b = true)
    (hx : Z 14 x) (xp : 0 < x) :
    ModelWin T pos a b (peak (pos a b) x)
      (peak (pos a b) x - peak (pos a b) (parent x)) := by
  have win := ((cert.valid a b ha hb).peak_rule.2 hx xp).1
  have := win.1
  refine ⟨by omega,.inr (.inr ⟨by omega,?_⟩)⟩
  rw [show peak (pos a b) x - (peak (pos a b) x - peak (pos a b) (parent x)) =
    peak (pos a b) (parent x) by omega]
  exact (cert.at_peak ha hb live (parent_mem hx xp)).mpr win.2

theorem no_peak_jump (ha : a ≤ 6) (hb : b ≤ 6) (live : on a b = true)
    (hx : Z 14 x) (hz : Z 14 z)
    (src : Pred T pos a b (peak (pos a b) x) r)
    (dst : Pred T pos a b (peak (pos a b) z) (2*d))
    (hp : 0 < d) (dr : d ≤ r) (jump : peak (pos a b) x = peak (pos a b) z + d) :
    False := by
  have rule := (cert.valid a b ha hb).peak_rule
  have xp : 0 < x := by
    by_cases zero : x = 0
    · subst x
      by_cases zeq : z = 0
      · subst z; omega
      · have := rule.1 hx hz (by omega); omega
    · omega
  have won : PeakWin (peak (pos a b)) x z := by
    refine ⟨by omega, ?_⟩
    rw [show peak (pos a b) x - peak (pos a b) z = d by omega]
    exact (cert.at_peak ha hb live hz).mp dst
  have := (rule.2 hx xp).2 hz won
  have := (cert.at_peak ha hb live hx).mp src
  omega

theorem win_of_not_pred (ha : a ≤ 6) (hb : b ≤ 6)
    (bad : ¬Pred T pos a b n r) : ∃ d, d ≤ r ∧ ModelWin T pos a b n d := by
  obtain ⟨x,c⟩ := covering n
  have h : ¬ Entry T pos a b x (n-start x) r := fun w => bad ((pred_iff c).mpr w)
  unfold Entry at h
  split at h
  · rename_i marked
    obtain ⟨live, eq⟩ := (cert.peak_cell ha hb c).mp marked
    rw [eq]
    exact ⟨_,by omega,cert.win_at_peak ha hb live c.1 (by omega)⟩
  · rename_i regular
    obtain ⟨y,fr⟩ := frame_for c.1
    have g := (cert.get_checked ha hb fr c).2.2.1 regular
    exact ⟨_,by omega,cert.guaranteed_win ha hb fr c (by omega) g⟩

theorem no_win_of_pred (ha : a ≤ 6) (hb : b ≤ 6)
    (src : Pred T pos a b n r) (dr : d ≤ r) (win : ModelWin T pos a b n d) : False := by
  obtain ⟨x,c⟩ := covering n
  obtain ⟨y,fr⟩ := frame_for c.1
  have ck := cert.get_checked ha hb fr c
  have hp := win.1
  have small : T a b (kind x) (n-start x) = 0 ∨ d < T a b (kind x) (n-start x) := by
    have h := (pred_iff c).mp src
    unfold Entry at h
    split at h <;> omega
  have deny : (T a b (kind x) (n-start x) = 0 → d ≤ 127) →
      ¬ threat T (kind y) (kind x) a b (n-start x) d := by
    intro h
    exact ck.2.2.2 d hp (by split <;> omega) small
  rcases win.2 with ⟨le,w⟩ | ⟨le,w⟩ | ⟨le,w⟩
  · exact deny (by omega) (.inl ⟨le,cert.pred_possible (by omega) hb c w⟩)
  · exact deny (by omega) (.inr (.inl ⟨le,cert.pred_possible ha (by omega) c w⟩))
  obtain ⟨z,cz⟩ := covering (n-d)
  by_cases both : T a b (kind x) (n-start x) = 0 ∧ T a b (kind z) (n-d-start z) = 0
  · obtain ⟨live,from_eq⟩ := (cert.peak_cell ha hb c).mp both.1
    have to_eq := ((cert.peak_cell ha hb cz).mp both.2).2
    rw [from_eq] at src
    rw [to_eq] at w
    exact cert.no_peak_jump ha hb live c.1 cz.1 src w hp dr (by omega)
  have low : T a b (kind x) (n-start x) = 0 → d ≤ 127 := by
    intro marked
    have h := (pred_iff cz).mp w
    rw [Entry, ite_eq_right (show T a b (kind z) (n-d-start z) ≠ 0 by omega)] at h
    have := cert.bounded ha hb cz
    omega
  have dist : d ≤ room (kind y) (kind x) + (n-start x) := by
    have rad := ck.2.1
    unfold room
    split
    · rename_i pt
      have eq := kind_P.mp pt
      subst x; simp [start]; exact le
    · rename_i notp
      rcases rad with he | bound
      · exact False.elim (notp he)
      · split at bound <;> omega
  obtain ⟨z',cz',eq⟩ := fr.backward c dist
  have zeq := cz'.unique cz
  subst z'
  refine deny low (.inr (.inr ⟨dist,?_⟩))
  rw [eq]
  exact ⟨by simp only; omega,cert.pred_possible ha hb cz w⟩


/-- Section 5, the bridge from the two local inequalities to actual play.
The induction parameter is the total number of stones, not the cap. -/
theorem classification (ha : a ≤ 6) (hb : b ≤ 6) (n r : Nat) :
    Nim.Lose 2 a b n r ↔ Pred T pos a b n r := by
  generalize e : a+b+n = total
  induction total using Nat.strongRecOn generalizing a b n r with
  | ind total ih =>
    rw [Nim.lose_iff]
    have equiv : ∀ d, Nim.Win 2 a b n d ↔ ModelWin T pos a b n d := by
      intro d
      by_cases hp : 0 < d
      · unfold Nim.Win ModelWin
        have wA : (d ≤ a ∧ Nim.Lose 2 (a-d) b n (2*d)) ↔
            (d ≤ a ∧ Pred T pos (a-d) b n (2*d)) := by
          apply and_congr_right
          intro h
          exact ih (a-d+b+n) (by omega) (by omega) hb n (2*d) rfl
        have wB : (d ≤ b ∧ Nim.Lose 2 a (b-d) n (2*d)) ↔
            (d ≤ b ∧ Pred T pos a (b-d) n (2*d)) := by
          apply and_congr_right
          intro h
          exact ih (a+(b-d)+n) (by omega) ha (by omega) n (2*d) rfl
        have wN : (d ≤ n ∧ Nim.Lose 2 a b (n-d) (2*d)) ↔
            (d ≤ n ∧ Pred T pos a b (n-d) (2*d)) := by
          apply and_congr_right
          intro h
          exact ih (a+b+(n-d)) (by omega) ha hb (n-d) (2*d) rfl
        rw [wA,wB,wN]
      · simp [Nim.Win,ModelWin,hp]
    constructor
    · intro h
      by_cases good : Pred T pos a b n r
      · exact good
      obtain ⟨d,le,w⟩ := cert.win_of_not_pred ha hb good
      exact False.elim (h d le ((equiv d).mpr w))
    · intro h d le w
      exact cert.no_win_of_pred ha hb h le ((equiv d).mp w)


end Certificate
end Workshop17.Zeckendorf
