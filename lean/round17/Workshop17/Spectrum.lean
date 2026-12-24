import Workshop17.Comparison
import Workshop17.ZeckendorfSix

/-! Beyond the minimum winning move: separation, rigidity, and digit tests. -/
namespace Workshop17.Nim
open Workshop17.Zeckendorf

variable {a b n d e k : Nat}

def ThirdWin (k a b n d : Nat) : Prop :=
  0 < d ∧ d ≤ n ∧ Lose k a b (n-d) (k*d)

theorem Lose.down {r s : Nat} (h : Lose k a b n r) (le : s ≤ r) :
    Lose k a b n s :=
  lose_iff.mpr fun x hx => lose_iff.mp h x (Nat.le_trans hx le)

/-- Two winning takes from the same heap cannot be close. The smaller
take would let the opponent reach the larger take's target with a weaker cap. -/
theorem separation (w : ThirdWin k a b n d) (v : ThirdWin k a b n e) (lt : d < e) :
    (k+1)*d < e := by
  have ne := v.2.1
  have reply : Win k a b (n-d) (e-d) := by
    refine ⟨by omega,.inr (.inr ⟨by omega,?_⟩)⟩
    rw [show n-d-(e-d) = n-e by omega]
    exact v.2.2.down (Nat.mul_le_mul_left k (by omega))
  have : k*d < e-d := Nat.lt_of_not_ge fun le => lose_iff.mp w.2.2 _ le reply
  rw [Nat.succ_mul]
  omega

theorem separated (w : Win 2 a a n d) (v : Win 2 a a n e)
    (big : a < d) (lt : d < e) : 3*d < e :=
  separation (k := 2) (a := a) (b := a) (n := n)
    ⟨w.1,third w (by omega)⟩ ⟨v.1,third v (by omega)⟩ lt

/-- A non-total winning take near the upper edge has to land on a
position where only the total take wins. -/
theorem upper_band (big : a < d) (proper : d < n) (hi : n ≤ 7*d+3) :
    Win 2 a a n d ↔ 3*d < n ∧ Sole 2 a a (n-d) (n-d) := by
  constructor
  · intro w
    have gap := equal_gap w big
    refine ⟨by omega,(equal_test (by omega)).mpr ?_⟩
    exact (third w (by omega)).2.down (by omega)
  · rintro ⟨lo,h⟩
    have w := from_sole h (d := d) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at w

/-- For the six-row, the corresponding criterion contains no game predicate. -/
theorem six_upper_band (hn : 342 ≤ n) (proper : d < n) (hi : n ≤ 7*d+3) :
    Win 2 6 6 n d ↔ 3*d < n ∧ ∃ j, 14 ≤ j ∧ n-d+8 = F j := by
  rw [upper_band (by omega) proper hi]
  apply and_congr_right
  intro lo
  rw [sole_iff_six (by omega)]
  constructor
  · rintro (h | h | h | h | h | h | h | ⟨j,hj,h⟩) <;> try omega
    exact ⟨j,hj,by omega⟩
  · rintro ⟨j,hj,h⟩
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨j,hj,by omega⟩))))))

theorem six_peak_loss {x r : Nat} (hx : Z 14 x) (hp : 0 < x) :
    Lose 2 6 6 (x-8) r ↔ r < x-8 ∧ r < F (index x) := by
  have h := verified.at_peak (a := 6) (b := 6) (r := r) (by decide) (by decide)
    (by decide) hx
  change Pred dataTable position 6 6 (x-8) r ↔
    x = 0 ∨ r < x-8-(parent x-8) at h
  rw [verified.classification (by decide) (by decide),h]
  have := (first_of_pos hp).eq
  omega

/-- A large non-total winning size can be read by a cut in n+8:
the remaining positive part uses only high digits, the removed part is
below half the smallest retained digit. -/
theorem six_large (big : 128 ≤ d) (proper : d < n) :
    Win 2 6 6 n d ↔ 3*d < n ∧
      ∃ i, 14 ≤ i ∧ Z i (n-d+8) ∧ 2*d < F i := by
  constructor
  · intro w
    have l := (third w (by omega)).2
    obtain ⟨x,c⟩ := covering (n-d)
    have test := (classify (by decide) (by decide) c (2*d)).mp l
    have bnd := verified.bounded (a := 6) (b := 6) (by decide) (by decide) c
    unfold Entry at test
    split at test
    · rename_i marked
      have eq := ((verified.peak_cell (by decide) (by decide) c).mp marked).2
      change n-d = x-8 at eq
      have xp : 0 < x := by omega
      have u := (six_peak_loss (r := 2*d) c.1 xp).mp (eq ▸ l)
      have f := first_of_pos xp
      rw [show n-d+8 = x by omega]
      exact ⟨by omega,index x,f.upper c.1,f.mem,u.2⟩
    · omega
  · rintro ⟨lo,i,hi,hx,lt⟩
    have h := fib_mono ((first_of_pos (x := n-d+8) (by omega)).upper hx)
    have l := (six_peak_loss (r := 2*d) (hx.weaken hi) (by omega)).mpr
      ⟨by omega,by omega⟩
    rw [Nat.add_sub_cancel] at l
    exact ⟨by omega,.inr (.inr ⟨by omega,l⟩)⟩

end Workshop17.Nim
