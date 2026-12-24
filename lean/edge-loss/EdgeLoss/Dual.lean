module

public import EdgeLoss.FibDual
public import EdgeLoss.Covers

@[expose] public section

/-!
# All additive tests on cones

Replace the maximum matching on the occupied spares by the fractional
vertex cover test. This gives exactly the intersection of all nonnegative
additive pagoda tests, for every arrangement of pegs on the path.
-/

namespace EdgeLoss.Delivery
open SimpleGraph Finset Nat
open scoped Classical
noncomputable section

variable {Q : Type} {r : ℕ} {H : SimpleGraph (Vertex Q r)}
  {p : Finset (Vertex Q r)} {w : Vertex Q r → ℝ}

private def site (Q : Type) (r i : ℕ) : Vertex Q r := .inr ⟨min i r,by omega⟩

private lemma site_level {i : ℕ} (h : i ≤ r) : level (site Q r i) = i+1 := by
  simp [level,site,min_eq_left h]

private def floorPrice (w : Vertex Q r → ℝ) :=
  max 0 (w (site Q r 1) - w (port Q r))

private def prices (w : Vertex Q r → ℝ) : ℕ → ℝ
  | 0 => floorPrice w
  | i+1 => w (site Q r i)

private lemma prices_at {x : Vertex Q r} (hp : 0 < level x) :
    prices w (level x) = w x := by
  cases x with
  | inl => simp [level] at hp
  | inr i =>
    change w (site Q r i.val) = _
    rw [show site Q r i.val = Sum.inr i from unique_pos
      (site_level (Nat.le_of_lt_succ i.isLt)) hp]

private lemma path_prices (hs : Cone H) (hw : Pagoda H w) (i : ℕ) (hi : i < r) :
    prices w (i+2) ≤ prices w i + prices w (i+1) := by
  cases i with
  | zero =>
    have ha : site Q r 0 = port Q r := by simp [site,port]
    simp only [prices,ha,floorPrice]
    linarith [le_max_right 0 (w (site Q r 1) - w (port Q r))]
  | succ i =>
    have a := site_level (Q := Q) (show i ≤ r by omega)
    have b := site_level (Q := Q) (show i+1 ≤ r by omega)
    have c := site_level (Q := Q) (show i+2 ≤ r by omega)
    exact hw.2 _ _ _ (hs.path (site Q r i) (site Q r (i+1)) (by omega))
      (hs.path _ (site Q r (i+2)) (by omega)) (by intro he; rw [he] at a; omega)

private lemma spare_price (hs : Cone H) (hw : Pagoda H w)
    {x : Vertex Q r} (hx : level x = 0) : floorPrice w ≤ w x := by
  refine max_le (hw.1 _) ?_
  by_cases h : 1 ≤ r
  · have a := site_level (Q := Q) h
    have b : level (port Q r) = 1 := rfl
    exact sub_le_iff_le_add.mpr (hw.2 _ _ _ (hs.path x (port Q r) (by omega))
      (hs.path _ (site Q r 1) (by omega)) (by intro he; rw [he] at hx; omega))
  have he : site Q r 1 = port Q r := by
    have : r = 0 := by omega
    subst r; rfl
  rw [he,sub_self]
  exact hw.1 _

/-- Subtract the common floor from every occupied spare. The remaining
weights, divided by the excess port price, cover every occupied edge. -/
private lemma excess (hs : Cone H) (hw : Pagoda H w) (hf : Fractional H p)
    (ha : 0 ≤ (fib (r+1) : ℝ) - spineMass 0 p) :
    ((fib (r+1) : ℝ) - spineMass 0 p) * (w (port Q r) - 2 * floorPrice w) ≤
      (∑ x ∈ spares p, w x) - (spares p).card * floorPrice w := by
  have hn (x) (hx : x ∈ spares p) : 0 ≤ w x - floorPrice w :=
    sub_nonneg.mpr (spare_price hs hw (mem_filter.mp hx).2)
  have hsum : (∑ x ∈ spares p, (w x - floorPrice w)) =
      (∑ x ∈ spares p, w x) - (spares p).card * floorPrice w := by
    simp [sum_sub_distrib]
  rw [← hsum]
  let d := w (port Q r) - 2 * floorPrice w
  by_cases hd : d ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos ha hd).trans (sum_nonneg hn)
  have hp := lt_of_not_ge hd
  have h := hf (fun x => (w x - floorPrice w) / d)
    (fun x hx => div_nonneg (hn x hx) hp.le) (by
      intro x hx y hy e
      have lx := (mem_filter.mp hx).2
      have ly := (mem_filter.mp hy).2
      have hc : level (port Q r) = 1 := rfl
      have b := hw.2 x y _ e (hs.path y (port Q r) (by omega))
        (by intro he; rw [he] at lx; omega)
      rw [← add_div, le_div_iff₀ hp,one_mul]
      unfold d
      linarith)
  rw [← sum_div] at h
  exact (le_div_iff₀ hp).mp (sub_le_iff_le_add.mpr h)

private lemma shifted_mass (p : Finset (Vertex Q r)) :
    spineMass 2 p = 2 * spineMass 0 p +
      ∑ x ∈ p.filter (fun x => 0 < level x), fib (level x - 1) := by
  unfold spineMass
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun x hx => ?_)
  have hx0 := (mem_filter.mp hx).2
  have he := Nat.fib_add_two (n := level x - 1)
  rw [show level x - 1 + 2 = level x + 1 by omega, Nat.sub_add_cancel hx0] at he
  rw [Nat.fib_add_two,add_zero]
  omega

private lemma test_sparse (hs : Cone H) (hw : Pagoda H w)
    (hm : fib (r+3) ≤ mass p) (hf : Fractional H p)
    (ht : target Q r ∉ p)
    (hi : ∀ x ∈ p, ∀ y ∈ p, 0 < level x → level y ≠ level x + 1) :
    w (target Q r) ≤ ∑ x ∈ p, w x := by
  let S := p.filter fun x => 0 < level x
  have hn (x) (hx : x ∈ S) := (mem_filter.mp hx).2
  have ha : spineMass 0 p ≤ fib (r+1) := by
    refine Nat.le_of_add_right_le (sparse hn
      (fun x hx y hy => hi x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (hn x hx))
      (r+1) 0 (by omega) ?_)
    intro x hx
    exact lt_of_le_of_ne (level_le x) (fun he =>
      ht (unique_pos (y := target Q r) he (Nat.succ_pos r) ▸ (mem_filter.mp hx).1))
  have he := excess hs hw hf (sub_nonneg.mpr (by exact_mod_cast ha))
  have hc : 2 * ((fib (r+1):ℝ) - spineMass 0 p) +
      ((fib r:ℝ) - (∑ x ∈ S, fib (level x - 1) : ℕ)) ≤ (spares p).card := by
    rw [mass_parts,shifted_mass] at hm
    have id : fib (r+3) = 2 * fib (r+1) + fib r := by
      rw [fib_add_two,fib_add_two]; omega
    rw [id] at hm
    have h : 2 * (fib (r+1):ℝ) + fib r ≤
        (spares p).card + (2 * (spineMass 0 p:ℝ) + (∑ x ∈ S, fib (level x - 1) : ℕ)) := by
      exact_mod_cast hm
    linarith only [h]
  have hd := fib_dual (path_prices hs hw) ht hi
  have hsum : (∑ x ∈ S, prices w (level x)) + (∑ x ∈ spares p, w x) = ∑ x ∈ p, w x := by
    rw [sum_congr (s₂ := S) (g := w) rfl (fun x hx => prices_at (hn x hx))]
    simpa [S,spares] using sum_filter_add_sum_filter_not p (fun x => 0 < level x) w
  have ht' : prices w (r+1) = w (target Q r) :=
    prices_at (x := target Q r) (Nat.succ_pos r)
  have hp : prices w 1 = w (port Q r) := prices_at (x := port Q r) (Nat.succ_pos 0)
  rw [ht',hp,show prices w 0 = floorPrice w from rfl] at hd
  have h₀ : 0 ≤ floorPrice w := le_max_left _ _
  unfold S at *
  linarith only [hd,hsum,he,mul_le_mul_of_nonneg_right hc h₀]

/-- On a cone, all nonnegative additive pagoda tests together detect
precisely mass and fractional covers. Compare `cone_iff`, which needs
the matching number instead. -/
theorem all_pagodas (hs : Cone H) :
    (∀ w, Pagoda H w → w (target Q r) ≤ ∑ x ∈ p, w x) ↔
    fib (r+3) ≤ mass p ∧ Fractional H p := by
  refine ⟨cover_necessary hs,?_⟩
  induction hk : p.card using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    rintro ⟨hm,hf⟩ w hw
    by_cases ht : target Q r ∈ p
    · exact single_le_sum (fun x _ => hw.1 x) ht
    by_contra hbad
    apply hbad
    apply test_sparse hs hw hm hf ht
    apply path_pair _ ht
    intro x hx y hy a b z c
    by_contra hz
    have e := hs.path x y b
    have f := hs.path y z c
    let q := insert z ((p.erase x).erase y)
    have hq : spares q = spares p := by
      ext v
      simp only [spares,q,mem_filter,mem_insert,mem_erase]
      grind
    obtain ⟨h₁,hk'⟩ := jump_weight weight e.ne hx hy hz (q := q) rfl
    have h₂ := (jump_weight (fun x => fib (level x)) e.ne hx hy hz (q := q) rfl).1
    have h₃ : weight z = weight x + weight y := by
      simp only [weight,c,b]; exact fib_add_two
    have h₄ : fib (level z) = fib (level x) + fib (level y) := by
      rw [c,b]; exact fib_add_two
    have hm' : mass q = mass p := by unfold mass; omega
    have hf' : spineMass 0 q = spineMass 0 p := by
      have eq : matchNum H (spares q) = matchNum H (spares p) := by rw [hq]
      have e' : reserve H q = reserve H p := by unfold reserve; omega
      rw [reserve_parts,reserve_parts,hq] at e'
      exact Nat.add_left_cancel e'
    apply hbad
    refine (ih q.card (hk'.trans_eq hk) (p := q) rfl ⟨hm.trans_eq hm'.symm,?_⟩ w hw).trans ?_
    · unfold Fractional; rw [hq,hf']; exact hf
    have hb : y ∈ p.erase x := mem_erase.mpr ⟨e.ne.symm,hy⟩
    have hc : z ∉ (p.erase x).erase y := by simp [hz]
    unfold q
    rw [sum_insert hc]
    linarith only [sum_erase_add _ w hx, sum_erase_add _ w hb, hw.2 _ _ _ e f
      (show x ≠ z from fun he => hz (he ▸ hx))]

#print axioms all_pagodas
end
end EdgeLoss.Delivery
