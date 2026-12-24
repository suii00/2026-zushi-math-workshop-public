module

public import EdgeLoss.Ready

@[expose] public section

/-!
# Protecting an independent set under forward play

The other pegs have too little total golden weight to reach a
neighbour of the protected set. Therefore every jump is entirely
among those other pegs. The position need not itself be terminal.
-/

namespace EdgeLoss

open SimpleGraph Finset Relation Real
open scoped Classical goldenRatio

variable {n d g k : ℕ} {H : SimpleGraph (Fin n)} {T I J : Finset (Fin n)}

private lemma dec_weight {a b : ℕ} (h : a ≤ b) :
    (φ ^ b)⁻¹ ≤ (φ ^ a)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ one_lt_goldenRatio.le h)

private lemma step_weight (ht : T.card < n) (hc : H.Connected) {a b c : Fin n}
    (e : H.Adj a b) (f : H.Adj b c) :
    (φ ^ depth H T c)⁻¹ ≤ (φ ^ depth H T a)⁻¹ + (φ ^ depth H T b)⁻¹ := by
  have ha := depth_adj_le hc ht e
  have hb := depth_adj_le hc ht f
  refine le_trans ?_ (add_le_add
    (dec_weight (show depth H T a ≤ depth H T c + 2 by omega)) (dec_weight hb))
  have aux (x : ℝ) (hx : 0 < x) (hs : x ^ 2 = x + 1) (m : ℕ) :
      (x ^ m)⁻¹ ≤ (x ^ (m+2))⁻¹ + (x ^ (m+1))⁻¹ := by
    rw [pow_add, pow_succ x m, mul_inv, mul_inv, ← mul_add]
    have hxe : (x^2)⁻¹ + x⁻¹ = 1 := by field_simp; linarith
    rw [hxe,mul_one]
  exact aux φ goldenRatio_pos goldenRatio_sq _

private lemma gap_step (ht : T.card < n) (hc : H.Connected)
    (hi : H.IsIndepSet (I : Set (Fin n))) (hl : ∀ x ∈ I, depth H T x ≤ d)
    (hJ : (∑ x ∈ J, (φ ^ depth H T x)⁻¹) < (φ ^ (d+1))⁻¹)
    {p : Finset (Fin n)} (hp : Jump H (I ∪ J) p) :
    ∃ K, p = I ∪ K ∧ K.card < J.card ∧
      (∑ x ∈ K, (φ ^ depth H T x)⁻¹) < (φ ^ (d+1))⁻¹ := by
  have deep (x) (hx : x ∈ J) : d+1 < depth H T x := by
    by_contra! h
    have hw := single_le_sum (f := fun y => (φ ^ depth H T y)⁻¹)
      (fun _ _ => by positivity) hx
    exact hJ.not_ge ((dec_weight h).trans hw)
  have protect {x y} (h : H.Adj x y) (hx : x ∈ I ∪ J) : y ∉ I := by
    intro hy
    rcases mem_union.mp hx with h' | h'
    · exact hi h' hy h.ne h
    have := depth_adj_le hc ht h
    have := hl y hy
    have := deep x h'
    omega
  obtain ⟨a,b,c,e,f,ha,hb,hc',rfl⟩ := jump_fin.mp hp
  have na := protect e.symm hb
  have nb := protect e ha
  have aJ := (mem_union.mp ha).resolve_left na
  have bJ := (mem_union.mp hb).resolve_left nb
  have bJ' : b ∈ J.erase a := mem_erase.mpr ⟨e.ne.symm,bJ⟩
  have nc : c ∉ (J.erase a).erase b :=
    fun h => hc' (mem_union_right _ (mem_erase.mp (mem_erase.mp h).2).2)
  refine ⟨insert c ((J.erase a).erase b), ?_, ?_, ?_⟩
  · rw [erase_union_distrib,erase_eq_of_notMem na,erase_union_distrib,erase_eq_of_notMem nb]
    ext x
    simp only [mem_union,mem_insert]
    tauto
  · rw [card_insert_of_notMem nc]
    have := card_erase_add_one aJ
    have := card_erase_add_one bJ'
    omega
  · have hw := step_weight ht hc e f
    rw [← sum_erase_add _ _ aJ,← sum_erase_add _ _ bJ'] at hJ
    rw [sum_insert nc]
    linarith

/-- A weight version of the protection principle. No choice of a
successful continuation is assumed at the intermediate position. -/
theorem gap_weight (ht : T.card < n) (hc : H.Connected)
    (hi : H.IsIndepSet (I : Set (Fin n))) (hl : ∀ x ∈ I, depth H T x ≤ d)
    (hJ : (∑ x ∈ J, (φ ^ depth H T x)⁻¹) < (φ ^ (d+1))⁻¹)
    (hp : ∃ x, ReflTransGen (Jump H) ({x} : Finset (Fin n))ᶜ (I ∪ J)) :
    I.card ≤ F H := by
  induction h : J.card using Nat.strong_induction_on generalizing J with
  | ind m ih =>
    obtain ⟨v,hv⟩ := hp
    by_cases hj : ∃ p, Jump H (I ∪ J) p
    · obtain ⟨p,step⟩ := hj
      obtain ⟨K,rfl,hK,wK⟩ := gap_step ht hc hi hl hJ step
      exact ih _ (show K.card < m by omega) wK ⟨v,hv.tail step⟩ rfl
    · apply (card_le_card (subset_union_left (s₁ := I) (s₂ := J))).trans
      apply le_F
      refine ⟨⟨v,?_⟩,hj⟩
      convert hv using 1
      ext
      simp

/-- A thin group beyond a sufficiently wide empty strip cannot
interact with the protected independent set. -/
theorem gap (ht : T.card < n) (hc : H.Connected)
    (hi : H.IsIndepSet (I : Set (Fin n))) (hl : ∀ x ∈ I, depth H T x ≤ d)
    (hh : ∀ x ∈ J, d + g < depth H T x) (hj : J.card ≤ k)
    (hg : (k : ℝ) < φ ^ g)
    (hp : ∃ x, ReflTransGen (Jump H) ({x} : Finset (Fin n))ᶜ (I ∪ J)) :
    I.card ≤ F H := by
  refine gap_weight ht hc hi hl ?_ hp
  have hh' : (J.card : ℝ) < φ ^ g := (Nat.cast_le.mpr hj).trans_lt hg
  calc
    _ ≤ ∑ _x ∈ J, (φ ^ (d+1+g))⁻¹ := by
      apply sum_le_sum
      intro x hx
      have := hh x hx
      exact dec_weight (by omega)
    _ = (J.card : ℝ) * (φ ^ (d+1+g))⁻¹ := by simp
    _ < φ ^ g * (φ ^ (d+1+g))⁻¹ := by gcongr
    _ = _ := by rw [pow_add]; field_simp

#print axioms gap_weight
#print axioms gap

end EdgeLoss
