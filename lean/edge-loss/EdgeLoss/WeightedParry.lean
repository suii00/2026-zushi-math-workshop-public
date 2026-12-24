module

public import EdgeLoss.Ready

@[expose] public section

/-!
# 問題13　独立集合を守る応手の重み付き評価

集合 J の二駒を使った手の着地点が I の駒に接するなら、
その駒で着地点を越えて、空いた中間点へ直ちに跳び返す。
I の駒を一つ失うが、J の重みも最初の出発点の分だけ減る。
-/

namespace EdgeLoss

open SimpleGraph Finset Relation Real
open scoped Classical goldenRatio

variable {n d g : ℕ} {H : SimpleGraph (Fin n)} {T I J : Finset (Fin n)}

/-- A reachable union of a protected independent set I and uncontrolled pegs J.
Only the two-step paths with distinct endpoints need to satisfy the inequalities.
No independence assumption is imposed on J. -/
theorem weighted_parry (w : Fin n → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hstep : ∀ {a b c}, H.Adj a b → H.Adj b c → a ≠ c → w c ≤ w a + w b)
    (hi : H.IsIndepSet (I : Set (Fin n))) (hd : Disjoint I J)
    (he : ∀ x ∈ I, ∀ y ∈ J, ¬ H.Adj x y)
    (hcost : ∀ {a b c}, H.Adj a b → H.Adj b c → a ≠ c →
      (∃ i ∈ I, H.Adj i c) → 1 ≤ w a)
    (hp : ∃ x, ReflTransGen (Jump H) ({x} : Finset (Fin n))ᶜ (I ∪ J)) :
    (I.card : ℝ) ≤ (F H : ℝ) + ∑ x ∈ J, w x := by
  induction h : J.card using Nat.strong_induction_on generalizing I J with
  | ind m ih =>
    obtain ⟨v,hv⟩ := hp
    by_cases hj : ∃ p, Jump H (I ∪ J) p
    case neg =>
      have hf : Finish H (I ∪ J) := by
        refine ⟨⟨v,?_⟩,hj⟩
        convert hv using 1
        ext
        simp
      have h₁ : I.card ≤ F H := (card_le_card subset_union_left).trans (le_F hf)
      exact (Nat.cast_le.mpr h₁).trans
        (le_add_of_nonneg_right (sum_nonneg fun x _ => hw x))
    obtain ⟨p,step⟩ := hj
    have protect {x y} (e : H.Adj x y) (hy : y ∈ I ∪ J) : x ∉ I := by
      intro hx
      rcases mem_union.mp hy with h' | h'
      · exact hi hx h' e.ne e
      · exact he x hx y h' e
    obtain ⟨a,b,c,e,f,ha,hb,hc,rfl⟩ := jump_fin.mp step
    have ac : a ≠ c := fun eq => hc (eq ▸ ha)
    have na := protect e hb
    have nb := protect e.symm ha
    have aJ := (mem_union.mp ha).resolve_left na
    have bJ := (mem_union.mp hb).resolve_left nb
    have bJ' : b ∈ J.erase a := mem_erase.mpr ⟨e.ne.symm,bJ⟩
    have ca := card_erase_add_one aJ
    have cb := card_erase_add_one bJ'
    have nc : c ∉ (J.erase a).erase b :=
      fun h => hc (mem_union_right _ (mem_erase.mp (mem_erase.mp h).2).2)
    let K := (J.erase a).erase b
    have hs : K ⊆ J := (erase_subset _ _).trans (erase_subset _ _)
    have play : ReflTransGen (Jump H) ({v} : Finset (Fin n))ᶜ (insert c (I ∪ K)) := by
      have h' := hv.tail step
      rw [erase_union_distrib,erase_eq_of_notMem na,erase_union_distrib,erase_eq_of_notMem nb] at h'
      exact h'
    by_cases threat : ∃ i ∈ I, H.Adj i c
    · obtain ⟨i,hi',e'⟩ := threat
      have paid := hcost e f ac ⟨i,hi',e'⟩
      have reply : Jump H (insert c (I ∪ K)) (I.erase i ∪ J.erase a) := by
        refine jump_fin.mpr ⟨i,c,b,e',f.symm,mem_insert_of_mem (mem_union_left _ hi'),
          mem_insert_self _ _,?_,?_⟩
        · simp [K,nb,f.ne]
        · have ci : c ∉ I := fun h => hc (mem_union_left _ h)
          have cj : c ∉ J := fun h => hc (mem_union_right _ h)
          have ij : i ∉ J := disjoint_left.mp hd hi'
          ext x
          simp only [mem_insert,mem_erase,mem_union,K]
          grind
      have sub := erase_subset i I
      have sub' := erase_subset a J
      have h' := ih _ (show (J.erase a).card < m by omega)
        (I := I.erase i) (fun _ hx _ hy => hi (sub hx) (sub hy))
        (hd.mono sub sub') (fun x hx y hy => he x (sub hx) y (sub' hy))
        (fun hab hbc hac hit => hcost hab hbc hac
          (by obtain ⟨j,hj,hadj⟩ := hit; exact ⟨j,sub hj,hadj⟩))
        ⟨v,play.tail reply⟩ rfl
      rw [← sum_erase_add _ w aJ, ← card_erase_add_one hi', Nat.cast_add, Nat.cast_one]
      linarith only [h', paid]
    · have count : (insert c K).card = m-1 := by
        rw [card_insert_of_notMem nc]
        omega
      have disj : Disjoint I (insert c K) := by
        refine disjoint_left.mpr fun i hI hJ => ?_
        rcases mem_insert.mp hJ with rfl | hJ
        · exact hc (mem_union_left _ hI)
        · exact disjoint_left.mp hd hI (hs hJ)
      have noedge : ∀ i ∈ I, ∀ j ∈ insert c K, ¬ H.Adj i j := by
        intro i hI j hJ
        rcases mem_insert.mp hJ with rfl | hJ
        · exact fun h' => threat ⟨i,hI,h'⟩
        · exact he i hI j (hs hJ)
      rw [show insert c (I ∪ K) = I ∪ insert c K by ext; simp] at play
      have h' := ih _ (show m-1 < m by omega) hi disj noedge hcost ⟨v,play⟩ count
      rw [sum_insert nc] at h'
      rw [← sum_erase_add _ w aJ, ← sum_erase_add _ w bJ']
      linarith only [h', hstep e f ac]

private lemma parry_dec_weight {a b : ℕ} (h : a ≤ b) :
    (φ ^ b)⁻¹ ≤ (φ ^ a)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ one_lt_goldenRatio.le h)

private lemma parry_step_weight (ht : T.card < n) (hc : H.Connected) {a b c : Fin n}
    (e : H.Adj a b) (f : H.Adj b c) :
    (φ ^ depth H T c)⁻¹ ≤ (φ ^ depth H T a)⁻¹ + (φ ^ depth H T b)⁻¹ := by
  have ha := depth_adj_le hc ht e
  have hb := depth_adj_le hc ht f
  refine le_trans ?_ (add_le_add
    (parry_dec_weight (show depth H T a ≤ depth H T c + 2 by omega)) (parry_dec_weight hb))
  have aux (x : ℝ) (hx : 0 < x) (hs : x ^ 2 = x + 1) (m : ℕ) :
      (x ^ m)⁻¹ ≤ (x ^ (m+2))⁻¹ + (x ^ (m+1))⁻¹ := by
    rw [pow_add, pow_succ x m, mul_inv, mul_inv, ← mul_add]
    have hxe : (x^2)⁻¹ + x⁻¹ = 1 := by field_simp; linarith
    rw [hxe,mul_one]
  exact aux φ goldenRatio_pos goldenRatio_sq _

/-- With g empty layers and g ≥ 1, each peg beyond the strip costs
at most φ² / φᵍ protected pegs. No bound on the number of deep pegs is required. -/
theorem golden_parry (ht : T.card < n) (hc : H.Connected)
    (hi : H.IsIndepSet (I : Set (Fin n))) (hl : ∀ x ∈ I, depth H T x ≤ d)
    (hh : ∀ y ∈ J, d + g < depth H T y) (hg : 1 ≤ g)
    (hp : ∃ x, ReflTransGen (Jump H) ({x} : Finset (Fin n))ᶜ (I ∪ J)) :
    (I.card : ℝ) ≤ (F H : ℝ) + (J.card : ℝ) * φ ^ 2 / φ ^ g := by
  let w (x : Fin n) := φ ^ (d+3) / φ ^ depth H T x
  have hw : ∀ x, 0 ≤ w x := fun _ => by unfold w; positivity
  have step {a b c} (e : H.Adj a b) (f : H.Adj b c) (_ : a ≠ c) :
      w c ≤ w a + w b := by
    simp only [w, div_eq_mul_inv, ← mul_add]
    exact mul_le_mul_of_nonneg_left (parry_step_weight ht hc e f) (by positivity)
  have disj : Disjoint I J :=
    disjoint_left.mpr fun x hx hy => by have := hl x hx; have := hh x hy; omega
  have noedge : ∀ x ∈ I, ∀ y ∈ J, ¬ H.Adj x y := by
    intro x hx y hy e
    have := hl x hx
    have := hh y hy
    have := depth_adj_le hc ht e.symm
    omega
  have cost {a b c} (e : H.Adj a b) (f : H.Adj b c) (_ : a ≠ c)
      (hit : ∃ i ∈ I, H.Adj i c) : 1 ≤ w a := by
    obtain ⟨i, hi', e'⟩ := hit
    have := hl i hi'
    have := depth_adj_le hc ht e'.symm
    have := depth_adj_le hc ht f
    have := depth_adj_le hc ht e
    exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ one_lt_goldenRatio.le (by omega))
  refine (weighted_parry w hw step hi disj noedge cost hp).trans (add_le_add_right ?_ _)
  calc
    _ ≤ ∑ _x ∈ J, φ ^ (d+3) / φ ^ (d+1+g) := by
      refine sum_le_sum fun y hy => ?_
      have := hh y hy
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ one_lt_goldenRatio.le (by omega))
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, show d+3 = d+1+2 by omega,
        pow_add φ (d+1) 2, pow_add φ (d+1) g]
      field_simp

#print axioms weighted_parry
#print axioms golden_parry

end EdgeLoss
