module

public import EdgeLoss.Free
public import EdgeLoss.Maximum

@[expose] public section

/-!
# A uniform additive constant in the maximum loss bound

At the largest requested threshold there is room for a small complete
graph at the remote end. Vary the even path length with the parity of
the threshold and the available number of vertices.
-/

namespace EdgeLoss

open Finset SimpleGraph Relation Real Gadget
open scoped Classical goldenRatio

private lemma finish_nonempty {Q : Type} (G : SimpleGraph Q)
    (p : Finset Q) (hp : p.Nonempty) :
    ∃ q, ReflTransGen (Jump G) p q ∧ q.Nonempty ∧ ¬ ∃ u, Jump G q u := by
  induction hn : p.card using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases h : ∃ q, Jump G p q
    · obtain ⟨q,h⟩ := h
      have hc : q.Nonempty ∧ q.card < n := by
        obtain ⟨x,y,z,e,_,hx,hy,hz,rfl⟩ := h
        have hy' : y ∈ p.erase x := mem_erase.mpr ⟨e.ne.symm,hy⟩
        refine ⟨insert_nonempty _ _,?_⟩
        rw [card_insert_of_notMem (by simp [hz]),card_erase_add_one hy']
        exact (card_erase_lt_of_mem hx).trans_eq hn
      obtain ⟨u,hp',hu,he⟩ := ih q.card hc.2 q hc.1 rfl
      exact ⟨u,hp'.head h,hu,he⟩
    exact ⟨p,.refl,hp,h⟩

private lemma clique_finish {Q : Type} [Fintype Q] (h : 3 ≤ Fintype.card Q) :
    let G := (⊤ : SimpleGraph Q)
    G.Connected ∧ F G = G.indepNum ∧
      ∀ y : Q, ¬ G.IsIndepSet (↑(univ.erase y) : Set Q) := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Q)
  let G := (⊤ : SimpleGraph Q)
  have hc : G.Connected := connected_top_iff.mpr ⟨x⟩
  have hi : G.indepNum ≤ 1 := by
    obtain ⟨s,hs⟩ := exists_isNIndepSet_indepNum (G := G)
    rw [isNIndepSet_iff] at hs
    by_contra! hn
    obtain ⟨a,ha,b,hb,he⟩ := one_lt_card.mp (by omega : 1 < s.card)
    exact hs.1 ha hb he ((top_adj _ _).mpr he)
  have hx : (univ.erase x).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ _),card_univ]
    omega
  obtain ⟨p,hp,hp',he⟩ := finish_nonempty G _ hx
  have hl := (card_pos.mpr hp').trans_le (le_F (G := G) ⟨⟨x,hp⟩,he⟩)
  refine ⟨hc,le_antisymm (F_le_indepNum hc) (hi.trans hl),?_⟩
  intro y hy
  have hi' := hy.card_le_indepNum.trans hi
  rw [card_erase_of_mem (mem_univ _),card_univ] at hi'
  omega

private lemma clique_parameters (k n : ℕ) (hlo : 9*k+19 ≤ n) (hhi : n ≤ 9*k+27) :
    ∃ m l N : ℕ, 3*k+2 ≤ 2*m ∧ Even l ∧ 2 ≤ l ∧ 3 ≤ N ∧
      n = 6*m+3+l+N ∧ (N:ℝ)*(φ⁻¹)^l + φ + 3*k ≤ (2:ℝ)*m := by
  let m := (3*k+3)/2
  let d := if n ≤ 9*k+20 then 4 else 6
  let l := if 2*m = 3*k+2 then d+2 else d
  let N := n - (6*m+3+l)
  have hm : 3*k+2 ≤ 2*m := by unfold m; omega
  have hm' : 2*m ≤ 3*k+3 := by unfold m; omega
  have hl : Even l ∧ 2 ≤ l ∧ 3 ≤ N ∧ n = 6*m+3+l+N := by
    rw [Nat.even_iff]
    unfold N l d
    split_ifs <;> omega
  refine ⟨m,l,N,hm,hl.1,hl.2.1,hl.2.2.1,hl.2.2.2,?_⟩
  have hbudget : (N:ℝ) ≤ φ^d := by
    have h₄ : 5 ≤ φ^4 := by
      have h₂ := (show (2:ℝ) ≤ φ^2 by linarith [goldenRatio_sq,one_lt_goldenRatio])
      rw [show φ^4 = (φ^2)^2 from pow_mul φ 2 2,goldenRatio_sq]
      nlinarith only [h₂,one_lt_goldenRatio]
    have h₆ : 10 ≤ φ^6 := by
      rw [show 6 = 4+2 by rfl,pow_add]
      exact (show (10:ℝ) = 5*2 by norm_num).trans_le (mul_le_mul h₄
        (by linarith [goldenRatio_sq,one_lt_goldenRatio]) (by norm_num) (by positivity))
    unfold d
    split
    · apply le_trans _ h₄
      exact_mod_cast (show N ≤ 5 by unfold N l d; split_ifs <;> omega)
    · apply le_trans _ h₆
      exact_mod_cast (show N ≤ 10 by unfold N l d; split_ifs <;> omega)
  have hcost : (N:ℝ)*(φ⁻¹)^d ≤ 1 := by
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact hbudget
  unfold l
  split
  · have hc : (2:ℝ)*m = 3*k+2 := by exact_mod_cast (by omega : 2*m = 3*k+2)
    rw [pow_add,← mul_assoc]
    have hid : (φ⁻¹)^2 + φ = 2 := by
      have := Path.partition
      rw [inv_goldenRatio] at this ⊢
      linarith only [this,goldenRatio_add_goldenConj]
    linarith only [mul_le_mul_of_nonneg_right hcost (sq_nonneg (φ⁻¹)),hc,hid]
  · have hc : (2:ℝ)*m = 3*k+3 := by exact_mod_cast (by omega : 2*m = 3*k+3)
    linarith only [hcost,hc,goldenRatio_lt_two]

/-- For every order, the maximum loss is at least ⌊(n−19)/9⌋,
using truncated subtraction for the small orders. -/
theorem maxLoss_constant (n : ℕ) : (n-19)/9 ≤ maxLoss n := by
  let k := (n-19)/9
  change k ≤ _
  by_cases hk : 0 < k
  · obtain ⟨m,l,N,hm,hl,hp,hN,he,hln⟩ :=
      clique_parameters k n (by unfold k at *; omega) (by unfold k; omega)
    obtain ⟨hc,hF,h₀⟩ := clique_finish (Q := Fin N) (by rwa [Fintype.card_fin])
    obtain ⟨c,h⟩ := odd_loss_sharp hk hm hl hp (by rwa [Fintype.card_fin]) hc hF h₀
    have hsize : Fintype.card (Node l m (Fin N)) = n := by
      rw [card_node, Fintype.card_fin, he]
    let e := Fintype.equivFinOfCardEq hsize
    exact (h.map_iso (Iso.comap e.symm _).symm).le_maxLoss
  omega

#print axioms maxLoss_constant

end EdgeLoss
