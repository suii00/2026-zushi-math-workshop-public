import EdgeLoss.PriceTransfer

namespace Budget29

open EdgeLoss EdgeLoss.PriceTransfer EdgeLoss.StrictThird SimpleGraph Finset
open scoped Classical

/-- 平均の不足と手数から、二つの条件を同時に満たす一手順を選ぶ。 -/
theorem square {I : Type} (s : Finset I) (w : I → ℚ) (M Δ : I → ℕ) (n : ℕ)
    (pos : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (paid : ∀ i ∈ s, 1 ≤ M i)
    (score : ∑ i ∈ s, w i * (5 * (Δ i : ℚ)) ≤ n)
    (work : ∑ i ∈ s, w i * (M i : ℚ) ≤ n) :
    ∃ i ∈ s, M i ≤ n * n ∧ 5 * Δ i ≤ n := by
  by_contra! bad
  have point : ∀ i ∈ s, (n+1)*(n*n+1) ≤ (n+1)*M i + n*n*(5 * Δ i) := by
    intro i hi
    by_cases h : M i ≤ n * n
    · have e := Nat.mul_le_mul_left (n*n) (show n + 1 ≤ 5 * Δ i from bad i hi h)
      have p := Nat.mul_le_mul_left (n+1) (paid i hi)
      linarith
    · exact le_trans (Nat.mul_le_mul_left (n+1) (show n*n+1 ≤ M i by omega))
        (Nat.le_add_right _ _)
  have low : (∑ i ∈ s, w i) * (((n : ℚ)+1)*(n*n+1)) ≤
      ((n : ℚ)+1)*(∑ i ∈ s, w i * (M i : ℚ)) +
        (n : ℚ)*n * ∑ i ∈ s, w i * (5 * (Δ i : ℚ)) := by
    rw [sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have c : ((n : ℚ)+1)*(n*n+1) ≤
        ((n : ℚ)+1)*(M i : ℚ) + (n : ℚ)*n*(5*(Δ i : ℚ)) := by
      exact_mod_cast point i hi
    convert mul_le_mul_of_nonneg_left c (pos i hi) using 1
    ring
  rw [mass] at low
  linarith [mul_le_mul_of_nonneg_left score (show (0 : ℚ) ≤ n*n by positivity),
    mul_le_mul_of_nonneg_left work (show (0 : ℚ) ≤ (n : ℚ)+1 by positivity)]

end Budget29

namespace Budget29
open EdgeLoss EdgeLoss.PriceTransfer EdgeLoss.StrictThird SimpleGraph Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {p q S : Finset V} {x r : V} {k : ℕ}

/-- 既存の価格証明書の通常手の条件を使い、手数に微小な費用を掛ける。
    d の形式上の指定根は中心 x とし、実際に操作できる根は遠方の r とする。 -/
theorem small_price (d : Certificate G x x) {s : ℚ} (pos : 0 ≤ s)
    (outside : r ∉ d.A) (tail : d.h r = 1-s)
    (next : ∀ y, G.Adj r y → y ∉ d.A ∧ d.h y = 1-s)
    (play : Play G S r p q k) :
    d.potential q + (1-s)*q.card ≤ d.potential p + (1-s)*p.card + 2*s*k := by
  have addout : ∀ {a : V}, a ∉ d.A → ∀ P : Finset V, a ∉ P →
      d.cost (insert a P) = d.cost P := by
    intro a out P h
    rw [← d.ignore out (insert a P), erase_insert h]
  induction play with
  | nil => simp
  | @jump P Q j _ =>
    have change := d.jump j
    have card : P.card = Q.card + 1 := by
      obtain ⟨a,b,c,ab,_,ha,hb,hc,rfl⟩ := j
      have f := card_erase_add_one ha
      have g := card_erase_add_one (show b ∈ P.erase a by simp [ab.ne',hb])
      rw [card_insert_of_notMem (by simp [hc])]
      omega
    rw [card]
    push_cast
    linarith
  | @fill P h _ =>
    unfold Certificate.potential
    rw [addout outside P h, sum_insert h, card_insert_of_notMem h, tail]
    push_cast
    linarith
  | @clear P h =>
    unfold Certificate.potential
    rw [d.ignore outside]
    have g := sum_erase_add _ d.h h
    rw [tail] at g
    have c : (P.card : ℚ) = (P.erase r).card + (1 : ℚ) := by
      exact_mod_cast (card_erase_add_one h).symm
    rw [c]
    push_cast
    linarith
  | @pair P y e h hy =>
    obtain ⟨out,t⟩ := next y e
    have hy' := mem_erase.mpr ⟨e.ne',hy⟩
    unfold Certificate.potential
    rw [d.ignore out, d.ignore outside]
    have a := sum_erase_add _ d.h h
    have b := sum_erase_add _ d.h hy'
    rw [tail] at a
    rw [t] at b
    have c : (P.card : ℚ) = ((P.erase r).erase y).card + (2 : ℚ) := by
      have f := card_erase_add_one h
      have g := card_erase_add_one hy'
      exact_mod_cast (show P.card = ((P.erase r).erase y).card + 2 by omega)
    rw [c]
    push_cast
    linarith
  | @slide P y e h hy =>
    obtain ⟨out,t⟩ := next y e
    have hy' : y ∉ P.erase r := fun bad => hy (mem_of_mem_erase bad)
    unfold Certificate.potential
    rw [addout out _ hy', d.ignore outside, sum_insert hy',
      card_insert_of_notMem hy', card_erase_add_one h, t]
    have g := sum_erase_add _ d.h h
    rw [tail] at g
    push_cast
    linarith
  | append _ _ a b => push_cast; linarith

end Budget29

#print axioms Budget29.square
#print axioms Budget29.small_price
