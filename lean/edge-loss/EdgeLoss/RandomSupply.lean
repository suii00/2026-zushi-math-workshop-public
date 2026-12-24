module

public import EdgeLoss.SmallIndep
public import EdgeLoss.TwoWeights

@[expose] public section

/-!
# Uniform delivery from a random labelled graph of spares

Choose the graph before choosing the port neighbours, the length of
the arm, the occupied set and the number of requested deliveries.
For d = ⌊log₂ n⌋ + 1 we exclude at most a fraction n^(-3d) of the
graphs on n labelled vertices. Indeed, an empty pair of sets of
size ≥ 6d contains disjoint empty blocks of size 3d each.
-/

namespace EdgeLoss.Delivery

open SimpleGraph Finset Filter
open scoped Classical

variable {n b r : ℕ} {G : SimpleGraph (Fin n)}

/-- The two tested sets can overlap or coincide. -/
def Cross (G : SimpleGraph (Fin n)) (b : ℕ) : Prop :=
  ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card →
    ∃ x ∈ A, ∃ y ∈ B, G.Adj x y

/-- Union bound over two ordered, disjoint b-element blocks. -/
theorem fail_cross_count (n b : ℕ) :
    Nat.card {G : SimpleGraph (Fin n) // ¬ Cross G (2*b)} ≤
      n^b * n^b * 2^(n.choose 2 - b*b) := by
  let C := {s : Finset (Fin n) // s.card = b}
  let P (p : C × C) (G : SimpleGraph (Fin n)) :=
    Disjoint p.1.val p.2.val ∧ ∀ x ∈ p.1.val, ∀ y ∈ p.2.val, ¬ G.Adj x y
  let fiber (p : C × C) := univ.filter (P p)
  have hsize (p : C × C) : (fiber p).card ≤ 2^(n.choose 2 - b*b) := by
    by_cases h : Disjoint p.1.val p.2.val
    · have hfix := fixed_cross_bound _ _ h (P p) (by
        intro H K hH hK x hx y hy
        simp only [hH.2 x hx y hy, hK.2 x hx y hy])
      rwa [p.1.property, p.2.property, Nat.card_eq_fintype_card, Fintype.card_subtype] at hfix
    · have hem : fiber p = ∅ := by ext H; simp [fiber, P, h]
      simp [hem]
  have sub : (univ.filter fun H : SimpleGraph (Fin n) => ¬ Cross H (2*b)) ⊆
      univ.biUnion fiber := by
    intro H hH
    have h := (mem_filter.mp hH).2
    unfold Cross at h
    push Not at h
    obtain ⟨A,B,hA,hB,hgap⟩ := h
    obtain ⟨U,hu,hcu⟩ := exists_subset_card_eq (by omega : b ≤ A.card)
    have hdiff := le_card_sdiff U B
    obtain ⟨V,hv,hcv⟩ := exists_subset_card_eq (by omega : b ≤ (B \ U).card)
    have hd : Disjoint U V := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hv hy)).2 hx
    let p : C × C := (⟨U,hcu⟩,⟨V,hcv⟩)
    refine mem_biUnion.mpr ⟨p,mem_univ _,mem_filter.mpr ⟨mem_univ _,hd,?_⟩⟩
    exact fun x hx y hy => hgap x (hu hx) y (mem_sdiff.mp (hv hy)).1
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply (sum_le_sum (fun p _ => hsize p)).trans
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_prod]
  unfold C
  rw [Fintype.card_finset_len,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.choose_le_pow n b) (Nat.choose_le_pow n b))

def digits (n : ℕ) : ℕ := Nat.log 2 n + 1

def margin (n : ℕ) : ℕ := 6 * digits n

/-- A finite tail bound. When the graph is too small for a cut,
the bad event is empty. -/
theorem random_cross (n : ℕ) :
    n^(3 * digits n) * Nat.card {G : SimpleGraph (Fin n) // ¬ Cross G (margin n)} ≤
      2^n.choose 2 := by
  let d := digits n
  let m := 3*d
  rw [show margin n = 2*m by unfold margin m d; ring]
  by_cases hnm : 2*m ≤ n
  · have hc : m*m ≤ n.choose 2 := by
      rw [Nat.choose_two_right]
      have hd : 0 < d := Nat.succ_pos _
      have h := Nat.mul_le_mul hnm (show m ≤ n-1 by unfold m at *; omega)
      rw [mul_assoc] at h
      omega
    have hn : n^m ≤ 2^(d*m) := by
      rw [pow_mul 2 d m]
      exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le _
    refine (Nat.mul_le_mul hn (fail_cross_count n m)).trans ?_
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hn))).trans ?_
    rw [← pow_add, ← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have : m*m = 3*(d*m) := by unfold m; ring
    omega
  · have : IsEmpty {G : SimpleGraph (Fin n) // ¬ Cross G (2*m)} := by
      refine ⟨fun G => G.property (fun A _ hA _ => ?_)⟩
      exact False.elim (hnm (hA.trans (by simpa using card_le_univ A)))
    simp

variable {H : SimpleGraph (Vertex (Fin n) r)}

/-- Only the neighbours of the port among the n spares count. -/
noncomputable def neighbours (H : SimpleGraph (Vertex (Fin n) r)) : Finset (Fin n) :=
  univ.filter (fun i => H.Adj (.inl i) (port (Fin n) r))

/-- No restriction on the mask beyond its size, and no restriction
at all on the length of the pendant arm. -/
def UniformSupply (G : SimpleGraph (Fin n)) (b : ℕ) : Prop :=
  ∀ (r : ℕ) (H : SimpleGraph (Vertex (Fin n) r)), H.comap Sum.inl = G →
    H ≤ board (Fin n) r →
    (∀ x y, 0 < level x → level y = level x + 1 → H.Adj x y) →
    2*b ≤ (neighbours H).card → Supply H b

private lemma left_size (A : Finset (Vertex (Fin n) r))
    (h : ∀ x ∈ A, level x = 0) : A.toLeft.card = A.card := by
  rw [← preimage_inl,card_preimage]
  congr 1
  apply filter_true_of_mem
  intro x hx
  cases x with
  | inl v => exact ⟨v,rfl⟩
  | inr i => have := h _ hx; simp [level] at this

theorem Cross.uniform (h : Cross G b) (hb : 0 < b) : UniformSupply G b := by
  intro r H he hs hp hm
  refine ⟨hb,hs,hp,?_,?_⟩
  · let f : Fin n ↪ Vertex (Fin n) r := Function.Embedding.inl
    refine ⟨(neighbours H).map f,by rwa [card_map],?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact ⟨rfl,(mem_filter.mp hi).2⟩
  · intro A B ha hd hA hB
    obtain ⟨x,hx,y,hy,hxy⟩ := h A.toLeft B.toLeft
      (by rwa [left_size A ha]) (by rwa [left_size B hd])
    rw [← he] at hxy
    exact ⟨.inl x,mem_toLeft.mp hx,.inl y,mem_toLeft.mp hy,hxy⟩

/-- Uniformly good spare graphs need no further probability loss
when one chooses the port attachment and the arm length adaptively. -/
theorem random_supply (n : ℕ) :
    n^(3 * digits n) *
      Nat.card {G : SimpleGraph (Fin n) // ¬ UniformSupply G (margin n)} ≤ 2^n.choose 2 := by
  apply le_trans _ (random_cross n)
  apply Nat.mul_le_mul_left
  have hm : 0 < margin n := by unfold margin digits; omega
  let f : {G : SimpleGraph (Fin n) // ¬ UniformSupply G (margin n)} →
      {G : SimpleGraph (Fin n) // ¬ Cross G (margin n)} :=
    fun G => ⟨G.val,fun h => G.property (h.uniform hm)⟩
  exact Nat.card_le_card_of_injective f fun _ _ he =>
    Subtype.ext (congrArg (fun q : {G : SimpleGraph (Fin n) // ¬ Cross G (margin n)} => q.val) he)

/-- For every fixed exponent, the exceptional probability is
eventually at most the corresponding inverse power of n. -/
theorem random_supply_poly (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, n^a *
      Nat.card {G : SimpleGraph (Fin n) // ¬ UniformSupply G (margin n)} ≤ 2^n.choose 2 := by
  filter_upwards [eventually_ge_atTop (2^a)] with n hn
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hd := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by unfold digits; omega :
    a ≤ 3 * digits n))).trans (random_supply n)

/-- The actual repeated-delivery conclusion. The two margins
are paid once, independently of the requested number of deliveries. -/
theorem UniformSupply.service (h : UniformSupply G b) (he : H.comap Sum.inl = G)
    (hs : H ≤ board (Fin n) r)
    (hp : ∀ x y, 0 < level x → level y = level x + 1 → H.Adj x y)
    (hm : 2*b ≤ (neighbours H).card) (p : Finset (Vertex (Fin n) r)) (t : ℕ) :
    (Enough H b t p → Serves H p t) ∧
    (Serves H p t → t * Nat.fib (r+3) ≤ mass p ∧ t * Nat.fib (r+4) ≤ value H p) :=
  ⟨serves_sufficient (h r H he hs hp hm),serves_necessary hs⟩

#print axioms random_cross
#print axioms random_supply
#print axioms random_supply_poly
#print axioms UniformSupply.service

end EdgeLoss.Delivery
