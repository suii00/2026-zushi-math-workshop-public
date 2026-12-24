module

public import EdgeLoss.TwoWeights

@[expose] public section

/-!
# Why one linear threshold cannot decide delivery

The golden power test is a positive linear combination of the integer
tests. Both integer tests are needed even on a fixed port clique with a
three-edge arm. In fact no single real linear threshold on the occupancy
bits can give the answer there, even without a monotonicity restriction.
-/

namespace EdgeLoss.Delivery
open SimpleGraph Finset Real
open scoped Classical goldenRatio
noncomputable section

variable {Q : Type} {r : ℕ} {H : SimpleGraph (Vertex Q r)} {p : Finset (Vertex Q r)}

/-- Weights by increasing raised level: 1 on far spares, φ on near
spares, φ² on the port, ..., φ^(r+2) at the tip. -/
def golden (H : SimpleGraph (Vertex Q r)) (p : Finset (Vertex Q r)) : ℝ :=
  ∑ x ∈ p, φ ^ raised H x

private lemma identity (x : Vertex Q r) :
    φ ^ 2 * φ ^ raised H x = (weight x : ℝ) + φ * price H x := by
  by_cases h : level x = 0 ∧ ¬ H.Adj x (port Q r)
  · rw [raised, ite_eq_left h, weight, price, raised, ite_eq_left h, h.1, goldenRatio_sq]
    norm_num [Nat.fib_add_two,add_comm]
  · rw [price, weight, raised, ite_eq_right h, mul_comm, ← pow_add]
    rw [show level x + 1 + 2 = level x + 2 + 1 by omega, add_comm (↑(Nat.fib (level x + 2)) : ℝ)]
    exact (goldenRatio_mul_fib_succ_add_fib (level x + 2)).symm

theorem golden_combination (H : SimpleGraph (Vertex Q r)) (p : Finset (Vertex Q r)) :
    golden H p = (φ ^ 2)⁻¹ * mass p + φ⁻¹ * value H p := by
  have h : φ ^ 2 * golden H p = (mass p : ℝ) + φ * value H p := by
    simp only [golden,mass,value,Nat.cast_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun x _ => identity x)
  rw [← mul_right_inj' (show φ ^ 2 ≠ 0 by positivity),h]
  field_simp

theorem golden_bound (h : H ≤ board Q r) (hr : reaches H p) :
    φ ^ (r+2) ≤ golden H p := by
  obtain ⟨h₁,h₂⟩ := necessary h hr
  have hw : weight (target Q r) = Nat.fib (r+3) := rfl
  have hg : raised H (target Q r) = r + 2 := by simp [raised,target,level]
  have hp : price H (target Q r) = Nat.fib (r+4) := by rw [price,hg]
  have hm : mass {target Q r} = Nat.fib (r+3) := by simp [mass,hw]
  have hv : value H {target Q r} = Nat.fib (r+4) := by simp [value,hp]
  have ht : golden H {target Q r} = φ ^ (r+2) := by simp [golden,hg]
  rw [← ht,golden_combination,golden_combination,hm,hv]
  gcongr

private lemma next_level (hs : PortClique H) {x : Vertex Q r} (hn : x ≠ target Q r) :
    ∃ y, H.Adj x y ∧ raised H y = raised H x + 1 := by
  by_cases hx : level x = 0
  · by_cases he : H.Adj x (port Q r)
    · exact ⟨_,he,by simp [raised,hx,he,show level (port Q r) = 1 by rfl]⟩
    obtain ⟨z,hz,he'⟩ := hs.link
    exact ⟨z,hs.clique x z hx hz (by rintro rfl; contradiction),
      by simp [raised,hx,he,hz,he']⟩
  have hn' : level x ≠ r + 1 :=
    fun h => hn (unique_pos h (Nat.succ_pos r))
  have := level_le x
  let y : Vertex Q r := .inr ⟨level x,by omega⟩
  have hy : level y = level x + 1 := rfl
  exact ⟨y,hs.path x y (by omega) hy,by simp [raised,hy,hx]⟩

private lemma walk_to_tip (hs : PortClique H) (x : Vertex Q r) :
    ∃ w : H.Walk x (target Q r), w.length + raised H x = r+2 := by
  induction he : r + 2 - raised H x using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases h : x = target Q r
    · subst x
      exact ⟨.nil,by simp [raised,target,level]⟩
    obtain ⟨y,hxy,hy⟩ := next_level hs h
    have bound : raised H y ≤ r+2 := by
      have := level_le y
      unfold raised
      split <;> omega
    obtain ⟨w,hw⟩ := ih _ (show r + 2 - raised H y < k by omega) y rfl
    exact ⟨.cons hxy w,by rw [Walk.length_cons]; omega⟩

private lemma walk_bound (hs : PortClique H) {x y : Vertex Q r} (w : H.Walk x y) :
    raised H y ≤ w.length + raised H x := by
  induction w with
  | nil => simp
  | cons e _ ih =>
    have := raised_step hs.sub e
    rw [Walk.length_cons]
    omega

/-- Thus each summand is precisely φ to the negative distance from
the tip, multiplied by a common factor φ^(r+2). -/
theorem distance_identity (hs : PortClique H) (x : Vertex Q r) :
    H.dist x (target Q r) + raised H x = r+2 := by
  obtain ⟨w,hw⟩ := walk_to_tip hs x
  have hr : H.Reachable x (target Q r) := ⟨w⟩
  obtain ⟨v,hv⟩ := hr.exists_walk_length_eq_dist
  have h₁ := dist_le w
  have h₂ := walk_bound hs v
  have he : raised H (target Q r) = r+2 := by simp [raised,target,level]
  omega

#print axioms distance_identity

namespace Trade

abbrev Spares := Fin 7 ⊕ Fin 12
abbrev Node := Vertex Spares 3

def remote : Node → Prop
  | .inl (.inr _) => True
  | _ => False

/-- The 19 spares form a clique. Only the first seven see the port. -/
def graph : SimpleGraph Node where
  Adj x y := (board Spares 3).Adj x y ∧
    (remote x → y ≠ port Spares 3) ∧ (remote y → x ≠ port Spares 3)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private lemma remote_zero (x : Node) (h : remote x) : level x = 0 := by
  cases x with
  | inr _ => exact False.elim h
  | inl _ => rfl

private lemma see (v : Fin 7) : graph.Adj (.inl (.inl v)) (port Spares 3) :=
  ⟨⟨by simp [port],by simp [level,port],by simp [level,port]⟩,
    fun h => False.elim h,fun h => False.elim h⟩

theorem is_clique : PortClique graph := by
  refine ⟨fun _ _ h => h.1, ?_, ?_, ⟨.inl (.inl 0),rfl,see 0⟩⟩
  · intro x y hx hxy
    refine ⟨⟨?_,by omega,by omega⟩,?_,?_⟩
    · intro h; subst x; omega
    · intro h; have := remote_zero x h; omega
    · intro h; have := remote_zero y h; omega
  · intro x y hx hy ne
    refine ⟨⟨ne, by omega, by omega⟩,?_,?_⟩
    · rintro _ rfl; simp [port,level] at hy
    · rintro _ rfl; simp [port,level] at hx

def A : Finset Node :=
  univ.map ((Function.Embedding.inl : Fin 7 ↪ Spares).trans Function.Embedding.inl)

def B : Finset Node :=
  univ.map ((Function.Embedding.inr : Fin 12 ↪ Spares).trans Function.Embedding.inl)

private lemma of_A {x} (hx : x ∈ A) :
    level x = 0 ∧ graph.Adj x (port Spares 3) := by
  obtain ⟨v,_,rfl⟩ := mem_map.mp hx
  exact ⟨rfl,see v⟩

private lemma of_B {x} (hx : x ∈ B) :
    level x = 0 ∧ ¬ graph.Adj x (port Spares 3) := by
  obtain ⟨v,_,rfl⟩ := mem_map.mp hx
  exact ⟨rfl,fun h => h.2.1 trivial rfl⟩

private lemma disjoint : Disjoint A B := disjoint_left.mpr fun _ hx hy => (of_B hy).2 (of_A hx).2

private lemma weights_A {s : Finset Node} (hs : s ⊆ A) :
    mass s = s.card ∧ value graph s = s.card * 2 := by
  have h₁ : ∀ x ∈ s, weight x = 1 := by
    intro x hx
    rw [weight,(of_A (hs hx)).1]
    rfl
  have h₂ : ∀ x ∈ s, price graph x = 2 := by
    intro x hx
    obtain ⟨hl,ha⟩ := of_A (hs hx)
    simp [price,raised,hl,ha,Nat.fib_add_two]
  simp only [mass,value,sum_congr rfl h₁,sum_congr rfl h₂,sum_const,smul_eq_mul,mul_one,and_self]

private lemma weights_B {s : Finset Node} (hs : s ⊆ B) :
    mass s = s.card ∧ value graph s = s.card := by
  have h₁ : ∀ x ∈ s, weight x = 1 := by
    intro x hx
    rw [weight,(of_B (hs hx)).1]
    rfl
  have h₂ : ∀ x ∈ s, price graph x = 1 := by
    intro x hx
    obtain ⟨hl,ha⟩ := of_B (hs hx)
    simp [price,raised,hl,ha,Nat.fib_add_two]
  simp only [mass,value,sum_congr rfl h₁,sum_congr rfl h₂,sum_const,smul_eq_mul,mul_one,and_self]

private lemma sizes : A.card = 7 ∧ B.card = 12 := by simp [A,B]

private lemma limits : φ ^ 5 = 5 * φ + 3 ∧ (3:ℝ) < 2*φ ∧ 5*φ < 9 := by
  have e := (goldenRatio_mul_fib_succ_add_fib 4).symm
  norm_num [Nat.fib_add_two] at e
  refine ⟨by linarith,?_,?_⟩
  · by_contra! h
    nlinarith [goldenRatio_sq,one_lt_goldenRatio]
  · by_contra! h
    nlinarith [goldenRatio_sq]

/-- Seven near pegs meet the second test and strictly exceed the
golden threshold. The first test rules out delivery. -/
theorem need_mass :
    mass A = 7 ∧ value graph A = 14 ∧ φ ^ 5 < golden graph A ∧ ¬ reaches graph A := by
  obtain ⟨hm,hv⟩ := weights_A (Subset.refl _)
  rw [sizes.1] at hm hv
  have hg : golden graph A = 7*φ := by
    have h : ∀ x ∈ A, φ ^ raised graph x = φ := by
      intro x hx
      obtain ⟨hl,ha⟩ := of_A hx
      simp [raised,hl,ha]
    rw [golden,sum_congr rfl h,sum_const,sizes.1]
    simp
  refine ⟨hm,hv,?_,?_⟩
  · rw [hg,limits.1]
    linarith [limits.2.1]
  · intro h
    have h₁ := (necessary is_clique.sub h).1
    rw [hm] at h₁
    exact (by decide : ¬ Nat.fib (3+3) ≤ 7) h₁

/-- Twelve far pegs meet the first test and strictly exceed the
golden threshold. The second test rules out delivery. -/
theorem need_value :
    mass B = 12 ∧ value graph B = 12 ∧ φ ^ 5 < golden graph B ∧ ¬ reaches graph B := by
  obtain ⟨hm,hv⟩ := weights_B (Subset.refl _)
  rw [sizes.2] at hm hv
  have hg : golden graph B = 12 := by
    have h : ∀ x ∈ B, φ ^ raised graph x = 1 := by
      intro x hx
      obtain ⟨hl,ha⟩ := of_B hx
      simp [raised,hl,ha]
    rw [golden,sum_congr rfl h,sum_const,sizes.2]
    simp
  refine ⟨hm,hv,?_,?_⟩
  · rw [hg,limits.1]
    linarith [limits.2.2]
  · intro h
    have h₁ := (necessary is_clique.sub h).2
    rw [hv] at h₁
    exact (by decide : ¬ Nat.fib (3+4) ≤ 12) h₁

private lemma mix {s t : Finset Node} (hs : s ⊆ A) (ht : t ⊆ B)
    (hm : 8 ≤ s.card + t.card) (hv : 13 ≤ s.card * 2 + t.card) :
    reaches graph (s ∪ t) := by
  have d : Disjoint s t := disjoint.mono hs ht
  obtain ⟨ms,vs⟩ := weights_A hs
  obtain ⟨mt,vt⟩ := weights_B ht
  apply (two_tests is_clique).mpr
  unfold mass value at *
  rw [sum_union d,sum_union d,ms,mt,vs,vt]
  exact ⟨hm,hv⟩

/-- No single linear threshold, even with arbitrary signed,
vertex-specific coefficients, decides reachability. Already false
with both port and arm initially empty. The two unsuccessful sets
A and B trade pegs to form successful (4,5) and (3,7) sets. -/
theorem no_threshold :
    ¬ ∃ (w : Node → ℝ) (c : ℝ), ∀ p : Finset Node, p ⊆ A ∪ B →
        (reaches graph p ↔ c ≤ ∑ x ∈ p, w x) := by
  rintro ⟨w,c,h⟩
  obtain ⟨s,hs,es⟩ := exists_subset_card_eq (show 4 ≤ A.card by rw [sizes.1]; decide)
  obtain ⟨t,ht,et⟩ := exists_subset_card_eq (show 5 ≤ B.card by rw [sizes.2]; decide)
  have hA := not_le.mp (mt (h A subset_union_left).mpr need_mass.2.2.2)
  have hB := not_le.mp (mt (h B subset_union_right).mpr need_value.2.2.2)
  have h₁ := (h (s ∪ t) (union_subset_union hs ht)).mp
    (mix hs ht (by omega) (by omega))
  have hs' : A \ s ⊆ A := sdiff_subset
  have ht' : B \ t ⊆ B := sdiff_subset
  have es' : (A \ s).card = 3 := by rw [card_sdiff_of_subset hs,sizes.1,es]
  have et' : (B \ t).card = 7 := by rw [card_sdiff_of_subset ht,sizes.2,et]
  have h₂ := (h ((A \ s) ∪ (B \ t)) (union_subset_union hs' ht')).mp
    (mix hs' ht' (by omega) (by omega))
  rw [sum_union (disjoint.mono hs ht)] at h₁
  rw [sum_union (disjoint.mono hs' ht'),sum_sdiff_eq_sub hs,sum_sdiff_eq_sub ht] at h₂
  linarith

end Trade

#print axioms golden_combination
#print axioms golden_bound
#print axioms Trade.need_mass
#print axioms Trade.need_value
#print axioms Trade.no_threshold

end
end EdgeLoss.Delivery
