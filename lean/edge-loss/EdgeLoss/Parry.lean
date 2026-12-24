module

public import EdgeLoss.Freeze

@[expose] public section

/-!
# Defending an independent set with a single empty layer

A jump from the uncontrolled pegs may reach a neighbour of the protected
set. Immediately jump over that new peg back to the vacated middle
vertex. This costs one protected peg, but the uncontrolled set shrinks
by one as well. No assumption on the shape of the graph is needed.
-/

namespace EdgeLoss
open SimpleGraph Finset Relation
open scoped Classical goldenRatio

/-- Every unprotected peg costs at most one protected peg. -/
theorem parry {n : ℕ} {H : SimpleGraph (Fin n)} {I J : Finset (Fin n)}
    (hi : H.IsIndepSet (I : Set (Fin n))) (hd : Disjoint I J)
    (he : ∀ x ∈ I, ∀ y ∈ J, ¬ H.Adj x y)
    (hp : ∃ x, ReflTransGen (Jump H) ({x} : Finset (Fin n))ᶜ (I ∪ J)) :
    I.card ≤ F H + J.card := by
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
      exact (card_le_card subset_union_left).trans ((le_F hf).trans (Nat.le_add_right _ _))
    obtain ⟨p,step⟩ := hj
    have protect {x y} (e : H.Adj x y) (hy : y ∈ I ∪ J) : x ∉ I := by
      intro hx
      rcases mem_union.mp hy with h' | h'
      · exact hi hx h' e.ne e
      · exact he x hx y h' e
    obtain ⟨a,b,c,e,f,ha,hb,hc,rfl⟩ := jump_fin.mp step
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
        (hd.mono sub sub') (fun x hx y hy => he x (sub hx) y (sub' hy)) ⟨v,play.tail reply⟩ rfl
      have := card_erase_add_one hi'
      omega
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
      have h' := ih _ (show m-1 < m by omega) hi disj noedge ⟨v,play⟩ count
      omega

/-- Leave a one-layer gap between the defended set and all pegs at
depth at least three. The cost of reaching this position is linear in
the number of exterior vertices, regardless of their maximum depth. -/
theorem parry_bound {n : ℕ} {H : SimpleGraph (Fin n)} {T : Finset (Fin n)}
    (hn : 1000000 ≤ n) (ht : T.card ≤ n/1000000) (hc : H.Connected)
    (hdeg : ∀ x ∉ T, 60*(n/100/100) ≤ (Tᶜ.filter (H.Adj x)).card)
    (hcut : ∀ A B : Finset (Fin n), n/100/100 ≤ A.card → n/100/100 ≤ B.card →
      ∃ x ∈ A, ∃ y ∈ B, H.Adj x y) :
    H.indepNum ≤ F H + 2*T.card := by
  have htn : T.card < n := by omega
  let S := T.filter (fun x => depth H T x ≤ 1+1)
  have cost : (6:ℝ)+5*(∑ v ∈ S, φ ^ depth H T v) ≤ ((n/100/100:ℕ):ℝ) := by
    have h₁ : ∑ v ∈ S, φ ^ depth H T v ≤ ∑ _v ∈ S, (3:ℝ) := by
      apply sum_le_sum
      intro v hv
      have hv' : depth H T v ≤ 2 := (mem_filter.mp hv).2
      exact (pow_le_pow_right₀ Real.one_lt_goldenRatio.le hv').trans
        (by linarith [Real.goldenRatio_sq,Real.goldenRatio_lt_two])
    have h₂ : S.card ≤ T.card := card_filter_le _ _
    have h₃ : (6:ℝ) + 5*(S.card * 3) ≤ ((n/100/100:ℕ):ℝ) := by
      exact_mod_cast (show 6 + 5*(S.card*3) ≤ n/100/100 by omega)
    rw [sum_const,nsmul_eq_mul] at h₁
    linarith
  obtain ⟨I,J,hi,retained,hl,hh,small,play⟩ :=
    reach_slice (d := 1) (g := 1) (k := T.card) (by omega) htn hc hdeg hcut
      le_rfl (by omega) (card_filter_le _ _) cost
  have disj : Disjoint I J :=
    disjoint_left.mpr fun x hx hy => by have := hl x hx; have := hh x hy; omega
  have noedge : ∀ x ∈ I, ∀ y ∈ J, ¬ H.Adj x y := by
    intro x hx y hy e
    have := hl x hx
    have := hh y hy
    have := depth_adj_le hc htn e.symm
    omega
  have := parry hi disj noedge play
  omega

#print axioms parry
#print axioms parry_bound

end EdgeLoss
