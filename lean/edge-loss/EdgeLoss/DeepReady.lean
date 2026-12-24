module

public import EdgeLoss.Incident
public import EdgeLoss.Paired

@[expose] public section

/-!
# 問題13　遠端を満杯にした後の準備局面に課す条件

森で準備した局面の集合条件から損失を評価する。
森の存在と跳躍列の構成自体は仮定である。
-/

namespace EdgeLoss
open SimpleGraph Finset Relation Delivery
open scoped Classical goldenRatio

variable {n t d g : ℕ} {H : SimpleGraph (Fin n)}
  {M I J U W K A T : Finset (Fin n)}

/-- W pays for lost vertices of M. Its contacts with J, as well as
those of the auxiliary holes A, are covered by K. -/
theorem local_prepared_bound (hi : H.IsIndepSet (I : Set (Fin n))) (hd : Disjoint I J)
    (hm : H.IsIndepSet (M : Set (Fin n))) (js : J ⊆ U) (us : U ⊆ Mᶜ)
    (near : ∀ x ∈ J, ∀ y ∈ Mᶜ, H.Adj x y → y ∈ U)
    (hj : H.IsIndepSet (J : Set (Fin n)))
    (size : M.card ≤ (I ∩ M).card + W.card) (sub : W ∪ A ⊆ U \ J)
    (dt : Disjoint W A) (balance : K.card ≤ A.card)
    (mark : ∀ x ∈ J, ∀ y ∈ W ∪ A, H.Adj x y → x ∈ K)
    (hp : ∃ x, ReflTransGen (Jump H) (univ.erase x) (I ∪ J)) :
    M.card ≤ F H + U.card := by
  let P := ((U \ J) \ (W ∪ A)) ∪ K
  have cover : ∀ x ∈ J ∩ Mᶜ, ∀ y ∈ Mᶜ, H.Adj x y → x ∈ P ∨ y ∈ P := by
    intro x hx y hy xy
    have xj := (mem_inter.mp hx).1
    by_cases m : y ∈ W ∪ A
    · exact .inl (mem_union_right _ (mark x xj y m xy))
    have yn : y ∉ J := fun h => hj xj h xy.ne xy
    exact .inr (mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨near x xj y hy xy,yn⟩,m⟩))
  have charge := incident_charge (M := M) (D := ∅) (by simp) (by simp) cover
  have empty := match_double H ∅
  rw [card_empty] at empty
  have cost : P.card + W.card ≤ (U \ J).card := by
    have le : P.card ≤ ((U \ J) \ (W ∪ A)).card + K.card := card_union_le _ _
    have := card_sdiff_add_card_eq_card sub
    rw [card_union_of_disjoint dt] at this
    omega
  have := card_sdiff_add_card_eq_card js
  have := incident_bound hi hd hm (js.trans us) hp
  omega

/-- All witnesses required at the end of the preparation inside
and just before the deep region. -/
def DeepReady (H : SimpleGraph (Fin n)) (T M : Finset (Fin n)) (t : ℕ) : Prop :=
  let U := T.filter (fun x => t ≤ depth H T x + 1) \ M
  let start := M ∪ (T.filter (fun x => t < depth H T x) \ M)
  ∃ I J W A K : Finset (Fin n),
    H.IsIndepSet (I : Set (Fin n)) ∧ Disjoint I J ∧
    H.IsIndepSet (J : Set (Fin n)) ∧
    (∀ x ∈ J, t ≤ depth H T x ∧ x ∉ M) ∧
    M.card ≤ (I ∩ M).card + W.card ∧ W ∪ A ⊆ U \ J ∧
    Disjoint W A ∧ K.card ≤ A.card ∧
    (∀ x ∈ J, ∀ y ∈ W ∪ A, H.Adj x y → x ∈ K) ∧
    ReflTransGen (Jump H) start (I ∪ J)

theorem DeepReady.bound (h : DeepReady H T M t)
    (hc : H.Connected) (ht : T.card < n) (htwo : 2 ≤ t)
    (hm : H.IsIndepSet (M : Set (Fin n)))
    (hp : ∃ x, ReflTransGen (Jump H) (univ.erase x)
      (M ∪ (T.filter (fun x => t < depth H T x) \ M))) :
    M.card ≤ F H + (T.filter (fun x => t ≤ depth H T x + 1) \ M).card := by
  obtain ⟨I,J,W,A,K,hi,hd,hj,deep,size,sub,dt,balance,mark,play⟩ := h
  obtain ⟨x,hx⟩ := hp
  refine local_prepared_bound hi hd hm ?_ ?_ ?_ hj size sub dt balance mark
    ⟨x,hx.trans play⟩
  · intro v hv
    obtain ⟨v₁,v₂⟩ := deep v hv
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(depth_pos_iff hc ht).mp (by omega),by omega⟩,v₂⟩
  · exact fun _ hv => mem_compl.mpr (mem_sdiff.mp hv).2
  intro v hv w hw vw
  have := (deep v hv).1
  have := depth_adj_le hc ht vw
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(depth_pos_iff hc ht).mp (by omega),by omega⟩,
    mem_compl.mp hw⟩

/-- With the forest preparation as an explicit hypothesis, the two
terminal configurations force two full copies of k in the outer layers. -/
theorem deep_tally {b k q : ℕ}
    (hi : H.IsIndepSet (M : Set (Fin n))) (hm : M.card = H.indepNum)
    (ready : DeepReady H T M (d+g))
    (hb : 5 ≤ b) (ht : T.card < n) (hc : H.Connected)
    (hdeg : ∀ x ∉ T, 60*b ≤ (Tᶜ.filter (H.Adj x)).card)
    (hcut : ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card → ∃ x ∈ A, ∃ y ∈ B, H.Adj x y)
    (hd : 1 ≤ d) (hqb : q ≤ b) (hhigh : (T.filter (fun x => d < depth H T x)).card ≤ q)
    (hg : (q : ℝ) < φ ^ g)
    (hcost : (6:ℝ)+5*(∑ v ∈ T.filter (fun x => depth H T x ≤ d+g), φ ^ depth H T v) ≤ b)
    (hk : 0 < k) (hl : F H + k ≤ H.indepNum) :
    2*k + (g-2)/2 ≤ q := by
  obtain ⟨⟨v,hv⟩,other,tally⟩ := paired_context hi hm hb ht hc hdeg hcut hd hqb hhigh hg hcost hk hl
  have two : 2 ≤ g := by
    by_contra! low
    have qlow : (q : ℝ) < 2 := lt_of_lt_of_le hg
      ((pow_le_pow_right₀ Real.one_lt_goldenRatio.le (show g ≤ 1 by omega)).trans
        (by simpa using Real.goldenRatio_lt_two.le))
    have small : q < 2 := by exact_mod_cast qlow
    have := tally g le_rfl
    omega
  have estimate := ready.bound hc ht (by omega) hi ⟨v,by
    convert hv using 1
    ext; simp⟩
  have eq : T.filter (fun x => d+g ≤ depth H T x + 1) =
      T.filter (fun x => d+(g-2) < depth H T x) := by
    ext x
    simp only [mem_filter]
    apply and_congr_right
    intro _
    omega
  rw [eq] at estimate
  have := tally (g-2) (by omega)
  omega

end EdgeLoss

#print axioms EdgeLoss.DeepReady.bound
#print axioms EdgeLoss.deep_tally
