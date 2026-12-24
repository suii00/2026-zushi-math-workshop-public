module

public import EdgeLoss.Pagoda
public import EdgeLoss.Cone

@[expose] public section

/-!
# A cone where even all real pagoda functions miss the obstruction

The spares induce two triangles and two isolated points. They are all
occupied, while the connector and the three-edge arm are empty.
A matching can cover only two pairs. Every real additive jump inequality
nevertheless allows the target weight, by averaging the three edges
of each triangle with coefficient one half.
-/

namespace EdgeLoss.Delivery.NoPagoda
open SimpleGraph Finset
open scoped Classical
noncomputable section

abbrev Node := Vertex (Fin 8) 3

def spare (i : Fin 8) : Node := .inl i

def A : Finset Node := {spare 0,spare 1,spare 2}
def B : Finset Node := {spare 3,spare 4,spare 5}

def graph : SimpleGraph Node where
  Adj x y := (board (Fin 8) 3).Adj x y ∧
    (level x = 0 → level y = 0 → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))
  symm := ⟨fun _ _ h => ⟨h.1.symm,
    fun hy hx => (h.2 hx hy).imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def initial : Finset Node :=
  univ.map (Function.Embedding.inl : Fin 8 ↪ Node)

theorem is_cone : Cone graph := by
  refine ⟨fun _ _ h => h.1, ?_⟩
  intro x y hxy
  have ne : x ≠ y := by rintro rfl; omega
  exact ⟨⟨ne,by omega,by omega⟩,by intro _ _; omega⟩

private lemma paired_bound {U : Finset Node} {k : ℕ} (hp : Paired graph U k)
    (hu : ∀ x ∈ U, level x = 0) :
    k ≤ (U ∩ A).card / 2 + (U ∩ B).card / 2 := by
  induction hp with
  | empty => omega
  | @step S j x y h e hx hy ih =>
    have hl : S ⊆ insert x (insert y S) := (subset_insert _ _).trans (subset_insert _ _)
    have k₀ := ih (fun a ha => hu _ (hl ha))
    have grow (T : Finset Node) (hx' : x ∈ T) (hy' : y ∈ T) :
        (insert x (insert y S) ∩ T).card = (S ∩ T).card + 2 := by
      rw [insert_inter_of_mem hx',insert_inter_of_mem hy',
        card_insert_of_notMem (by simp [e.ne,hx]),card_insert_of_notMem (by simp [hy])]
    have hA := card_le_card (inter_subset_inter_right (u := A) hl)
    have hB := card_le_card (inter_subset_inter_right (u := B) hl)
    rcases e.2 (hu x (by simp)) (hu y (by simp)) with h' | h'
    · have := grow A h'.1 h'.2
      omega
    · have := grow B h'.1 h'.2
      omega

theorem matching_bound : matchNum graph (spares initial) ≤ 2 := by
  obtain ⟨U,hU,hp⟩ := match_attained graph (spares initial)
  have h := paired_bound hp (fun x hx => (mem_filter.mp (hU hx)).2)
  have a : (U ∩ A).card ≤ 3 := by
    simpa only [show A.card = 3 by decide] using card_le_card (inter_subset_right (s₁:=U) (s₂:=A))
  have b : (U ∩ B).card ≤ 3 := by
    simpa only [show B.card = 3 by decide] using card_le_card (inter_subset_right (s₁:=U) (s₂:=B))
  omega

theorem obstruction :
    mass initial = 8 ∧ reserve graph initial ≤ 2 ∧ ¬ reaches graph initial := by
  have hr : reserve graph initial ≤ 2 := by
    unfold reserve
    have hz : (∑ x ∈ initial, Nat.fib (level x)) = 0 := by
      rw [initial,sum_map]
      exact sum_eq_zero (fun _ _ => rfl)
    rw [hz,add_zero]
    convert! matching_bound using 2
  refine ⟨?_,hr,?_⟩
  · rw [mass,initial,sum_map]
    calc
      _ = ∑ _i : Fin 8, (1 : ℕ) := sum_congr rfl (fun _ _ => rfl)
      _ = _ := by simp
  · intro h
    have lo : 3 ≤ reserve graph initial := ((cone_iff is_cone).mp h).2
    omega

private abbrev c : Node := port (Fin 8) 3
private abbrev t₁ : Node := .inr 1
private abbrev t₂ : Node := .inr 2

private lemma edge_port (i : Fin 8) : graph.Adj (spare i) c :=
  is_cone.path _ _ rfl

private lemma triangle (i j : Fin 8) (h : i ≠ j)
    (hp : (spare i ∈ A ∧ spare j ∈ A) ∨ (spare i ∈ B ∧ spare j ∈ B)) :
    graph.Adj (spare i) (spare j) :=
  ⟨⟨by simp [spare,h], by simp [spare,level], by simp [spare,level]⟩,fun _ _ => hp⟩

/-- Every signed real assignment satisfying all jump inequalities
passes the single-peg comparison. No sign hypothesis is needed. -/
theorem signed_bound (w : Node → ℝ)
    (h : ∀ x y z, graph.Adj x y → graph.Adj y z → x ≠ z → w z ≤ w x + w y) :
    w (target (Fin 8) 3) ≤ ∑ x ∈ initial, w x := by
  have via (i j : Fin 8) (e : graph.Adj (spare i) (spare j)) :
      w c ≤ w (spare i) + w (spare j) :=
    h _ _ _ e (edge_port j) (by simp [spare,c,port])
  have e₁ : graph.Adj c t₁ := is_cone.path _ _ rfl
  have e₂ : graph.Adj t₁ t₂ := is_cone.path _ _ rfl
  have e₃ : graph.Adj t₂ (target (Fin 8) 3) := is_cone.path _ _ rfl
  have a := via 0 1 (triangle _ _ (by decide) (by decide))
  have b := via 1 2 (triangle _ _ (by decide) (by decide))
  have d := via 2 0 (triangle _ _ (by decide) (by decide))
  have e := via 3 4 (triangle _ _ (by decide) (by decide))
  have f := via 4 5 (triangle _ _ (by decide) (by decide))
  have g := via 5 3 (triangle _ _ (by decide) (by decide))
  have u := h _ _ _ (edge_port 6) e₁ (by decide)
  have v := h _ _ _ (edge_port 7) e₁ (by decide)
  have s := h _ _ _ e₁ e₂ (by decide)
  have t := h _ _ _ e₂ e₃ (by decide)
  rw [initial,sum_map]
  change _ ≤ ∑ i : Fin 8, w (spare i)
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change _ ≤ w (spare 0) + (w (spare 1) + (w (spare 2) + (w (spare 3) +
    (w (spare 4) + (w (spare 5) + (w (spare 6) + w (spare 7)))))))
  linarith

/-- Non-reachability even though the intersection of all additive
pagoda tests contains this initial configuration. -/
theorem no_pagoda :
    Cone graph ∧ ¬ reaches graph initial ∧
    ∀ w, Pagoda graph w → w (target (Fin 8) 3) ≤ ∑ x ∈ initial, w x :=
  ⟨is_cone,obstruction.2.2,fun w hw => signed_bound w hw.2⟩

#print axioms obstruction
#print axioms signed_bound
#print axioms no_pagoda

end
end EdgeLoss.Delivery.NoPagoda
