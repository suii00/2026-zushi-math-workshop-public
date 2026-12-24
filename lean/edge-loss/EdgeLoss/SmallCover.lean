module

public import EdgeLoss.MatchNumber

@[expose] public section

/-!
# Fractional vertex covers for matching number at most one

Two edges must intersect. Either one vertex meets all edges, or the
edges form a triangle and assigning one half at each vertex suffices.
-/

namespace EdgeLoss.Delivery

open Finset

variable {V : Type} [DecidableEq V] {H : SimpleGraph V} {S : Finset V}

private lemma intersecting (h : matchNum H S ≤ 1)
    {a b x y : V} (ha : a ∈ S) (hb : b ∈ S) (e : H.Adj a b)
    (hx : x ∈ S) (hy : y ∈ S) (f : H.Adj x y) :
    x = a ∨ x = b ∨ y = a ∨ y = b := by
  by_contra! hn
  have p := (Paired.empty (H := H)).step e (by simp) (by simp)
  have q := p.step f (by simp [hn.1,hn.2.1]) (by simp [hn.2.2.1,hn.2.2.2])
  have := q.le_match (T := S) (by simp [insert_subset_iff,hx,hy,ha,hb])
  omega

theorem small_cover (h : matchNum H S ≤ 1) :
    ∃ f : V → ℝ, (∀ x ∈ S, 0 ≤ f x) ∧
      (∀ x ∈ S, ∀ y ∈ S, H.Adj x y → 1 ≤ f x + f y) ∧
      (∑ x ∈ S, f x) < (matchNum H S : ℝ) + 1 := by
  by_cases h₀ : matchNum H S = 0
  · refine ⟨fun _ => 0, by simp, ?_, by simp [h₀]⟩
    intro x hx y hy e
    have p := (Paired.empty (H := H)).step e (by simp) (by simp)
    have := p.le_match (T := S) (by simp [insert_subset_iff,hx,hy])
    omega
  have h₁ : matchNum H S = 1 := by omega
  by_cases star : ∃ a ∈ S, ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → x = a ∨ y = a
  · obtain ⟨a,ha,hstar⟩ := star
    refine ⟨fun v => if v = a then 1 else 0, ?_, ?_, by simp [ha,h₁]⟩
    · intro v _
      dsimp only; split <;> norm_num
    intro x hx y hy e
    rcases hstar x hx y hy e with rfl | rfl <;> simp [e.ne,e.ne.symm]
  push Not at star
  obtain ⟨a,ha,b,hb,ab,_⟩ := match_edge (show 0 < matchNum H S by omega)
  have other (x y : V) (hx : x ∈ S) (hy : y ∈ S) (e : H.Adj x y) :
      ∃ z ∈ S, z ≠ x ∧ H.Adj y z := by
    obtain ⟨u,hu,v,hv,f,hu',hv'⟩ := star x hx
    rcases intersecting h hx hy e hu hv f with h' | rfl | h' | rfl
    · contradiction
    · exact ⟨v,hv,hv',f⟩
    · contradiction
    · exact ⟨u,hu,hu',f.symm⟩
  obtain ⟨z,hz,za,bz⟩ := other a b ha hb ab
  obtain ⟨w,hw,wb,aw⟩ := other b a hb ha ab.symm
  have wz : w = z := by
    have := intersecting h hb hz bz ha hw aw
    grind
  subst w
  let T : Finset V := {a,b,z}
  have ends {x y : V} (hx : x ∈ S) (hy : y ∈ S) (e : H.Adj x y) : x ∈ T := by
    have := intersecting h ha hb ab hx hy e
    have := intersecting h ha hz aw hx hy e
    have := intersecting h hb hz bz hx hy e
    simp only [T,mem_insert,mem_singleton]
    grind
  refine ⟨fun v => if v ∈ T then 1/2 else 0, ?_, ?_, ?_⟩
  · intro v _
    dsimp only; split <;> norm_num
  · intro x hx y hy e
    norm_num [ends hx hy e, ends hy hx e.symm]
  · rw [← sum_filter, sum_const, nsmul_eq_mul, h₁]
    have he : (S.filter (· ∈ T)) = T := by ext; simp [T]; grind
    rw [he]
    simp [T,ab.ne,za.symm,bz.ne]
    norm_num

#print axioms small_cover

end EdgeLoss.Delivery
