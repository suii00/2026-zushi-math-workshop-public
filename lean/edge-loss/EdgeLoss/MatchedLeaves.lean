module

public import EdgeLoss.CoverMatch

@[expose] public section

/-! Extra leaves on a maximum matching, and the numerical part of the
argument with at most three copies. The tree certificate and projection
of plays onto the copies are separate inputs. -/

namespace EdgeLoss.MatchedLeaves
open SimpleGraph Finset Delivery
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {I S : Finset V}

/-- For any maximum matching, the uncovered complement can be attached
injectively to covered target vertices. -/
theorem attach (ind : G.IsIndepSet (I : Set V))
    (best : ∀ U : Finset V, G.IsIndepSet (U : Set V) → U.card ≤ I.card)
    (p : Paired G S (matchNum G univ)) :
    ∃ f : ↥(Iᶜ \ S) → V, Function.Injective f ∧
        ∀ x, f x ∈ I ∩ S ∧ G.Adj x (f x) := by
  have hit {x y : V} (e : G.Adj x y) (h : x ∉ S) : y ∈ S := by
    by_contra hy
    have bad := (p.step e h hy).le_match (subset_univ _)
    omega
  have stable : G.IsIndepSet (↑(Iᶜ \ S) : Set V) :=
    fun _ h _ h' _ e => (mem_sdiff.mp h').2 (hit e (mem_sdiff.mp h).2)
  obtain ⟨f,hf,good⟩ := CoverMatch.assign ind best stable sdiff_subset
  exact ⟨f,hf,fun a => ⟨mem_inter.mpr ⟨(good a).1,
    hit (good a).2 (mem_sdiff.mp a.property).2⟩,(good a).2⟩⟩

/-- Two scores, unused target vertices, and the move bound at the hub. -/
theorem copies (n m α ν a b k u v F : ℤ)
    (size : n = α + ν + a + b) (pos : 0 < k)
    (closed : 0 ≤ 9*(u+v) - 8*(k*ν) + 48*(k*b) + 30*(k*a))
    (left : u + k*(α-ν+b) ≤ F) (right : v + k*(α-ν+b) ≤ F)
    (moves : k*m ≤ k*n-F) :
    9*(m+α-n) ≤ 5*ν+15*(n-α-ν) := by
  rw [show n-α-ν = a+b by omega]
  apply le_of_mul_le_mul_left _ pos
  simp only [mul_add, mul_sub, mul_left_comm k (9 : ℤ), mul_left_comm k (5 : ℤ),
    mul_left_comm k (15 : ℤ)] at left right ⊢
  omega

theorem ratio {n α ν d : ℤ} (third : 3*d ≤ 2*α) (rank : d ≤ ν)
    (mixed : 9*d ≤ 5*ν+15*(n-α-ν)) : 83*d ≤ 30*n := by omega

theorem sparse {n α ν d : ℤ}
    (half : 2*d ≤ α+5*(n-α-ν)) (mixed : 9*d ≤ 5*ν+15*(n-α-ν)) :
    19*d ≤ 5*n+35*(n-α-ν) := by omega

theorem finite {n α ν F : ℤ} (third : α ≤ 3*F) (rank : α-F ≤ ν)
    (mixed : 9*(α-F) ≤ 5*ν+15*(n-α-ν)+3) :
    83*(α-F) ≤ 30*n+6 ∧ (10*n+20*(n-α-ν)-2 ≤ 19*α → α ≤ 2*F) := by
  constructor
  · omega
  · intro h
    omega

end EdgeLoss.MatchedLeaves
