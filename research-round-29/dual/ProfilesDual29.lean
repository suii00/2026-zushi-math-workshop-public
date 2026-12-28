import EdgeLoss.Game

namespace ProfilesDual29

open EdgeLoss SimpleGraph Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {p : Finset V}

/-- 幹 0,1,2,3,4 の 2 から枝 5,6,7 を出す。
    1,2 が空なら、五跳躍で局所の占有を 1 だけにする。
    余分な辺や外側の状態に仮定を置かない。 -/
theorem fork (f : Fin 8 → V) (hf : Function.Injective f)
    (a : G.Adj (f 0) (f 1)) (b : G.Adj (f 1) (f 2))
    (c : G.Adj (f 2) (f 3)) (d : G.Adj (f 3) (f 4))
    (e : G.Adj (f 2) (f 5)) (g : G.Adj (f 5) (f 6))
    (h : G.Adj (f 6) (f 7))
    (hp : ∀ i, f i ∈ p ↔ i ≠ 1 ∧ i ≠ 2) :
    ∃ p₁ p₂ p₃ p₄ q, Jump G p p₁ ∧ Jump G p₁ p₂ ∧ Jump G p₂ p₃ ∧
      Jump G p₃ p₄ ∧ Jump G p₄ q ∧
      (∀ i, f i ∈ q ↔ i = 1) ∧
      (∀ v, v ∉ Set.range f → (v ∈ q ↔ v ∈ p)) := by
  let p₁ := insert (f 2) ((p.erase (f 4)).erase (f 3))
  let p₂ := insert (f 1) ((p₁.erase (f 5)).erase (f 2))
  let p₃ := insert (f 2) ((p₂.erase (f 0)).erase (f 1))
  let p₄ := insert (f 5) ((p₃.erase (f 7)).erase (f 6))
  let q := insert (f 1) ((p₄.erase (f 5)).erase (f 2))
  refine ⟨p₁,p₂,p₃,p₄,q, ⟨f 4,f 3,f 2,d.symm,c.symm,?_,?_,?_,rfl⟩,
    ⟨f 5,f 2,f 1,e.symm,b.symm,?_,?_,?_,rfl⟩,
    ⟨f 0,f 1,f 2,a,b,?_,?_,?_,rfl⟩,
    ⟨f 7,f 6,f 5,h.symm,g.symm,?_,?_,?_,rfl⟩,
    ⟨f 5,f 2,f 1,e.symm,b.symm,?_,?_,?_,rfl⟩, ?_, ?_⟩
  case refine_17 =>
    intro v hv
    have ne : ∀ i, v ≠ f i := by
      intro i h'
      exact hv ⟨i,h'.symm⟩
    simp [p₁,p₂,p₃,p₄,q,ne]
  all_goals simp [p₁,p₂,p₃,p₄,q,hf.eq_iff,hp]
  decide

end ProfilesDual29

#print axioms ProfilesDual29.fork
