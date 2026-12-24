module

public import Mathlib

@[expose] public section

/-!
# 問題 13 の派生問題における非同型数

第 21 巡の原稿第 3 節。頂点集合を `Fin n` とし、連結性は課さずに
単純グラフを同型で割る。原稿の `i(n)` はこの商の濃度である。
-/

namespace EdgeLoss.Counting

/-- 頂点名だけが異なるグラフを同一視する。 -/
def isoSetoid (n : ℕ) : Setoid (SimpleGraph (Fin n)) where
  r G H := Nonempty (G ≃g H)
  iseqv := {
    refl := fun _ => ⟨SimpleGraph.Iso.refl⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩
  }

/-- `n` 頂点の単純グラフの同型類。 -/
abbrev Class (n : ℕ) := Quotient (isoSetoid n)

def toClass {n : ℕ} (G : SimpleGraph (Fin n)) : Class n := Quotient.mk _ G

theorem toClass_eq {n : ℕ} {G H : SimpleGraph (Fin n)} :
    toClass G = toClass H ↔ Nonempty (G ≃g H) :=
  Quotient.eq

theorem toClass_surjective {n : ℕ} : Function.Surjective (@toClass n) :=
  Quotient.mk_surjective

/-- 連結、非連結を合わせた非同型数。 -/
noncomputable def i (n : ℕ) : ℕ := Nat.card (Class n)

/-- 外側のうち、深い `s` 点から中心への辺は合わせて高々 1 本、
浅い `u` 点から中心への辺は各点で高々 `n / 100` 本とする。 -/
def Exterior {n : ℕ} (s u : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ U S : Finset (Fin n), Disjoint U S ∧ U.card = u ∧ S.card = s ∧
    (∀ x ∈ U, Nat.card {y : Fin n // y ∉ U ∧ y ∉ S ∧ G.Adj x y} ≤ n / 100) ∧
    Set.Subsingleton {p : Fin n × Fin n |
      p.1 ∈ S ∧ p.2 ∉ U ∧ p.2 ∉ S ∧ G.Adj p.1 p.2}

end EdgeLoss.Counting
