import LeanPractice

/-! 問題13。全頂点を盤とし、局面を駒のある頂点の集合で表す。 -/

namespace PegBridge

variable {V : Type*} [DecidableEq V]

/-- p から q を越えて r へ跳ぶ。p と r の間に辺があってもよい。
    p ≠ q は単純グラフの隣接から、p, q と r の相異は駒の有無から従う。 -/
def Move (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ p ∈ A, ∃ q ∈ A, ∃ r ∉ A, G.Adj p q ∧ G.Adj q r ∧
    B = insert r ((A.erase p).erase q)

variable [Fintype V] {G : SimpleGraph V} {H K B : Finset V}

private theorem jump_compl (H : Finset V) {p q r : V} (pr : p ≠ r) (qr : q ≠ r) :
    Finset.univ \ FoolsSolitaire.jump H p q r =
      insert r (((Finset.univ \ H).erase p).erase q) := by
  ext v
  by_cases h : v = r
  · subst v
    simp [FoolsSolitaire.jump, pr.symm, qr.symm]
  · simp only [FoolsSolitaire.jump, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, Finset.mem_erase]
    tauto

/-- 着手の両方向を照合する。特に、穴の記述で終局なら駒の記述でも動けない。 -/
theorem move_iff_step :
    Move G (Finset.univ \ H) B ↔
      ∃ K, FoolsSolitaire.Step G Finset.univ H K ∧ B = Finset.univ \ K := by
  constructor
  · rintro ⟨p, hp, q, hq, r, hr, pq, qr, rfl⟩
    have pr : p ≠ r := fun e => hr (e ▸ hp)
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hp hq hr
    have legal : FoolsSolitaire.Legal G Finset.univ H p q r :=
      ⟨Finset.subset_univ _, Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _,
        pq.ne, pr, qr.ne, pq, qr, hp, hq, hr⟩
    exact ⟨_, ⟨p, q, r, legal, rfl⟩, (jump_compl H pr qr.ne).symm⟩
  · rintro ⟨K, ⟨p, q, r, legal, rfl⟩, rfl⟩
    obtain ⟨_, _, _, _, _, pr, _, pq, qr, hp, hq, hr⟩ := legal
    exact ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp⟩,
      q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hq⟩,
      r, fun h => (Finset.mem_sdiff.mp h).2 hr, pq, qr, jump_compl H pr qr.ne⟩

theorem play_of_reach (play : FoolsSolitaire.Reach G Finset.univ H K) :
    Relation.ReflTransGen (Move G) (Finset.univ \ H) (Finset.univ \ K) := by
  induction play with
  | refl _ => exact .refl
  | tail _ step ih => exact ih.tail (move_iff_step.mpr ⟨_, step, rfl⟩)

/-- 一つの穴とそこからの一つの終局を先に選び、全ての独立集合と比較する。
    最初から動けない場合は零手を許す。連結性は仮定しない。 -/
theorem half_bound (G : SimpleGraph V) (size : 2 ≤ Fintype.card V) :
    ∃ x : V, ∃ P : Finset V,
      Relation.ReflTransGen (Move G) (Finset.univ.erase x) P ∧
      (∀ B, ¬ Move G P B) ∧
      ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 2 * P.card := by
  obtain ⟨x, _, K, play, stop, bound⟩ :=
    FoolsSolitaire.solitaire_witness (G := G) Finset.univ size
  refine ⟨x, Finset.univ \ K, ?_, ?_, fun I hi => bound I ⟨Finset.subset_univ _, hi⟩⟩
  · rw [← Finset.sdiff_singleton_eq_erase]
    exact play_of_reach play
  · intro B move
    obtain ⟨_, ⟨p, q, r, legal, _⟩, _⟩ := move_iff_step.mp move
    exact stop.2 p q r legal

open FoolsSolitaire

omit [Fintype V] in
/-- 初期穴を指定した場合は、同じ帰納法から切り捨ての下界を取り出せる。 -/
theorem fixed_floor (G : SimpleGraph V) (S : Finset V) (conn : Connected G S)
    (size : 2 ≤ S.card) (x : V) (hx : x ∈ S) :
    alpha G S / 2 ≤ f G S {x} := by
  have h := ((bundle_of_producers (all_producers G) conn size).2.1.1 x hx).2
  omega

end PegBridge

#print axioms PegBridge.half_bound
#print axioms PegBridge.fixed_floor
