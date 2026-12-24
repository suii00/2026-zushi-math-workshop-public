module

public import EdgeLoss.Before
public import EdgeLoss.After
public import EdgeLoss.Counting
public import EdgeLoss.Scale

@[expose] public section

/-!
# 問題13　辺を消すと損失を生じるグラフの構成と数え上げ

第21巡「When one edge matters in fool's solitaire」第4節。
同型による盤の移し替えで跳躍、終局、辺削除による損失が保存される。
遠端の標識付きグラフから主張を満たす標識付き構成への単射を作る。
-/

noncomputable section
namespace EdgeLoss

open SimpleGraph Finset Relation Counting Gadget
open scoped Classical goldenRatio

section Relabel

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

theorem Jump.map_iso (e : G ≃g H) {p q : Finset V} (h : Jump G p q) :
    Jump H (p.map e.toEquiv.toEmbedding) (q.map e.toEquiv.toEmbedding) := by
  obtain ⟨a,b,c,hab,hbc,ha,hb,hc,rfl⟩ := h
  let f := e.toEquiv.toEmbedding
  refine ⟨f a, f b, f c, e.map_adj_iff.mpr hab, e.map_adj_iff.mpr hbc,
    (mem_map' f).mpr ha, (mem_map' f).mpr hb, mt (mem_map' f).mp hc, ?_⟩
  rw [map_insert, map_erase, map_erase]

variable [Fintype V] [Fintype W]

theorem Finish.map_iso (e : G ≃g H) {p : Finset V} (h : Finish G p) :
    Finish H (p.map e.toEquiv.toEmbedding) := by
  obtain ⟨⟨x,play⟩,halt⟩ := h
  constructor
  · refine ⟨e x, ?_⟩
    have hp : ReflTransGen (Jump H) ((univ.erase x).map e.toEquiv.toEmbedding)
        (p.map e.toEquiv.toEmbedding) := by
      clear halt
      induction play with
      | refl => exact .refl
      | tail _ hj ih => exact ih.tail (hj.map_iso e)
    rwa [map_erase, map_univ_equiv] at hp
  · rintro ⟨q,hq⟩
    have hj := hq.map_iso e.symm
    have he : (e.toEquiv.toEmbedding.trans e.symm.toEquiv.toEmbedding) =
        Function.Embedding.refl V := by
      ext v
      exact e.symm_apply_apply v
    rw [Finset.map_map, he, Finset.map_refl] at hj
    exact halt ⟨_,hj⟩

/-- 全ての開始点と終局に関する最大値も同型で不変。 -/
theorem F_iso (e : G ≃g H) : F G = F H := by
  apply le_antisymm
  · exact F_le fun _ hp => by simpa only [card_map] using le_F (hp.map_iso e)
  · exact F_le fun _ hp => by simpa only [card_map] using le_F (hp.map_iso e.symm)

private def deleted_iso (e : G ≃g H) (x y : V) :
    G.deleteEdges {s(x,y)} ≃g H.deleteEdges {s(e x,e y)} where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    change (H.deleteEdges _).Adj (e a) (e b) ↔ (G.deleteEdges _).Adj a b
    simp only [deleteEdges_adj, e.map_adj_iff, Set.mem_singleton_iff, Sym2.eq_iff,
      e.injective.eq_iff]

theorem Loss.map_iso {k : ℕ} (e : G ≃g H) (h : Loss k G) : Loss k H := by
  obtain ⟨hc, edge, he, hd, hf⟩ := h
  induction edge using Sym2.inductionOn with
  | _ x y =>
    let f := deleted_iso e x y
    refine ⟨e.connected_iff.mp hc, s(e x,e y), e.map_adj_iff.mpr he, f.connected_iff.mp hd, ?_⟩
    rwa [← F_iso f, ← F_iso e]

theorem loss_iso_iff {k : ℕ} (e : G ≃g H) : Loss k G ↔ Loss k H :=
  ⟨Loss.map_iso e, Loss.map_iso e.symm⟩

end Relabel


/-- 遠端の二点の間に辺を足していないので、そこへの制限が元の盤になる。 -/
theorem Gadget.core_adj {Q : Type} {G : SimpleGraph Q} {c x y : Q} {l m : ℕ} :
    (board l m G c true).Adj (sp (Path.core x)) (sp (Path.core y)) ↔ G.Adj x y := by
  constructor
  · intro h
    change Edge G c true _ _ at h
    cases h with
    | spine h =>
      rcases h with h | h
      · cases h with
        | inside a => exact a
      · cases h with
        | inside a => exact a.symm
  · exact fun h => Edge.spine (.inl (.inside h))

/-- 遠端の盤を接続し、辺削除による k 個以上の損失を実現する。 -/
theorem construct_loss {Q : Type} [Fintype Q] {G : SimpleGraph Q} {k m l : ℕ}
    (hm : 3*k + 8 ≤ 2*m) (hl : Odd l)
    (hln : L (6*m + 3 + l + Fintype.card Q) + 4 ≤ (l : ℝ) + 1)
    (hc : G.Connected) (hG : F G = G.indepNum) :
    ∃ c, Loss k (board l m G c true) := by
  obtain ⟨c, hb⟩ := before_optimal m hl hc hG
  have hp : 0 < l := by have := Nat.odd_iff.mp hl; omega
  refine ⟨c, board_connected hp hc, bridge, bridge_mem, ?_⟩
  rw [delete_bridge]
  exact ⟨board_connected hp hc, (after_bound hm hp hc hln).trans hb⟩

/-- 遠端の盤ごとに接続点を一つ選ぶ。標識の付与には全ての盤で同じ
全単射を使うため、接続点の選択によらず元の標識付きグラフを復元できる。 -/
theorem lower_construct (k n m l N : ℕ) (hm : 3*k + 8 ≤ 2*m) (hl : Odd l)
    (hln : L n + 4 ≤ (l : ℝ) + 1) (he : n = 6*m + 3 + l + N) (_hN : 2 ≤ N)
    (hcore : ∀ q : Core N, q.val.Connected ∧ F q.val = q.val.indepNum) :
    Nat.card (Core N) ≤ ED k n * n.factorial := by
  have hsize : Fintype.card (Node l m (Fin N)) = n := by
    rw [card_node, Fintype.card_fin, he]
  let e := Fintype.equivFinOfCardEq hsize
  have hex (q : Core N) : ∃ c, Loss k (board l m q.val c true) := by
    refine construct_loss hm hl ?_ (hcore q).1 (hcore q).2
    rwa [Fintype.card_fin, ← he]
  choose c hc using hex
  let encode (q : Core N) : SimpleGraph (Fin n) :=
    (board l m q.val (c q) true).comap e.symm
  have inj : Function.Injective encode := by
    intro q r h
    apply Subtype.ext
    ext x y
    have hh : (encode q).Adj (e (sp (Path.core x))) (e (sp (Path.core y))) ↔
        (encode r).Adj (e (sp (Path.core x))) (e (sp (Path.core y))) := by rw [h]
    simpa only [encode, comap_adj, Equiv.symm_apply_apply, Gadget.core_adj] using hh
  apply classes_lower (S := exceptions k n) encode inj
  intro q
  exact ⟨encode q, rfl, (hc q).map_iso (Iso.comap e.symm _).symm⟩

#print axioms EdgeLoss.F_iso
#print axioms EdgeLoss.loss_iso_iff
#print axioms EdgeLoss.construct_loss
#print axioms EdgeLoss.lower_construct

end EdgeLoss
end
