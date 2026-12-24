module

public import Mathlib

@[expose] public section

/-!
# 問題 13 の派生問題における中心の閉路

第 21 巡の原稿第 2 節。長い閉路を最長路から作り、最長閉路の外に
頂点があれば矛盾を導く。外部成分全体の代わりに、外の 1 点とその外部近傍
だけを使う。閉路上でそこに接する点が少なくとも `b` 点あることを示し、
それらの後続点を結ぶ辺で閉路を延長する。
-/

namespace EdgeLoss

open SimpleGraph Finset
open scoped Classical

namespace Hamiltonian

variable {n b : ℕ} {Y : Finset (Fin n)} {H : SimpleGraph (Fin n)} {h : Fin n}

private theorem longest (Y : Finset (Fin n)) (P : List (Fin n) → Prop)
    (hex : ∃ l, l.Nodup ∧ l.toFinset ⊆ Y ∧ P l) :
    ∃ l, l.Nodup ∧ l.toFinset ⊆ Y ∧ P l ∧
      ∀ k, k.Nodup → k.toFinset ⊆ Y → P k → k.length ≤ l.length := by
  let A := Y.powerset.filter fun S => ∃ l : List (Fin n), l.Nodup ∧ l.toFinset = S ∧ P l
  have memA (l : List (Fin n)) (hn : l.Nodup) (hs : l.toFinset ⊆ Y) (hp : P l) :
      l.toFinset ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr hs, l, hn, rfl, hp⟩
  obtain ⟨k, hk, hs, hp⟩ := hex
  obtain ⟨S, hS, hm⟩ := A.exists_max_image Finset.card ⟨_, memA k hk hs hp⟩
  obtain ⟨hsy, l, hl, rfl, hpl⟩ := mem_filter.mp hS
  refine ⟨l, hl, mem_powerset.mp hsy, hpl, ?_⟩
  intro j hj hsj hpj
  simpa only [List.toFinset_card_of_nodup hl, List.toFinset_card_of_nodup hj]
    using hm _ (memA j hj hsj hpj)

/-- 最長路の先頭の近傍は全てその路にある。先頭から十分離れた近傍で閉じる。 -/
private theorem large_cycle (hb : 0 < b) (hh : h ∈ Y)
    (hdeg : ∀ v ∈ Y, 20 * b ≤ (Y.filter (H.Adj v)).card) :
    ∃ l : List (Fin n), l.Nodup ∧ l.toFinset ⊆ Y ∧
      Cycle.Chain H.Adj l ∧ 2 * b ≤ l.length := by
  let P (l : List (Fin n)) := l.IsChain H.Adj ∧ l ≠ []
  obtain ⟨l, hn, hsub, ⟨hp, hne⟩, hmax⟩ := longest Y P
    ⟨[h], by simp, by simpa, List.isChain_singleton _, by simp⟩
  rcases l with _ | ⟨v, p⟩
  · contradiction
  have hv := hsub (List.mem_toFinset.mpr List.mem_cons_self)
  let N := Y.filter (H.Adj v)
  have hN : 20 * b ≤ N.card := hdeg v hv
  have hNs : N ⊆ p.toFinset := by
    intro x hx
    obtain ⟨hxY, hadj⟩ := mem_filter.mp hx
    by_contra h
    have hm : x ∉ v :: p := by
      simp only [List.mem_toFinset] at h
      simp [hadj.ne.symm, h]
    have hs : (x :: v :: p).toFinset ⊆ Y := by
      rw [List.toFinset_cons]
      exact insert_subset hxY hsub
    have hle := hmax (x :: v :: p) (List.nodup_cons.mpr ⟨hm, hn⟩)
      hs ⟨.cons_cons hadj.symm hp, by simp⟩
    simp at hle
  have plen : 20 * b ≤ p.length := hN.trans ((card_le_card hNs).trans p.toFinset_card_le)
  have htlen : (p.take (2 * b)).length = 2 * b := by
    rw [List.length_take, min_eq_left (by omega)]
  have hsmall : (p.take (2 * b)).toFinset.card < N.card :=
    lt_of_le_of_lt (List.toFinset_card_le _) (by omega)
  obtain ⟨x, hx, hxt⟩ := exists_mem_notMem_of_card_lt_card hsmall
  have hxd : x ∈ p.drop (2 * b) := by
    have hx' := List.mem_toFinset.mp (hNs hx)
    rw [← List.take_append_drop (2 * b) p] at hx'
    exact (List.mem_append.mp hx').resolve_left (mt List.mem_toFinset.mpr hxt)
  obtain ⟨s, t, he⟩ := List.mem_iff_append.mp hxd
  let q := p.take (2 * b) ++ s
  have eq : p = (q ++ [x]) ++ t := by
    unfold q
    rw [List.append_assoc, List.append_assoc]
    simpa only [he, List.cons_append, List.nil_append] using (List.take_append_drop (2 * b) p).symm
  have heq : v :: p = (v :: (q ++ [x])) ++ t := congrArg (List.cons v) eq
  rw [heq] at hn hp hsub
  refine ⟨v :: (q ++ [x]), hn.of_append_left, ?_, ?_, ?_⟩
  · rw [List.toFinset_append] at hsub
    exact (subset_union_left.trans hsub)
  · rw [Cycle.chain_coe_cons, List.append_assoc]
    exact List.isChain_cons_split.mpr
      ⟨hp.left_of_append, List.isChain_pair.mpr (mem_filter.mp hx).2.symm⟩
  · simp [q, htlen]
    omega

private theorem rotate_to {l : List (Fin n)} {x : Fin n} (hx : x ∈ l) :
    ∃ t, List.IsRotated l (x :: t) := by
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp hx
  exact ⟨t ++ s, List.isRotated_append (l := s) (l' := x :: t)⟩

private theorem rotation_support {l k : List (Fin n)} (hr : List.IsRotated l k) :
    l.toFinset = k.toFinset := by
  ext x
  simpa using (hr.mem_iff (a := x))

private theorem next_head {s t : List (Fin n)} {x y : Fin n}
    (hx : x ∈ x :: (s ++ y :: t)) :
    (s ++ [y]).head? = some ((x :: (s ++ y :: t)).next x hx) := by
  cases s <;> simp [List.next_cons_cons_eq]

/-- `x, y` の後続点が隣り合う場合に、区間を一つ反転し、
`x` と `y` を外の点列 `q` で結んで閉路を作り直す。 -/
private theorem splice {x y : Fin n} {s t q : List (Fin n)}
    (hc : Cycle.Chain H.Adj (x :: (s ++ y :: t)))
    (hn : (x :: (s ++ y :: t)).Nodup)
    (hx : x ∈ x :: (s ++ y :: t)) (hy : y ∈ x :: (s ++ y :: t))
    (he : H.Adj ((x :: (s ++ y :: t)).next x hx) ((x :: (s ++ y :: t)).next y hy))
    (hq : (x :: (q ++ [y])).IsChain H.Adj) :
    Cycle.Chain H.Adj (x :: (q ++ ((s ++ [y]).reverse ++ t))) := by
  have rot : List.IsRotated (x :: (s ++ y :: t)) (y :: (t ++ x :: s)) :=
    List.isRotated_append (l := x :: s) (l' := y :: t)
  have h1 := next_head hx
  have h2 : (t ++ [x]).head? = some ((x :: (s ++ y :: t)).next y hy) := by
    rw [List.isRotated_next_eq rot hn hy]
    exact next_head _
  rw [Cycle.chain_coe_cons, List.append_assoc, List.cons_append] at hc
  obtain ⟨hl, hr⟩ := List.isChain_cons_split.mp hc
  have left : (s ++ [y]).reverse.IsChain H.Adj := by
    apply List.isChain_reverse.mpr
    exact hl.tail.imp (fun _ _ h => h.symm)
  have middle : ((s ++ [y]).reverse ++ (t ++ [x])).IsChain H.Adj := by
    apply left.append hr.tail
    rw [List.getLast?_reverse, h1, List.tail_cons, h2]
    simpa using he
  rw [List.reverse_append, List.reverse_singleton, List.cons_append] at middle
  rw [Cycle.chain_coe_cons, List.append_assoc, List.append_assoc,
    List.reverse_append, List.reverse_singleton, List.cons_append, List.cons_append]
  exact List.isChain_cons_split.mpr ⟨hq, middle⟩

/-- 最長閉路において、外部を通る路で結べる二点の後続点は隣り合えない。 -/
private theorem extend_cycle {x y : Fin n} {l q : List (Fin n)}
    (hn : l.Nodup) (hs : l.toFinset ⊆ Y) (hc : Cycle.Chain H.Adj l)
    (hx : x ∈ l) (hy : y ∈ l) (he : H.Adj (l.next x hx) (l.next y hy))
    (hq : (x :: (q ++ [y])).IsChain H.Adj) (hqn : q.Nodup)
    (hqs : q.toFinset ⊆ Y \ l.toFinset) (hne : q ≠ []) :
    ∃ k : List (Fin n), k.Nodup ∧ k.toFinset ⊆ Y ∧ Cycle.Chain H.Adj k ∧ l.length < k.length := by
  have hxy : x ≠ y := by
    rintro rfl
    exact he.ne rfl
  obtain ⟨u, hr⟩ := rotate_to hx
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp
    ((List.mem_cons.mp (hr.mem_iff.mp hy)).resolve_left hxy.symm)
  have hn' := hr.perm.nodup hn
  have hc' : Cycle.Chain H.Adj (x :: (s ++ y :: t)) := by
    rw [← Cycle.coe_eq_coe.mpr hr]
    exact hc
  rw [List.isRotated_next_eq hr hn hx, List.isRotated_next_eq hr hn hy] at he
  let k := x :: (q ++ ((s ++ [y]).reverse ++ t))
  have perm : k.Perm (l ++ q) := by
    apply List.Perm.trans _ (hr.perm.symm.append_right q)
    apply List.Perm.cons
    refine List.Perm.trans (List.Perm.append_left q
      ((List.reverse_perm (s ++ [y])).append_right t)) ?_
    rw [List.append_assoc (as := s) (bs := [y]) (cs := t)]
    exact List.perm_append_comm
  have dj : l.Disjoint q := by
    intro a ha haq
    exact (mem_sdiff.mp (hqs (List.mem_toFinset.mpr haq))).2 (List.mem_toFinset.mpr ha)
  refine ⟨k, perm.symm.nodup (hn.append hqn dj), ?_,
    splice hc' hn' _ _ he hq, ?_⟩
  · intro z hz
    have hz' := List.mem_toFinset.mpr (perm.mem_iff.mp (List.mem_toFinset.mp hz))
    rw [List.toFinset_append] at hz'
    exact (union_subset hs (hqs.trans sdiff_subset)) hz'
  · rw [perm.length_eq, List.length_append]
    exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil hne)

/-- 外に残る点 `v` が閉路上に `b` 個以上の近傍を持てばそれらを使う。
それ以外では、`v` の外部近傍と辺で結ばれている閉路上の点を使う。 -/
private theorem attachments {C : Finset (Fin n)} {v : Fin n}
    (hs : 2 * b ≤ C.card) (hv : v ∈ Y \ C)
    (hdeg : 20 * b ≤ (Y.filter (H.Adj v)).card)
    (hcut : ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card →
      ∃ x ∈ A, ∃ y ∈ B, H.Adj x y) :
    ∃ A ⊆ C, b ≤ A.card ∧ ∀ x ∈ A, ∀ y ∈ A, ∃ q : List (Fin n),
      (x :: (q ++ [y])).IsChain H.Adj ∧ q.Nodup ∧ q.toFinset ⊆ Y \ C ∧ q ≠ [] := by
  let N := Y.filter (H.Adj v)
  by_cases h : b ≤ (N ∩ C).card
  · refine ⟨N ∩ C, inter_subset_right, h, ?_⟩
    intro x hx y hy
    have hx' := (mem_filter.mp (mem_inter.mp hx).1).2
    have hy' := (mem_filter.mp (mem_inter.mp hy).1).2
    exact ⟨[v], .cons_cons hx'.symm (List.isChain_pair.mpr hy'),
      by simp, by simpa using hv, by simp⟩
  have hN : b ≤ (N \ C).card := by
    have := card_sdiff_add_card_inter N C
    change 20 * b ≤ N.card at hdeg
    omega
  let A := C.filter fun x => ∃ z ∈ N \ C, H.Adj x z
  have hA : A ⊆ C := filter_subset _ _
  have hsize : b ≤ A.card := by
    by_contra! hsmall
    have hlarge : b ≤ (C \ A).card := by
      rw [card_sdiff_of_subset hA]
      omega
    obtain ⟨x, hx, z, hz, he⟩ := hcut _ _ hlarge hN
    obtain ⟨hxC, hxa⟩ := mem_sdiff.mp hx
    exact hxa (mem_filter.mpr ⟨hxC, z, hz, he⟩)
  refine ⟨A, hA, hsize, ?_⟩
  intro x hx y hy
  obtain ⟨z, hz, hxz⟩ := (mem_filter.mp hx).2
  obtain ⟨w, hw, hyw⟩ := (mem_filter.mp hy).2
  have info (a) (ha : a ∈ N \ C) : H.Adj v a ∧ a ∈ Y \ C := by
    obtain ⟨haN, haC⟩ := mem_sdiff.mp ha
    obtain ⟨haY, hva⟩ := mem_filter.mp haN
    exact ⟨hva, mem_sdiff.mpr ⟨haY, haC⟩⟩
  obtain ⟨hvz, hz'⟩ := info z hz
  obtain ⟨hvw, hw'⟩ := info w hw
  by_cases he : z = w
  · subst w
    exact ⟨[z], .cons_cons hxz (List.isChain_pair.mpr hyw.symm), by simp, by simpa using hz', by simp⟩
  · refine ⟨[z, v, w], .cons_cons hxz (.cons_cons hvz.symm
      (.cons_cons hvw (List.isChain_pair.mpr hyw.symm))), ?_, ?_, by simp⟩
    · simp [hvz.ne.symm, he, hvw.ne]
    · simp only [List.toFinset_cons, List.toFinset_nil]
      exact insert_subset hz' (insert_subset hv (insert_subset hw' (empty_subset _)))

/-- 異なる点の後続点は異なる。後続点の間の辺を元の二点に引き戻す。 -/
private theorem successor_edge {l : List (Fin n)} (hn : l.Nodup)
    {A : Finset (Fin n)} (hs : A ⊆ l.toFinset) (hA : b ≤ A.card)
    (hcut : ∀ B C : Finset (Fin n), b ≤ B.card → b ≤ C.card →
      ∃ x ∈ B, ∃ y ∈ C, H.Adj x y) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ (hx : x ∈ l) (hy : y ∈ l), H.Adj (l.next x hx) (l.next y hy) := by
  let f (x : A) := l.next x.val (List.mem_toFinset.mp (hs x.property))
  have inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have h := l.prev_next hn x.val (List.mem_toFinset.mp (hs x.property))
    have h' := l.prev_next hn y.val (List.mem_toFinset.mp (hs y.property))
    exact h.symm.trans ((congrArg (fun z : {z // z ∈ l} => l.prev z.val z.property)
      (Subtype.ext hxy : (⟨f x, List.next_mem _ _ _⟩ : {z // z ∈ l}) =
        ⟨f y, List.next_mem _ _ _⟩)).trans h')
  have hb : b ≤ (A.attach.image f).card := by
    rw [card_image_of_injective _ inj, card_attach]
    exact hA
  obtain ⟨x, hx, y, hy, he⟩ := hcut _ _ hb hb
  obtain ⟨x', _, rfl⟩ := mem_image.mp hx
  obtain ⟨y', _, rfl⟩ := mem_image.mp hy
  exact ⟨x', x'.property, y', y'.property, List.mem_toFinset.mp (hs x'.property),
    List.mem_toFinset.mp (hs y'.property), he⟩

end Hamiltonian

open Hamiltonian

/-- 指定された頂点から始めて全頂点をちょうど一度通り、出発点へ戻る。
切断条件では二組の共通部分を許す。最後に同じ後続点集合を二度使うためである。 -/
theorem hamiltonian {n b : ℕ} {Y : Finset (Fin n)} {H : SimpleGraph (Fin n)} {h : Fin n}
    (hb : 0 < b) (hh : h ∈ Y)
    (hdeg : ∀ v ∈ Y, 20 * b ≤ (Y.filter (H.Adj v)).card)
    (hcut : ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card →
      ∃ x ∈ A, ∃ y ∈ B, H.Adj x y) :
    ∃ l : List (Fin n), (h :: l).Nodup ∧ (h :: l).toFinset = Y ∧
      (h :: (l ++ [h])).IsChain H.Adj := by
  obtain ⟨l, hn, hs, ⟨hc, hl⟩, hmax⟩ := longest Y
    (fun l => Cycle.Chain H.Adj l ∧ 2 * b ≤ l.length) (large_cycle hb hh hdeg)
  have hfull : l.toFinset = Y := by
    refine Subset.antisymm hs ?_
    intro v hv
    by_contra hv'
    have hsize : 2 * b ≤ l.toFinset.card := by rw [List.toFinset_card_of_nodup hn]; exact hl
    obtain ⟨A, ha, hA, paths⟩ :=
      attachments hsize (mem_sdiff.mpr ⟨hv, hv'⟩) (hdeg v hv) hcut
    obtain ⟨x, hx, y, hy, hxl, hyl, he⟩ := successor_edge hn ha hA hcut
    obtain ⟨q, hq, hqn, hqs, hne⟩ := paths x hx y hy
    obtain ⟨k, hkn, hks, hkc, hlt⟩ := extend_cycle hn hs hc hxl hyl he hq hqn hqs hne
    exact hlt.not_ge (hmax k hkn hks ⟨hkc, hl.trans hlt.le⟩)
  have hm : h ∈ l := List.mem_toFinset.mp (hfull.symm ▸ hh)
  obtain ⟨m, hr⟩ := rotate_to hm
  refine ⟨m, hr.perm.nodup hn, (rotation_support hr).symm.trans hfull, ?_⟩
  rw [← Cycle.chain_coe_cons, ← Cycle.coe_eq_coe.mpr hr]
  exact hc

#print axioms hamiltonian

end EdgeLoss
