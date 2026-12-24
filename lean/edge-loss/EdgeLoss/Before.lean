module

public import EdgeLoss.Gadget
public import EdgeLoss.Terminal

@[expose] public section

/-!
# 問題13　辺を消す前に到達できる終局

第21巡「When one edge matters in fool's solitaire」第4節の構成。
`false` を頂点 a、`true` を頂点 b とする。道の内部頂点は `l` 個、
添字 `i` が原稿の t_(i+1) を表す。道の長さは偶数 `l+1`。
枝を空にする手順、幹の3手、道の手順、遠端の盤での手順を順に連結する。
-/

noncomputable section
namespace EdgeLoss.Gadget

open EdgeLoss.Path Finset Relation
open scoped Classical

variable {l m : ℕ} {Q : Type} [Fintype Q] {G : SimpleGraph Q} {c : Q}

/-- 道の処理が j 対まで進んだ状態。未処理の部分と、
既に一つ先の対から跳び込まれた偶数番目の点に駒がある。 -/
private def active (j i : ℕ) : Prop :=
  2 * j ≤ i ∨ (i % 2 = 1 ∧ i + 1 < 2 * j)

/-- `h` は駒のある側、`z` は d の占有、`r` は各側で空けた根の数。
葉は常に占有、遠端の盤の占有集合は `p`。 -/
private def position (l m : ℕ) (h : Bool) (z : Prop) (r : Bool → ℕ)
    (j : ℕ) (p : Finset Q) : Finset (Node l m Q) :=
  univ.filter fun
    | .inl (.inl none) => z
    | .inl (.inl (some b)) => b = h
    | .inl (.inr (.inl i)) => active j i.val
    | .inl (.inr (.inr x)) => x ∈ p
    | .inr ((b, i), none) => r b ≤ i.val
    | .inr (_, some _) => True

/-- 枝を両側とも k 本ずつ空けたところ。 -/
private def branches (l m : ℕ) (Q : Type) [Fintype Q] (k : ℕ) :=
  position l m false True (fun _ => k) 0 (univ : Finset Q)

private theorem start :
    branches l m Q 0 = univ.erase (sp (hub true)) := by
  ext v
  rcases v with ((_ | b) | (i | x)) | ⟨⟨b,i⟩, _ | f⟩ <;>
    simp [branches, position, active, sp, hub]

private theorem pair_moves {k : ℕ} (hk : k < m) :
    ReflTransGen (Jump (board l m G c true)) (branches l m Q k) (branches l m Q (k+1)) := by
  let middle := position l m true True (fun b => if b then k else k+1) 0 (univ : Finset Q)
  refine ReflTransGen.tail (b := middle) (.single ?_) ?_
  · refine ⟨root (false, ⟨k,hk⟩), sp (hub false), sp (hub true), Edge.toHub _ rfl,
      Edge.bridge false rfl, ?_, ?_, ?_, ?_⟩
    · simp [root, branches, position]
    · simp [sp, hub, branches, position]
    · simp [sp, hub, branches, position]
    · ext v
      rcases v with ((_ | b) | (i | x)) | ⟨⟨b,i⟩, _ | f⟩ <;>
        simp [middle, branches, position, sp, hub, root, Fin.ext_iff]
      cases b <;> simp
      omega
  · refine ⟨root (true, ⟨k,hk⟩), sp (hub true), sp (hub false), Edge.toHub _ rfl,
      Edge.bridge true rfl, ?_, ?_, ?_, ?_⟩
    · simp [root, middle, position]
    · simp [sp, hub, middle, position]
    · simp [sp, hub, middle, position]
    · ext v
      rcases v with ((_ | b) | (i | x)) | ⟨⟨b,i⟩, _ | f⟩ <;>
        simp [middle, branches, position, sp, hub, root, Fin.ext_iff]
      cases b <;> simp
      omega

private theorem roots_cleared (k : ℕ) (hk : k ≤ m) :
    ReflTransGen (Jump (board l m G c true))
      (univ.erase (sp (hub true))) (branches l m Q k) := by
  induction k with
  | zero => rw [start]
  | succ k ih => exact (ih (by omega)).trans (pair_moves hk)


/-- 根が全て空になってから道を処理する間、最後の跳躍でだけ c が空く。 -/
private def track (l m : ℕ) (c : Q) (j : ℕ) (h : Bool) (z : Prop) :=
  position l m h z (fun _ => m) j (univ.filter fun x => x ≠ c ∨ 2*j ≤ l)

private theorem from_d :
    Jump (board l m G c true) (branches l m Q m) (track l m c 0 true False) := by
  refine ⟨sp d, sp (hub false), sp (hub true), Edge.spine (.inr (.trunk false)),
    Edge.bridge false rfl, ?_, ?_, ?_, ?_⟩
  · simp [sp, d, branches, position]
  · simp [sp, hub, branches, position]
  · simp [sp, hub, branches, position]
  · ext v
    rcases v with ((_ | b) | (i | x)) | ⟨⟨b,i⟩, _ | f⟩ <;>
      simp [track, branches, position, sp, hub, d]

private theorem via_d :
    Jump (board l m G c true) (track l m c 1 true True) (track l m c 1 false False) := by
  refine ⟨sp (hub true), sp d, sp (hub false), Edge.spine (.inl (.trunk true)),
    Edge.spine (.inr (.trunk false)), ?_, ?_, ?_, ?_⟩
  · simp [sp, hub, track, position]
  · simp [sp, d, track, position]
  · simp [sp, hub, track, position]
  · ext v
    rcases v with ((_ | b) | (i | x)) | ⟨⟨b,i⟩, _ | f⟩ <;>
      simp [track, position, sp, hub, d]

/-- t_(2j+2) から t_(2j+1) を越えて t_(2j) へ。
最初は d に着き、最後は c から出る。長さ2なら同じ手で両方が起こる。 -/
private theorem track_move {j : ℕ} (hj : 2*j < l) (b : Bool) :
    Jump (board l m G c true)
      (track l m c j b False) (track l m c (j+1) b (j = 0)) := by
  let mid : Fin l := ⟨2*j,hj⟩
  let src : V l Q := if h : 2*j + 1 < l then path ⟨2*j+1,h⟩ else core c
  let dst : V l Q := if j = 0 then d else path ⟨2*j-1,by omega⟩
  refine ⟨sp src, sp (path mid), sp dst, Edge.spine (.inr ?_), Edge.spine (.inr ?_),
    ?_, ?_, ?_, ?_⟩
  · unfold src
    split
    · exact .along _ _ rfl
    · exact .last mid (by unfold mid; simp; omega)
  · unfold dst
    split
    · exact .first mid (by unfold mid; simp; omega)
    · exact .along _ mid (by unfold mid; simp; omega)
  · unfold src
    split <;> simp [track, position, sp, path, core, active]
    omega
  · simp [track, position, sp, path, mid, active]
  · unfold dst
    split <;> simp [track, position, sp, path, d, active]
    omega
  · ext v
    rcases v with ((_ | h) | (i | x)) | ⟨⟨h,i⟩, _ | f⟩ <;>
      by_cases ht : j = 0 <;> by_cases he : 2*j + 1 < l <;>
      simp only [src, dst, dite_true, dite_false, he] <;>
      simp [track, position, sp, path, d, core, mid, active, ht, Fin.ext_iff] <;>
      first | omega | grind


private theorem track_play {j : ℕ} (hj : 1 ≤ j) (hend : 2*j ≤ l + 1) :
    ReflTransGen (Jump (board l m G c true))
      (branches l m Q m) (track l m c j false False) := by
  induction j, hj using Nat.le_induction with
  | base =>
    have jump := track_move (G := G) (c := c) (m := m) (j := 0) (l := l) (by omega) true
    rw [eq_self] at jump
    exact ((ReflTransGen.single from_d).tail jump).tail via_d
  | succ j hj ih =>
    have jump := track_move (G := G) (c := c) (m := m) (j := j) (l := l) (by omega) false
    rw [eq_false (by omega : ¬ j = 0)] at jump
    exact (ih (by omega)).tail jump

/-- 道の処理後は遠端の盤だけを動かす。 -/
private def extend (l m : ℕ) (p : Finset Q) :=
  position l m false False (fun _ => m) ((l+1)/2) p

private theorem track_end (hl : Odd l) :
    track l m c ((l+1)/2) false False = extend l m (univ.erase c) := by
  rw [Nat.odd_iff] at hl
  have h : ¬ 2 * ((l+1)/2) ≤ l := by omega
  have he : (univ.filter fun x => x ≠ c ∨ 2 * ((l+1)/2) ≤ l) = univ.erase c := by
    ext x
    simp [h]
  unfold track extend
  rw [he]

private theorem lift_jump {p q : Finset Q} (hj : Jump G p q) :
    Jump (board l m G c true) (extend l m p) (extend l m q) := by
  obtain ⟨x,y,z,hxy,hyz,hx,hy,hz,rfl⟩ := hj
  refine ⟨sp (core x), sp (core y), sp (core z), Edge.spine (.inl (.inside hxy)),
    Edge.spine (.inl (.inside hyz)), ?_, ?_, ?_, ?_⟩
  · simp [sp, core, extend, position, hx]
  · simp [sp, core, extend, position, hy]
  · simp [sp, core, extend, position, hz]
  · ext v
    rcases v with ((_ | b) | (i | x)) | ⟨⟨b,i⟩, _ | f⟩ <;>
      simp [sp, core, extend, position]


private theorem link_empty {p : Finset Q} (hl : Odd l) (hi : G.IsIndepSet (p : Set Q))
    {v w : V l Q} (e : Link G c v w)
    (hv : sp v ∈ extend l m p) (hw : sp w ∈ extend l m p) : False := by
  rw [Nat.odd_iff] at hl
  cases e with
  | inside h =>
    simp [extend, sp, core, position] at hv hw
    exact hi hv hw h.ne h
  | trunk => simp [extend, sp, d, position] at hw
  | first => simp [extend, sp, d, position] at hv
  | along =>
    simp [extend, sp, path, position] at hv hw
    unfold active at hv hw
    omega
  | last =>
    simp [extend, sp, path, position] at hv
    unfold active at hv
    omega

/-- 最後の内部頂点 t_l は空。遠端の盤で終局が独立なら盤全体でも独立。 -/
private theorem extend_independent {p : Finset Q} (hl : Odd l)
    (hi : G.IsIndepSet (p : Set Q)) :
    (board l m G c true).IsIndepSet (extend l m p : Set (Node l m Q)) := by
  intro x hx y hy _ h
  change x ∈ extend l m p at hx
  change y ∈ extend l m p at hy
  change Edge G c true x y at h
  cases h with
  | spine a =>
    rcases a with a | a
    · exact link_empty hl hi a hx hy
    · exact link_empty hl hi a hy hx
  | bridge b _ => cases b <;> simp [extend, position, sp, hub] at hx hy
  | _ =>
    simp [extend, position, root] at hx hy
    omega

/-- 添字が奇数の内部頂点が少なくとも `l/2` 個。 -/
private theorem active_count (hl : Odd l) :
    l / 2 ≤ (univ.filter (fun i : Fin l => active ((l+1)/2) i.val)).card := by
  rw [Nat.odd_iff] at hl
  let f (i : Fin (l / 2)) : Fin l := ⟨2*i.val+1, by omega⟩
  have h : Set.MapsTo f ↑(univ : Finset (Fin (l / 2))) ↑(univ.filter (fun i : Fin l => active ((l+1)/2) i.val)) := by
    intro i _
    change f i ∈ (univ.filter _)
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    unfold active f
    simp
    omega
  have hinj : Function.Injective f := by
    intro i j he
    simp [f, Fin.ext_iff] at he
    exact Fin.ext (by omega)
  simpa using card_le_card_of_injOn f h hinj.injOn

private theorem extend_count (p : Finset Q) (m : ℕ) (hl : Odd l) :
    4*m + (l+1)/2 + p.card ≤ (extend l m p).card := by
  unfold extend position
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_option, Fintype.sum_bool, Fintype.sum_prod_type]
  simp only [Fintype.sum_option, Fintype.sum_bool]
  have hroot (i : Fin m) : ¬ m ≤ i.val := by omega
  simp [Index, hroot]
  have h := active_count hl
  have hp : (∑ x : Q, @ite ℕ (x ∈ p) (Classical.propDecidable _) 1 0) = p.card := by
    rw [← @card_filter Q (fun x => x ∈ p) (fun _ => Classical.propDecidable _) univ]
    simp
  rw [hp]
  omega


/-- 遠端で c を最初の穴とする手順が独立集合 p に到達すれば、
手前の盤と道で `4*m + (l+1)/2` 個の駒をさらに残せる。 -/
theorem before {p : Finset Q} (hl : Odd l)
    (hplay : ReflTransGen (Jump G) (univ.erase c) p) (hi : G.IsIndepSet (p : Set Q)) :
    4*m + (l+1)/2 + p.card ≤ F (board l m G c true) := by
  have hr := roots_cleared (G := G) (c := c) (l := l) m le_rfl
  have odd := Nat.odd_iff.mp hl
  have ht := track_play (G := G) (c := c) (l := l) (m := m)
    (j := (l+1)/2) (by omega) (by omega)
  rw [track_end hl] at ht
  have hp : ReflTransGen (Jump (board l m G c true))
      (extend l m (univ.erase c)) (extend l m p) := by
    clear hi
    induction hplay with
    | refl => exact .refl
    | tail _ hj ih => exact ih.tail (lift_jump hj)
  refine (extend_count p m hl).trans (le_F
    ⟨⟨sp (hub true), ?_⟩, no_jump (extend_independent hl hi)⟩)
  convert (hr.trans ht).trans hp using 1
  congr 1
  exact Subsingleton.elim _ _

/-- 連結な遠端の盤が独立数を達成するとき、接続点を選んだ構成の下界。 -/
theorem before_optimal (m : ℕ) (hl : Odd l) (hc : G.Connected) (hG : F G = G.indepNum) :
    ∃ c, 4*m + (l+1)/2 + G.indepNum ≤ F (board l m G c true) := by
  obtain ⟨v⟩ := hc.nonempty
  have hs : G.IsIndepSet (({v} : Finset Q) : Set Q) := by
    intro a ha b hb h
    simp at ha hb
    exact (h (ha.trans hb.symm)).elim
  have hpos := hs.card_le_indepNum
  rw [card_singleton] at hpos
  have hn : (univ.filter (Finish G)).Nonempty := by
    by_contra h
    rw [F, not_nonempty_iff_eq_empty.mp h, sup_empty, Nat.bot_eq_zero] at hG
    omega
  obtain ⟨p,hp,hcard⟩ := exists_mem_eq_sup _ hn Finset.card
  have hf := (mem_filter.mp hp).2
  obtain ⟨c,hplay⟩ := hf.1
  rw [← hG, F, hcard]
  exact ⟨c, before hl hplay (finish_independent hc hf)⟩

#print axioms EdgeLoss.Gadget.before
#print axioms EdgeLoss.Gadget.before_optimal

end EdgeLoss.Gadget
end
