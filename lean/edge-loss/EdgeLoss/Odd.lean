module

public import EdgeLoss.Construction

@[expose] public section

/-!
# 問題13　奇数長の道で余分な一駒を残す

内部頂点数 l は正の偶数。従来の手順で t_l が空き、遠端の盤はまだ満杯。
遠端での最適手順の最初の跳躍を、t_l に着地する手で置き換える。
このとき使う二駒は隣り合っているので、終局で一方は必ず空いている。
その一方を接続点に選ぶと、t_l に駒を残しても終局の独立性を保てる。
-/

noncomputable section
namespace EdgeLoss
open SimpleGraph Finset Relation Counting Gadget
open scoped Classical goldenRatio

namespace Gadget
open EdgeLoss.Path
variable {l m : ℕ} {Q : Type} [Fintype Q] {G : SimpleGraph Q} {c : Q}

def oddPos (l m : ℕ) (p : Finset Q) :=
  position l m false False (fun _ => m) (l/2+1) p

/-- t_l への跳躍により遠端に隣接する二つの空きをつくる。 -/
theorem bridge_jump {keep : Bool} (hl : Even l) (hp : 2 ≤ l)
    {x : Q} (hx : G.Adj x c) :
    Jump (board l m G c keep) (track l m c (l/2) false False)
      (oddPos l m ((univ.erase x).erase c)) := by
  rw [Nat.even_iff] at hl
  let t : Fin l := ⟨l-1, by omega⟩
  refine ⟨sp (core x), sp (core c), sp (path t), Edge.spine (.inl (.inside hx)),
    Edge.spine (.inr (.last t (by simp [t]; omega))), ?_, ?_, ?_, ?_⟩
  · simp [sp, core, track, position]; omega
  · simp [sp, core, track, position]; omega
  · simp [sp, path, t, track, position, active]; omega
  · ext v
    rcases v with ((_ | b) | (i | y)) | ⟨⟨b,i⟩, _ | f⟩ <;>
      simp [track, oddPos, position, sp, path, core, active, t, Fin.ext_iff,
        show 2*(l/2) ≤ l by omega]; omega

theorem lift_odd {keep : Bool} {p q : Finset Q} (hj : Jump G p q) :
    Jump (board l m G c keep) (oddPos l m p) (oddPos l m q) := by
  obtain ⟨x,y,z,hxy,hyz,hx,hy,hz,rfl⟩ := hj
  refine ⟨sp (core x), sp (core y), sp (core z), Edge.spine (.inl (.inside hxy)),
    Edge.spine (.inl (.inside hyz)), ?_, ?_, ?_, ?_⟩
  · simp [sp, core, oddPos, position, hx]
  · simp [sp, core, oddPos, position, hy]
  · simp [sp, core, oddPos, position, hz]
  · ext v
    rcases v with ((_ | b) | (i | x)) | ⟨⟨b,i⟩, _ | f⟩ <;>
      simp [sp, core, oddPos, position]


private theorem odd_link {p : Finset Q} (hl : Even l) (hi : G.IsIndepSet (p : Set Q)) (he : c ∉ p)
    {v w : V l Q} (e : Link G c v w)
    (hv : sp v ∈ oddPos l m p) (hw : sp w ∈ oddPos l m p) : False := by
  rw [Nat.even_iff] at hl
  cases e with
  | inside h =>
    simp [oddPos, sp, core, position] at hv hw
    exact hi hv hw h.ne h
  | trunk => simp [oddPos, sp, d, position] at hw
  | first => simp [oddPos, sp, d, position] at hv
  | along =>
    simp [oddPos, sp, path, position] at hv hw
    unfold active at hv hw
    omega
  | last =>
    simp [oddPos, sp, core, position, he] at hw

/-- 接続点 c は終局で空になるように選ぶ。 -/
theorem oddPos_independent {p : Finset Q} (hl : Even l)
    (hi : G.IsIndepSet (p : Set Q)) (he : c ∉ p) :
    (board l m G c true).IsIndepSet (oddPos l m p : Set (Node l m Q)) := by
  intro x hx y hy _ h
  change x ∈ oddPos l m p at hx
  change y ∈ oddPos l m p at hy
  change Edge G c true x y at h
  cases h with
  | spine a =>
    rcases a with a | a
    · exact odd_link hl hi he a hx hy
    · exact odd_link hl hi he a hy hx
  | bridge b _ => cases b <;> simp [oddPos, position, sp, hub] at hx hy
  | _ =>
    simp [oddPos, position, root] at hx hy
    omega

/-- 添字が奇数の内部頂点が少なくとも `l/2` 個。 -/
private theorem odd_active_count (hl : Even l) :
    l / 2 ≤ (univ.filter (fun i : Fin l => active (l/2+1) i.val)).card := by
  rw [Nat.even_iff] at hl
  let f (i : Fin (l / 2)) : Fin l := ⟨2*i.val+1, by omega⟩
  have h : Set.MapsTo f ↑(univ : Finset (Fin (l / 2))) ↑(univ.filter (fun i : Fin l => active (l/2+1) i.val)) := by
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

theorem oddPos_count (p : Finset Q) (m : ℕ) (hl : Even l) :
    4*m + l/2 + 1 + p.card ≤ (oddPos l m p).card := by
  unfold oddPos position
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_option, Fintype.sum_bool, Fintype.sum_prod_type]
  simp only [Fintype.sum_option, Fintype.sum_bool]
  have hroot (i : Fin m) : ¬ m ≤ i.val := by omega
  simp [Index, hroot]
  have h := odd_active_count hl
  have hp : (∑ x : Q, @ite ℕ (x ∈ p) (Classical.propDecidable _) 1 0) = p.card := by
    rw [← @card_filter Q (fun x => x ∈ p) (fun _ => Classical.propDecidable _) univ]
    simp
  rw [hp]
  omega


/-- 実現する盤面を明示する。接続点を増やすときにも同じ手順が使える。 -/
theorem before_odd_play {p : Finset Q} {x : Q} (hl : Even l) (hp : 2 ≤ l)
    (hx : G.Adj x c) (hplay : ReflTransGen (Jump G) ((univ.erase x).erase c) p) :
    ReflTransGen (Jump (board l m G c true)) (univ.erase (sp (hub true))) (oddPos l m p) := by
  have hr := roots_cleared (G := G) (c := c) (l := l) m le_rfl
  have ht := track_play (G := G) (c := c) (l := l) (m := m)
    (j := l/2) (by omega) (by omega)
  have hj := (hr.trans ht).tail (bridge_jump hl hp hx)
  have rest : ReflTransGen (Jump (board l m G c true))
      (oddPos l m ((univ.erase x).erase c)) (oddPos l m p) := by
    induction hplay with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (lift_odd h)
  exact hj.trans rest

/-- 遠端の二つの穴から始めて、道の偶数番目と幹に駒を残す。 -/
theorem before_odd {p : Finset Q} {x : Q} (hl : Even l) (hp : 2 ≤ l)
    (hx : G.Adj x c) (hplay : ReflTransGen (Jump G) ((univ.erase x).erase c) p)
    (hi : G.IsIndepSet (p : Set Q)) (he : c ∉ p) :
    4*m + l/2 + 1 + p.card ≤ F (board l m G c true) := by
  refine (oddPos_count p m hl).trans (le_F
    ⟨⟨sp (hub true), ?_⟩, no_jump (oddPos_independent hl hi he)⟩)
  convert before_odd_play (m := m) hl hp hx hplay using 1
  congr 1
  exact Subsingleton.elim _ _

/-- 最適な終局への最初の一手を取り除き、残った二つの穴を向き付ける。 -/
theorem two_holes {p : Finset Q} (hc : G.Connected) (hf : Finish G p)
    (h₀ : ∀ y : Q, ¬ G.IsIndepSet (↑(univ.erase y) : Set Q)) :
    ∃ x c, G.Adj x c ∧ c ∉ p ∧ ReflTransGen (Jump G) ((univ.erase x).erase c) p := by
  have hi := finish_independent hc hf
  obtain ⟨y,hplay⟩ := hf.1
  rcases hplay.cases_head with h|⟨q,hj,hr⟩
  · subst p; exact (h₀ y hi).elim
  obtain ⟨u,v,w,huv,_,hu,hv,hw,rfl⟩ := hj
  simp only [mem_erase, mem_univ, and_true, not_not] at hu hv hw
  subst w
  have eq : insert y (((univ.erase y).erase u).erase v) =
      (univ.erase u).erase v := by
    ext z
    simp
    grind
  rw [eq] at hr
  by_cases h : v ∈ p
  · refine ⟨v,u,huv.symm,fun hu' => hi hu' h huv.ne huv,?_⟩
    rw [erase_right_comm]
    exact hr
  exact ⟨u,v,huv,h,hr⟩

theorem core_finish (hc : G.Connected) (hG : F G = G.indepNum) :
    ∃ p, Finish G p ∧ p.card = G.indepNum := by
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
  obtain ⟨p,hm,hcard⟩ := exists_mem_eq_sup _ hn Finset.card
  exact ⟨p,(mem_filter.mp hm).2,hcard.symm.trans hG⟩

theorem before_odd_optimal (m : ℕ) (hl : Even l) (hp : 2 ≤ l)
    (hc : G.Connected) (hG : F G = G.indepNum)
    (h₀ : ∀ y : Q, ¬ G.IsIndepSet (↑(univ.erase y) : Set Q)) :
    ∃ c, 4*m + l/2 + 1 + G.indepNum ≤ F (board l m G c true) := by
  obtain ⟨p,hf,hcard⟩ := core_finish hc hG
  obtain ⟨x,c,hx,he,hplay⟩ := two_holes hc hf h₀
  rw [← hcard]
  exact ⟨c, before_odd hl hp hx hplay (finish_independent hc hf) he⟩
end Gadget

private theorem split_indep {N : ℕ} (q : Core N) {I : Finset (Fin N)}
    (hi : q.val.IsIndepSet ↑I) (hs : 2*(N/50000) ≤ I.card) : False := by
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (show N/50000 ≤ I.card by omega)
  have := card_sdiff_add_card_eq_card hA
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (show N/50000 ≤ (I \ A).card by omega)
  refine q.property.1 ⟨A,B,ha,hb,disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (hB hy)).2 hx),?_⟩
  intro x hx y hy h
  exact hi (hA hx) (mem_sdiff.mp (hB hy)).1 h.ne h

/-- この核では、どの頂点を空けても、残り全部が独立にはならない。 -/
theorem core_first {N : ℕ} (hN : 3 ≤ N) (q : Core N) (y : Fin N) :
    ¬ q.val.IsIndepSet (↑(univ.erase y) : Set (Fin N)) := by
  intro hi
  refine split_indep q hi ?_
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

#print axioms Gadget.two_holes
#print axioms Gadget.before_odd_optimal

end EdgeLoss
end
