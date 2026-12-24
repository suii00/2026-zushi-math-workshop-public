module

public import EdgeLoss.SharpOdd

@[expose] public section

/-!
# 問題13　道から遠端の盤への辺を自由に選ぶ

道の最後の内部頂点を、遠端の盤の最適な終局で空いている点に結ぶ。
そのうち一つの接続点を保てば、他の辺を任意に選んでも辺削除による
損失の下界が変わらない。削除前は同じ手順と同じ終局が有効である。
削除後には新しい跳躍もあるが、複数の接続辺を同時に使う跳躍では
始点と着地点がともに遠端にあるので、重みは増えない。
-/

noncomputable section
namespace EdgeLoss

open SimpleGraph Finset Relation Gadget EdgeLoss.Path
open scoped Classical goldenRatio

namespace Gadget

variable {l m : ℕ} {Q : Type} {G : SimpleGraph Q} {A : Set Q}
  {c : Q} {keep : Bool} {p q : Finset (Node l m Q)}

/-- For a nonempty attachment set, the union of the single-attachment
graphs. For the empty set use the empty graph. -/
def extended (l m : ℕ) (G : SimpleGraph Q) (A : Set Q) (keep : Bool) :
    SimpleGraph (Node l m Q) where
  Adj x y := ∃ c ∈ A, Edge G c keep x y
  symm := ⟨by rintro _ _ ⟨c,hc,h⟩; exact ⟨c,hc,h.symm⟩⟩
  loopless := ⟨by rintro _ ⟨_,_,h⟩; exact h.ne rfl⟩

theorem board_le_extended (hc : c ∈ A) :
    board l m G c keep ≤ extended l m G A keep :=
  fun _ _ h => ⟨c,hc,h⟩

theorem extended_core {x y : Q} (hA : A.Nonempty) :
    (extended l m G A true).Adj (sp (core x)) (sp (core y)) ↔ G.Adj x y := by
  constructor
  · rintro ⟨c,_,h⟩
    exact (core_adj (c := c) (l := l) (m := m)).mp h
  · obtain ⟨c,hc⟩ := hA
    intro h
    exact ⟨c,hc,.spine (.inl (.inside h))⟩

theorem extended_last {i : Fin l} {x : Q} (hi : i.val + 1 = l) :
    (extended l m G A true).Adj (sp (path i)) (sp (core x)) ↔ x ∈ A := by
  constructor
  · rintro ⟨c,hc,h⟩
    cases h with
    | spine h =>
      rcases h with h | h <;> cases h
      exact hc
  · intro hx
    exact ⟨x,hx,.spine (.inl (.last i hi))⟩

theorem extended_connected (hl : 0 < l) (hc : G.Connected) (hA : A.Nonempty) :
    (extended l m G A keep).Connected := by
  obtain ⟨c,hcA⟩ := hA
  exact (board_connected hl hc).mono (board_le_extended hcA)

theorem extended_delete :
    (extended l m G A true).deleteEdges {bridge} = extended l m G A false := by
  ext x y
  rw [deleteEdges_adj]
  constructor
  · rintro ⟨⟨c,hc,h⟩,ne⟩
    have e : ((board l m G c true).deleteEdges {bridge}).Adj x y :=
      deleteEdges_adj.mpr ⟨h,ne⟩
    rw [delete_bridge] at e
    exact ⟨c,hc,e⟩
  · rintro ⟨c,hc,h⟩
    have e : (board l m G c false).Adj x y := h
    rw [← delete_bridge,deleteEdges_adj] at e
    exact ⟨⟨c,hc,e.1⟩,e.2⟩

private theorem change_port {x y : Node l m Q} {a b : Q}
    (h : Edge G a false x y) (hne : ¬ Edge G b false x y) :
    (∃ i, x = sp (path i) ∧ y = sp (core a)) ∨
    (∃ i, x = sp (core a) ∧ y = sp (path i)) := by
  cases h with
  | toHub i e => exact (hne (.toHub i e)).elim
  | fromHub i e => exact (hne (.fromHub i e)).elim
  | toLeaf i f => exact (hne (.toLeaf i f)).elim
  | fromLeaf i f => exact (hne (.fromLeaf i f)).elim
  | bridge _ e => contradiction
  | spine h =>
    rcases h with h | h
    · cases h with
      | trunk u => exact (hne (.spine (.inl (.trunk u)))).elim
      | first i e => exact (hne (.spine (.inl (.first i e)))).elim
      | along i j e => exact (hne (.spine (.inl (.along i j e)))).elim
      | inside e => exact (hne (.spine (.inl (.inside e)))).elim
      | last i _ => exact .inl ⟨i,rfl,rfl⟩
    · cases h with
      | trunk u => exact (hne (.spine (.inr (.trunk u)))).elim
      | first i e => exact (hne (.spine (.inr (.first i e)))).elim
      | along i j e => exact (hne (.spine (.inr (.along i j e)))).elim
      | inside e => exact (hne (.spine (.inr (.inside e)))).elim
      | last i _ => exact .inr ⟨i,rfl,rfl⟩

/-- The only extra kind of jump uses two different attachments in the
same move. Its outer pegs have equal weight. -/
private theorem classify {x y z : Node l m Q}
    (h : (extended l m G A false).Adj x y) (g : (extended l m G A false).Adj y z) :
    (∃ a ∈ A, Edge G a false x y ∧ Edge G a false y z) ∨
    (∃ (a b : Q) (i : Fin l), x = sp (core a) ∧ y = sp (path i) ∧ z = sp (core b)) := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,f⟩ := g
  by_cases h₁ : Edge G b false x y
  · exact .inl ⟨b,hb,h₁,f⟩
  by_cases h₂ : Edge G a false y z
  · exact .inl ⟨a,ha,e,h₂⟩
  right
  have hne : a ≠ b := by rintro rfl; contradiction
  rcases change_port e h₁ with ⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩ <;>
    rcases change_port f h₂ with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · simp [sp,core,path] at hj
  · simp [sp,core,hne] at hj
  · exact ⟨a,b,i,rfl,rfl,rfl⟩
  · simp [sp,core,path] at hj

variable [Fintype Q]

private theorem projected_step (h : Jump (extended l m G A false) p q) :
    Progress (project p) (project q) ∧
    (OneHole (project p) → 0 < score (project p).2 →
      potential (project q) + 2 ≤ potential (project p)) := by
  obtain ⟨x,y,z,e,f,hx,hy,hz,hq⟩ := h
  rcases classify e f with ⟨a,_,ha,ha'⟩ | ⟨a,b,i,rfl,rfl,rfl⟩
  · have hj := project_jump (G := G) (c := a) (p := p) (q := q)
      ⟨x,y,z,ha,ha',hx,hy,hz,hq⟩
    exact ⟨move_progress hj,fun h₀ hs => first_drop h₀ hs hj⟩
  constructor
  · let s := (p.erase (sp (core a))).erase (sp (path i))
    have hxy := e.ne
    have hp : p = insert (sp (core a)) (insert (sp (path i)) s) := by
      rw [show insert (sp (path i)) s = p.erase (sp (core a)) from
        insert_erase (mem_erase.mpr ⟨hxy.symm,hy⟩), insert_erase hx]
    have hq' : q = insert (sp (core b)) s := by ext; simp [hq,s]
    have hn : core a ∉ insert (path i) (project s).1 := by
      simp [project,s,sp,core,path]
    have hi : path i ∉ (project s).1 := by simp [project,s]
    have hb : core b ∉ (project s).1 := by simp [project,s,hz]
    rw [hp,hq']
    constructor
    · simp only [project_sp,potential,sum_insert hn,sum_insert hi,sum_insert hb,weight_core,weight_path]
      linarith [pow_pos inv_pos_phi i.val]
    intro h
    left
    simpa [project_sp,IntactGadget,path,core] using h
  · intro h₀ hs
    have := score_le_holes (project p).2
    unfold OneHole at h₀
    have hall : (project p).1 = univ :=
      univ_subset_iff.mp (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
    have hb : core b ∈ (project p).1 := hall ▸ mem_univ _
    exact (hz (mem_filter.mp hb).2).elim

private theorem projected_play (h : ReflTransGen (Jump (extended l m G A false)) p q) :
    Progress (project p) (project q) := by
  induction h with
  | refl => exact ⟨le_rfl,Or.inl⟩
  | tail _ step ih => exact ih.trans (projected_step step).1

theorem after_extended {k : ℕ}
    (hm : 3*k+2 ≤ 2*m) (hl : Even l) (hp : 2 ≤ l) (hc : G.Connected)
    (hln : Fintype.card Q * (φ⁻¹)^l + φ + 3*k ≤ (2:ℝ)*m) (hA : A.Nonempty) :
    F (extended l m G A false) + k ≤ 4*m + l/2 + 1 + G.indepNum := by
  have hk : k ≤ 4*m + l/2 + 1 + G.indepNum := by omega
  rw [← Nat.le_sub_iff_add_le hk]
  apply F_le
  intro p h
  have hind := finish_independent (extended_connected (by omega) hc hA) h
  obtain ⟨c,hcA⟩ := hA
  have hi : (board l m G c false).IsIndepSet ↑p :=
    fun _ hx _ hy ne he => hind hx hy ne (board_le_extended hcA he)
  have finish := project_independent hi
  obtain ⟨x,hj⟩ := h.1
  have play : ReflTransGen (Jump (extended l m G A false)) (univ.erase x) p := by
    convert hj using 1
    ext
    simp
  rw [Nat.le_sub_iff_add_le hk, ← project_pegs]
  apply terminal_from_upper hl hln finish
  apply played_bound_from (project_start x) finish (projected_play play)
  intro hs
  rcases play.cases_head with eq | ⟨U,hjump,hrest⟩
  · exact Or.inl (congrArg project eq)
  exact Or.inr ((add_le_add_left (projected_play hrest).1 2).trans
    ((projected_step hjump).2 (project_start x) hs))

omit [Fintype Q] in
private theorem play_mono (hc : c ∈ A)
    (h : ReflTransGen (Jump (board l m G c keep)) p q) :
    ReflTransGen (Jump (extended l m G A keep)) p q := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨x,y,z,e,f,h⟩ := step
    exact ih.tail ⟨x,y,z,board_le_extended hc e,board_le_extended hc f,h⟩

/-- The extra attachments do not affect the independent set attained
when the hub edge is retained, provided all attachments miss it. -/
theorem before_extended {I : Finset Q} {x : Q} (hl : Even l) (hp : 2 ≤ l)
    (hx : G.Adj x c) (hplay : ReflTransGen (Jump G) ((univ.erase x).erase c) I)
    (hi : G.IsIndepSet (I : Set Q)) (hc : c ∈ A) (he : ∀ x ∈ I, x ∉ A) :
    4*m + l/2 + 1 + I.card ≤ F (extended l m G A true) := by
  have hind : (extended l m G A true).IsIndepSet ↑(oddPos l m I) := by
    rintro u hu v hv hne ⟨b,hb,h⟩
    have h₀ : b ∉ I := fun h' => he b h' hb
    exact oddPos_independent hl hi h₀ hu hv hne h
  refine (oddPos_count I m hl).trans (le_F ⟨⟨sp (hub true),?_⟩,no_jump hind⟩)
  convert play_mono hc (before_odd_play (m := m) hl hp hx hplay) using 1
  congr 1
  exact Subsingleton.elim _ _

end Gadget

/-- The distinguished point c and the independent set I are chosen once
for G. Every subset of the remaining vertices may also be attached. -/
theorem free_loss {Q : Type} [Fintype Q] {G : SimpleGraph Q} {k m l : ℕ}
    (_hk : 0 < k) (hm : 3*k+2 ≤ 2*m) (hl : Even l) (hp : 2 ≤ l)
    (hln : Fintype.card Q * (φ⁻¹)^l + φ + 3*k ≤ (2:ℝ)*m)
    (hc : G.Connected) (hG : F G = G.indepNum)
    (h₀ : ∀ y : Q, ¬ G.IsIndepSet (↑(univ.erase y) : Set Q)) :
    ∃ (c : Q) (I : Finset Q), I.card = G.indepNum ∧ G.IsIndepSet ↑I ∧ c ∉ I ∧
      ∀ A : Set Q, c ∈ A → (∀ x ∈ I, x ∉ A) → Loss k (extended l m G A true) := by
  obtain ⟨I,hf,hcard⟩ := core_finish hc hG
  obtain ⟨x,c,hx,he,hplay⟩ := two_holes hc hf h₀
  have hi := finish_independent hc hf
  refine ⟨c,I,hcard,hi,he,?_⟩
  intro A hca hd
  have hA : A.Nonempty := ⟨c,hca⟩
  have hb := before_extended (m := m) hl hp hx hplay hi hca hd
  rw [hcard] at hb
  refine ⟨extended_connected (by omega) hc hA,bridge,⟨c,hca,bridge_mem⟩,?_⟩
  rw [extended_delete]
  exact ⟨extended_connected (by omega) hc hA,(after_extended hm hl hp hc hln hA).trans hb⟩

#print axioms Gadget.extended_core
#print axioms Gadget.extended_last
#print axioms Gadget.before_extended
#print axioms Gadget.after_extended
#print axioms free_loss

end EdgeLoss
end
