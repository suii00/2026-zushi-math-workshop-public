module

public import EdgeLoss.Game

@[expose] public section

/-!
# Recovering the number of isolated pegs

A peg and a hole on an edge outside the neighbourhood of the protected
pegs can be turned into one more isolated peg. Keep jumping back and
forth into the previous hole until the peg has no occupied neighbour.
-/

namespace EdgeLoss.Isolated
open SimpleGraph Finset Relation
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {p q I : Finset V}

def Safe (G : SimpleGraph V) (p I : Finset V) : Prop :=
  I ⊆ p ∧ ∀ i ∈ I, ∀ v ∈ p, ¬ G.Adj i v

private lemma decrease (move : Jump G p q) : q.card < p.card := by
  obtain ⟨a,b,c,e,_,ha,hb,hc,rfl⟩ := move
  have := card_erase_add_one (mem_erase.mpr ⟨e.ne.symm,hb⟩ : b ∈ p.erase a)
  rw [card_insert_of_notMem (by simp [hc])]
  exact this.symm ▸ card_erase_lt_of_mem ha

private lemma keep (hi : Safe G p I) {a b c : V} (ab : G.Adj a b)
    (ha : a ∈ p) (hb : b ∈ p) (free : ∀ i ∈ I, ¬ G.Adj i c) :
    Safe G (insert c ((p.erase a).erase b)) I := by
  constructor
  · intro i h
    exact mem_insert_of_mem (mem_erase.mpr
      ⟨fun e => hi.2 i h a ha (e.symm ▸ ab.symm),
        mem_erase.mpr ⟨fun e => hi.2 i h b hb (e.symm ▸ ab), hi.1 h⟩⟩)
  intro i h v hv
  rcases mem_insert.mp hv with rfl | he
  · exact free i h
  exact hi.2 i h _ (mem_erase.mp (mem_erase.mp he).2).2

/-- One extra peg is guaranteed even when the marked peg is not isolated. -/
theorem recover (hi : Safe G p I) {b a : V} (edge : G.Adj b a)
    (hb : b ∈ p) (bi : b ∉ I) (ha : a ∉ p) (clear : ∀ i ∈ I, ¬ G.Adj i a) :
    ∃ r J, ReflTransGen (Jump G) p r ∧ r.card ≤ p.card ∧ Safe G r J ∧
      J.card = I.card + 1 := by
  induction he : p.card using Nat.strong_induction_on generalizing p a b with
  | ind k ih =>
    by_cases h : ∃ t ∈ p, G.Adj t b
    · obtain ⟨t,ht,tb⟩ := h
      let u := insert a ((p.erase t).erase b)
      have step : Jump G p u := ⟨t,b,a,tb,edge,ht,hb,ha,rfl⟩
      have lt := decrease step
      have ai : a ∉ I := fun hh => ha (hi.1 hh)
      obtain ⟨r,J,path,le,safe,sz⟩ := ih _ (show u.card < k by omega)
        (keep hi tb ht hb clear) edge.symm (mem_insert_self _ _) ai
        (by simp [edge.ne]) (fun i hx => hi.2 i hx b hb) rfl
      exact ⟨r,J,path.head step,by omega,safe,sz⟩
    refine ⟨p,insert b I,.refl,he.le,⟨insert_subset hb hi.1,?_⟩,card_insert_of_notMem bi⟩
    intro i hi' t ht
    rcases mem_insert.mp hi' with rfl | h'
    · exact fun e => h ⟨t,ht,e.symm⟩
    exact hi.2 i h' t ht

/-- The graph may be disconnected and the initial position arbitrary. -/
theorem finish (hi : Safe G p I) :
    ∃ r, ReflTransGen (Jump G) p r ∧ (¬ ∃ q, Jump G r q) ∧ I.card ≤ r.card := by
  induction he : p.card using Nat.strong_induction_on generalizing p I with
  | ind k ih =>
    by_cases go : ∃ q, Jump G p q
    · obtain ⟨q,step⟩ := go
      have lt := decrease step
      have moving := step
      obtain ⟨a,b,c,ab,bc,ha,hb,hc,eq⟩ := moving
      by_cases hit : ∃ i ∈ I, G.Adj i c
      · obtain ⟨i,im,ic⟩ := hit
        have ia : i ≠ a := fun e => hi.2 i im b hb (e.symm ▸ ab)
        have ib : i ≠ b := fun e => hi.2 i im a ha (e.symm ▸ ab.symm)
        have bi : b ∉ I := fun h => hi.2 b h a ha ab.symm
        let u := (p.erase a).erase i
        have back : Jump G q u := by
          rw [eq]
          refine ⟨i,c,b,ic,bc.symm,by simp [ia,ib,hi.1 im],mem_insert_self _ _,
            by simp [bc.ne],?_⟩
          ext v
          simp only [u,mem_insert,mem_erase]
          grind
        have su : Safe G u (I.erase i) := by
          constructor
          · intro x hx
            obtain ⟨ne,mem⟩ := mem_erase.mp hx
            exact mem_erase.mpr ⟨ne,mem_erase.mpr
              ⟨fun e => hi.2 x mem b hb (e.symm ▸ ab), hi.1 mem⟩⟩
          · intro x hx y hy
            exact hi.2 x (mem_erase.mp hx).2 y (mem_erase.mp (mem_erase.mp hy).2).2
        obtain ⟨r,J,path,le,safe,sz⟩ := recover su ab.symm
          (by simp [u,hb,ab.ne.symm,ib.symm]) (by simp [bi]) (by simp [u])
          (fun x hx => hi.2 x (mem_erase.mp hx).2 a ha)
        have := decrease back
        obtain ⟨s,rest,stop,count⟩ := ih _ (show r.card < k by omega) safe rfl
        have := card_erase_add_one im
        exact ⟨s,((path.head back).head step).trans rest,stop,by omega⟩
      have sq : Safe G q I := eq.symm ▸ keep hi ab ha hb (fun x hx e => hit ⟨x,hx,e⟩)
      obtain ⟨r,path,stop,count⟩ := ih _ (show q.card < k by omega) sq rfl
      exact ⟨r,path.head step,stop,count⟩
    exact ⟨p,.refl,go,card_le_card hi.1⟩

end EdgeLoss.Isolated
