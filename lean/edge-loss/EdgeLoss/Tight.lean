module

public import EdgeLoss.Cap
public import EdgeLoss.Triple
public import EdgeLoss.Continue

@[expose] public section

/-!
# Exact loss on the distinguished edge

When each side has 3p roots, starting with the hole at d saves one
leaf. The weight bound is attained whenever the arm is long enough.
-/

noncomputable section
namespace EdgeLoss.Gadget
open EdgeLoss.Path SimpleGraph Finset Relation
open scoped Classical goldenRatio

variable {l p : ℕ} {Q : Type} [Fintype Q] {G : SimpleGraph Q} {A : Set Q}

theorem after_recovery (p : ℕ) {I : Finset Q} {x c : Q} (hl : Even l) (hp : 2 ≤ l)
    (hx : G.Adj x c) (hplay : ReflTransGen (Jump G) ((univ.erase x).erase c) I)
    (hi : G.IsIndepSet (I : Set Q)) (hca : c ∈ A) (he : ∀ x ∈ I, x ∉ A) :
    4*(3*p) + l/2 + 1 + I.card ≤ F (extended l (3*p) G A false) + 2*p := by
  obtain ⟨S,hs,hf,first⟩ := triple_play p l G c
  have rest := continue_odd hl hp hx hplay hf
  have hsub : S ⊆ oddPos l (3*p) I := by
    intro v hv
    obtain ⟨i,f,rfl⟩ := hf v hv
    simp [oddPos,position,leaf]
  have hj : (extended l (3*p) G A false).IsIndepSet ↑(oddPos l (3*p) I \ S) := by
    intro u hu v hv hne h
    rw [← extended_delete] at h
    obtain ⟨b,hb,hb'⟩ := (deleteEdges_adj.mp h).1
    have hn : b ∉ I := fun h' => he b h' hb
    exact oddPos_independent hl hi hn (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 hne hb'
  have hw : Finish (extended l (3*p) G A false) (oddPos l (3*p) I \ S) := by
    refine ⟨⟨sp (hub true),?_⟩,no_jump hj⟩
    convert play_mono hca (first.trans rest) using 1
    congr 1
    exact Subsingleton.elim _ _
  have h := le_F hw
  rw [card_sdiff_of_subset hsub] at h
  have := oddPos_count I (3*p) hl
  omega

theorem after_rescue (ht : 0 < p) {I : Finset Q} {x c : Q} (hl : Even l) (hp : 2 ≤ l)
    (hx : G.Adj x c) (hplay : ReflTransGen (Jump G) ((univ.erase x).erase c) I)
    (hi : G.IsIndepSet (I : Set Q)) (hca : c ∈ A) (he : ∀ x ∈ I, x ∉ A) :
    12*p + l/2 + 2 + I.card ≤ F (extended l (3*p) G A false) + 2*p := by
  obtain ⟨S,hs,hf,first⟩ := rescue_play p l G c ht
  have rest := continue_rescue hl hp hx hplay hf
  let T := insert (sp (hub false)) S
  let P := oddPos l (3*p) I
  have hsub : T ⊆ P := by
    refine insert_subset (by simp [P,oddPos,position,sp,hub]) ?_
    intro v hv
    obtain ⟨i,f,rfl⟩ := hf v hv
    simp [P,oddPos,position,leaf]
  have nd : sp d ∉ P \ T := by simp [P,oddPos,position,sp,d]
  have nh : sp (hub false) ∉ S := by
    intro h
    obtain ⟨_,_,e⟩ := hf _ h
    cases e
  have safe {y} (hy : y ∈ P \ T) : ¬ (extended l (3*p) G A false).Adj (sp d) y := by
    rintro ⟨b,_,e⟩
    cases e with
    | fromHub _ h => cases h
    | spine h =>
      rcases h with h | h <;> cases h
      · rename_i i hi0
        have h : active (l/2+1) i.val := (mem_filter.mp (mem_sdiff.mp hy).1).2
        unfold active at h
        omega
      · rename_i u
        cases u <;> simp [P,T,oddPos,position,sp,hub] at hy
  have hj : (extended l (3*p) G A false).IsIndepSet ↑(hold S P) := by
    intro u hu v hv hne h
    rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
    · exact hne rfl
    · exact safe hv h
    · exact safe hu h.symm
    rw [← extended_delete] at h
    obtain ⟨b,hb,hb'⟩ := (deleteEdges_adj.mp h).1
    have hn : b ∉ I := fun h' => he b h' hb
    exact oddPos_independent hl hi hn (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 hne hb'
  have hw : Finish (extended l (3*p) G A false) (hold S P) := by
    refine ⟨⟨sp d,?_⟩,no_jump hj⟩
    convert play_mono hca (first.trans rest) using 1
    congr 1
    exact Subsingleton.elim _ _
  have h := le_F hw
  change (insert (sp d) (P \ T)).card ≤ _ at h
  rw [card_insert_of_notMem nd,card_sdiff_of_subset hsub] at h
  have count : T.card = S.card + 1 := card_insert_of_notMem nh
  have hb : 4*(3*p) + l/2 + 1 + I.card ≤ P.card := oddPos_count I (3*p) hl
  omega

/-- The difference on this edge, not the largest drop over all edges. -/
def hubLoss (l m : ℕ) (G : SimpleGraph Q) (A : Set Q) : ℕ :=
  F (extended l m G A true) - F ((extended l m G A true).deleteEdges {bridge})

theorem tight_hub (ht : 0 < p) (hl : Even l) (hp : 2 ≤ l)
    (hc : G.Connected) (hG : F G = G.indepNum)
    (h₀ : ∀ y : Q, ¬ G.IsIndepSet (↑(univ.erase y) : Set Q)) :
    ∃ (c : Q) (I : Finset Q), I.card = G.indepNum ∧ G.IsIndepSet ↑I ∧ c ∉ I ∧
      ∀ A : Set Q, c ∈ A → (∀ x ∈ I, x ∉ A) →
        F (extended l (3*p) G A true) = 12*p + l/2 + 1 + G.indepNum ∧
        hubLoss l (3*p) G A ≤ 2*p-1 ∧
        9 * hubLoss l (3*p) G A ≤ Fintype.card (Node l (3*p) Q) ∧
        (Fintype.card Q * (φ⁻¹)^l + φ ≤ 3 →
          hubLoss l (3*p) G A = 2*p-1) := by
  obtain ⟨I,hf,hcard⟩ := core_finish hc hG
  obtain ⟨x,c,hx,he,hplay⟩ := two_holes hc hf h₀
  have hi := finish_independent hc hf
  refine ⟨c,I,hcard,hi,he,?_⟩
  intro A hca hd
  have hA : A.Nonempty := ⟨c,hca⟩
  have hB := before_cap (3*p) hl hp hc hA
  have hb := before_extended (m := 3*p) hl hp hx hplay hi hca hd
  have ha := after_rescue ht hl hp hx hplay hi hca hd
  unfold hubLoss
  rw [extended_delete,card_node]
  refine ⟨by omega,by omega,by omega,?_⟩
  intro h
  have he' : ((2*p-1:ℕ):ℝ) = 2*(p:ℝ)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hu := after_extended (m := 3*p) (k := 2*p-1) (by omega) hl hp hc
    (by rw [he']; push_cast; linarith) hA
  omega

#print axioms after_recovery
#print axioms after_rescue
#print axioms tight_hub
end EdgeLoss.Gadget
end
