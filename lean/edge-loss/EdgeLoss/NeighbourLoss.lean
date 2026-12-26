module

public import EdgeLoss.Complement
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum

@[expose] public section

/-! Localizing the penalty to the open neighbourhood of an independent target.
The preparation and reuse of assigned holes precede the first theorem.
Hall's argument needs this input for every subset of an independent set.
The last two lemmas are numerical consequences of separate game estimates. -/

noncomputable section
namespace EdgeLoss.NeighbourLoss
open SimpleGraph Finset Relation Delivery EdgeLoss.Complement
open scoped Classical

variable {n : ℕ} {H : SimpleGraph (Fin n)}
  {M P J L X B : Finset (Fin n)}

def boundary (H : SimpleGraph (Fin n)) (M : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => ∃ y ∈ M, H.Adj y x

theorem after_reuse {h : Fin n}
    (bn : ∀ i ∈ M, ∀ c, H.Adj i c → c ∈ B)
    (xi : H.IsIndepSet (X : Set (Fin n))) (ps : P ⊆ M)
    (safe : H.IsIndepSet ((P ∪ L : Finset (Fin n)) : Set (Fin n)))
    (sub : L ∪ J ⊆ X) (lj : Disjoint L J) (out : Disjoint M J)
    (budget : M.card + (J ∩ B).card ≤ P.card + (X ∩ B).card)
    (start : ReflTransGen (Jump H) (univ.erase h) (P ∪ L ∪ J)) :
    M.card ≤ withHole H h + penalty H B := by
  let I := P ∪ L ∪ (J \ B)
  have apart (x) (hx : x ∈ J \ B) (y) (hy : y ∈ P ∪ L) (e : H.Adj y x) : False := by
    obtain ⟨xj, xb⟩ := mem_sdiff.mp hx
    rcases mem_union.mp hy with yp | yl
    · exact xb (bn y (ps yp) x e)
    · exact xi (sub (mem_union_left _ yl)) (sub (mem_union_right _ xj)) e.ne e
  have hi : H.IsIndepSet (I : Set (Fin n)) := by
    intro x hx y hy ne e
    rcases mem_union.mp hx with a | b <;> rcases mem_union.mp hy with c | d
    · exact safe a c ne e
    · exact apart y d x a e
    · exact apart x b y c e.symm
    · exact xi (sub (mem_union_right _ (mem_sdiff.mp b).1))
        (sub (mem_union_right _ (mem_sdiff.mp d).1)) ne e
  have hd : Disjoint I (J ∩ B) := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨xj, xb⟩ := mem_inter.mp hx'
    rcases mem_union.mp hx with a | b
    · exact (mem_union.mp a).elim (fun p => disjoint_left.mp out (ps p) xj)
        (fun l => disjoint_left.mp lj l xj)
    · exact (mem_sdiff.mp b).2 xb
  have contact : Contacts H M (J ∩ B) B :=
    fun i im _ bj c ic _ => ⟨(mem_inter.mp bj).2, bn i im c ic⟩
  have js : J ∩ B ⊆ X ∩ B := inter_subset_inter
    ((show J ⊆ L ∪ J from subset_union_right).trans sub) (Subset.refl _)
  obtain ⟨p,play,stop,count⟩ := contact_play_on (G := incidentGraph H (X ∩ B)) hi hd contact
    (fun _ xj _ adj => ⟨adj,Or.inl (js xj)⟩)
  have eq : I ∪ (J ∩ B) = P ∪ L ∪ J := by
    ext x
    simp only [I,mem_union,mem_sdiff,mem_inter]
    tauto
  rw [eq] at play
  have fin : p.card ≤ withHole H h :=
    le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _,start.trans play,stop⟩)
  have lo : P.card ≤ (I ∩ M).card := card_le_card
    (fun _ a => mem_inter.mpr ⟨mem_union_left _ (mem_union_left _ a), ps a⟩)
  have ind : H.IsIndepSet ((X ∩ B : Finset (Fin n)) : Set (Fin n)) :=
    fun _ a _ b ne => xi (mem_inter.mp a).1 (mem_inter.mp b).1 ne
  have price : (X ∩ B).card + matchNum (incidentGraph H (X ∩ B)) B ≤ penalty H B :=
    le_sup (f := fun Y : Finset (Fin n) => Y.card + matchNum (incidentGraph H Y) B)
      (mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,ind⟩)
  omega

private theorem extract {k : ℕ} (ind : H.IsIndepSet (M : Set (Fin n)))
    (f : M → Fin n ⊕ Fin k) (inj : Function.Injective f)
    (adj : ∀ a b, f a = .inl b → H.Adj a b) (U : Finset M) :
    ∃ S j, Paired H S j ∧ U.card = j + (U.image f).toRight.card ∧
      ∀ x ∈ S, ∃ a ∈ U, a.val = x ∨ f a = .inl x := by
  induction U using Finset.induction_on with
  | empty =>
    have eq : (∅ : Finset (Fin n ⊕ Fin k)).toRight = ∅ := by ext; simp
    exact ⟨∅,0,.empty,by simp [eq],by simp⟩
  | @insert a U ha ih =>
    obtain ⟨S,j,p,cnt,supp⟩ := ih
    have fresh : f a ∉ U.image f := by
      intro hh
      obtain ⟨z,hz,e⟩ := mem_image.mp hh
      exact ha (inj e ▸ hz)
    have out (z : M) (y) (h : f z = .inl y) : y ∉ M :=
      fun hy => ind z.property hy (adj z y h).ne (adj z y h)
    cases eq : f a with
    | inr d =>
      have nd : d ∉ (U.image f).toRight := by
        rw [eq] at fresh
        exact fun hd => fresh (mem_toRight.mp hd)
      refine ⟨S,j,p,?_,?_⟩
      · rw [card_insert_of_notMem ha,image_insert,eq,toRight_insert_inr,card_insert_of_notMem nd]
        omega
      · intro x hx
        obtain ⟨z,hz,e⟩ := supp x hx
        exact ⟨z,mem_insert_of_mem hz,e⟩
    | inl b =>
      have na : a.val ∉ S := by
        intro h
        obtain ⟨z,hz,e⟩ := supp _ h
        exact e.elim (fun v => ha (Subtype.ext v ▸ hz)) (fun g => out z _ g a.property)
      have nb : b ∉ S := by
        intro h
        obtain ⟨z,hz,e⟩ := supp _ h
        exact e.elim (fun v => out a b eq (v ▸ z.property))
          (fun g => fresh (mem_image.mpr ⟨z,hz,g.trans eq.symm⟩))
      refine ⟨_,_,p.step (adj a b eq) na nb,?_,?_⟩
      · rw [card_insert_of_notMem ha,image_insert,eq,toRight_insert_inl]
        omega
      · intro x hx
        rcases mem_insert.mp hx with rfl | h
        · exact ⟨a,mem_insert_self _ _,Or.inl rfl⟩
        rcases mem_insert.mp h with rfl | h'
        · exact ⟨a,mem_insert_self _ _,Or.inr eq⟩
        obtain ⟨z,hz,e⟩ := supp _ h'
        exact ⟨z,mem_insert_of_mem hz,e⟩

/-- Add k formal neighbours, then discard them from a system of representatives. -/
theorem matching {k : ℕ} (ind : H.IsIndepSet (M : Set (Fin n)))
    (lower : ∀ P ⊆ M, P.card ≤ k + penalty H (boundary H P)) :
    M.card ≤ k + matchNum H univ := by
  let fam : M → Finset (Fin n ⊕ Fin k) := fun a =>
    (univ.filter (H.Adj a)).disjSum univ
  have hall : ∀ U : Finset M, U.card ≤ (U.biUnion fam).card := by
    intro U
    rcases U.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · simp
    let P := U.image Subtype.val
    have incl : P ⊆ M := by
      intro v hv
      obtain ⟨y,_,rfl⟩ := mem_image.mp hv
      exact y.property
    have bound := lower P incl
    have pen := (le_min_iff.mp (penalty_bounds H (boundary H P))).1
    have sub : (boundary H P).disjSum (univ : Finset (Fin k)) ⊆ U.biUnion fam := by
      intro v hv
      cases v with
      | inl x =>
        obtain ⟨_,y,hy,e⟩ := mem_filter.mp (inl_mem_disjSum.mp hv)
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        exact mem_biUnion.mpr ⟨z,hz,inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,e⟩)⟩
      | inr x =>
        exact mem_biUnion.mpr ⟨a,ha,inr_mem_disjSum.mpr (mem_univ _)⟩
    have comp := card_le_card sub
    rw [card_disjSum,card_univ,Fintype.card_fin] at comp
    have eq : P.card = U.card := card_image_of_injective U Subtype.val_injective
    omega
  obtain ⟨f,inj,sel⟩ := (all_card_le_biUnion_card_iff_existsInjective' fam).mp hall
  have adj : ∀ a b, f a = .inl b → H.Adj a b := by
    intro a b eq
    have used := sel a
    rw [eq] at used
    exact (mem_filter.mp (inl_mem_disjSum.mp used)).2
  obtain ⟨S,j,p,cnt,_⟩ := extract ind f inj adj univ
  have cost := card_le_univ ((univ.image f).toRight)
  rw [Fintype.card_fin] at cost
  rw [card_univ,Fintype.card_coe] at cnt
  have bound := p.le_match (subset_univ _)
  omega

/-- A finite number of copies suffices. Both game inequalities are inputs. -/
theorem copies (n a t : ℤ) (m : ℕ)
    (fan : ∀ p : ℤ, 1 ≤ p → ∃ F : ℤ,
        (p-1)*m ≤ p*n-F ∧ p*a-5*(p*t+1) ≤ 2*F) :
    2*((m : ℤ)+a-n) ≤ a+5*t := by
  let p := 2*(m : ℤ)+6
  obtain ⟨F,h₁,h₂⟩ := fan p (by unfold p; omega)
  by_contra! h
  have step := mul_le_mul_of_nonneg_left
    (show 1 ≤ 2*((m : ℤ)+a-n)-a-5*t by omega) (show 0 ≤ p by unfold p; omega)
  simp only [mul_sub, mul_add, sub_mul, mul_one, one_mul, mul_left_comm p (2 : ℤ),
    mul_left_comm p (5 : ℤ)] at h₁ h₂ step
  unfold p at step h₁ h₂
  omega

/-- The fixed-hole and matching-gap estimates are hypotheses. -/
theorem ratio (n a v d : ℤ) (third : 3*d ≤ 2*a) (rank : d ≤ v)
    (gap : 2*d ≤ a + 5*(n-a-v)) : 13*d ≤ 5*n := by omega

end EdgeLoss.NeighbourLoss
