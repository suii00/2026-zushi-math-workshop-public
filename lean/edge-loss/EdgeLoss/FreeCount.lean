module

public import EdgeLoss.Free
public import EdgeLoss.SmallIndep

@[expose] public section

/-!
# Counting all choices of attachment on a labelled core

Choose one winning first move and one terminal independent set for
each core. Outside the reserved vertices there are independent binary
choices of attachment. The final labelling is the same across every
core and every choice. Forgetting labels is the last step.
-/

namespace EdgeLoss

open SimpleGraph Finset Counting Gadget
open scoped Classical goldenRatio

private theorem attachment_choices {N b : ℕ} {I : Finset (Fin N)} {c : Fin N}
    (hc : c ∉ I) (hb : b ≤ N - (I.card + 1)) :
    ∃ A : Set (Fin b) → Set (Fin N), Function.Injective A ∧
      ∀ s, c ∈ A s ∧ ∀ x ∈ I, x ∉ A s := by
  let U := (insert c I)ᶜ
  have hU : Fintype.card (Fin b) ≤ Fintype.card ↥U := by
    unfold U
    rw [Fintype.card_fin, Fintype.card_coe, card_compl,
      card_insert_of_notMem hc, Fintype.card_fin]
    exact hb
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hU
  let v : Fin b → Fin N := fun i => (f i).val
  have hv (i : Fin b) : v i ≠ c ∧ v i ∉ I := by
    simpa only [U,mem_compl,mem_insert,not_or,v] using (f i).property
  let A (s : Set (Fin b)) : Set (Fin N) := insert c (v '' s)
  have decode (s : Set (Fin b)) (i : Fin b) : v i ∈ A s ↔ i ∈ s := by
    rw [show A s = insert c (v '' s) from rfl, Set.mem_insert_iff, or_iff_right (hv i).1]
    constructor
    · rintro ⟨j,hj,h⟩
      exact f.injective (Subtype.ext h) ▸ hj
    · exact fun h => ⟨i,h,rfl⟩
  refine ⟨A,?_,fun s => ⟨Set.mem_insert _ _,?_⟩⟩
  · intro s t h
    ext i
    rw [← decode s i, ← decode t i, h]
  · intro x hx ha
    rcases Set.mem_insert_iff.mp ha with rfl | ⟨i,_,rfl⟩
    · exact hc hx
    · exact (hv i).2 hx

/-- Varying the attachment set recovers all but logarithmically many
bits of an entire row of potential edges. -/
theorem lower_free (k n m l N : ℕ) (hk : 0 < k) (hm : 3*k+3 ≤ 2*m) (hl : Even l) (hp : 2 ≤ l)
    (hln : (N:ℝ) * (φ⁻¹)^l + φ + 1 + 3*k ≤ (2:ℝ)*m) (he : n = 6*m + 3 + l + N) (hN : 3 ≤ N)
    (hcore : ∀ q : Core N, q.val.Connected ∧ F q.val = q.val.indepNum) :
    Nat.card (Good N) * 2^(N - (⌊5*D N⌋₊+1)) ≤ ED k n * n.factorial := by
  let b := N - (⌊5*D N⌋₊+1)
  have hsize : Fintype.card (Node l m (Fin N)) = n := by
    rw [card_node, Fintype.card_fin, he]
  let e := Fintype.equivFinOfCardEq hsize
  have hex (q : Good N) :
      ∃ A : Set (Fin b) → Set (Fin N), Function.Injective A ∧
        ∀ s, (A s).Nonempty ∧ Loss k (extended l m q.val.val (A s) true) := by
    have hx := free_loss (G := q.val.val) hk hm hl hp (by rwa [Fintype.card_fin])
      (hcore q.val).1 (hcore q.val).2 (by
        intro y
        convert core_first hN q.val y using 1
        have hd : (fun a b : Fin N => Classical.propDecidable (a = b)) =
            (inferInstance : DecidableEq (Fin N)) := Subsingleton.elim _ _
        rw [hd])
    obtain ⟨c,I,hI,_,hc,hgood⟩ := hx
    have hb : b ≤ N - (I.card + 1) := by
      have h := Nat.le_floor q.property
      unfold b
      omega
    obtain ⟨A,hinj,ha⟩ := attachment_choices hc hb
    exact ⟨A,hinj,fun s => ⟨⟨c,(ha s).1⟩,hgood _ (ha s).1 (ha s).2⟩⟩
  choose A hA using hex
  let encode (p : Good N × Set (Fin b)) : SimpleGraph (Fin n) :=
    (extended l m p.1.val.val (A p.1 p.2) true).comap e.symm
  have inj : Function.Injective encode := by
    rintro ⟨q,s⟩ ⟨r,t⟩ h
    have hqr : q = r := by
      apply Subtype.ext
      apply Subtype.ext
      ext x y
      have hh : (encode (q,s)).Adj (e (sp (Path.core x))) (e (sp (Path.core y))) ↔
          (encode (r,t)).Adj (e (sp (Path.core x))) (e (sp (Path.core y))) := by rw [h]
      simpa only [encode, comap_adj, Equiv.symm_apply_apply, extended_core ((hA q).2 s).1,
        extended_core ((hA r).2 t).1] using hh
    subst r
    let i : Fin l := ⟨l-1, by omega⟩
    have hi : i.val + 1 = l := by unfold i; simp; omega
    have heq : A q s = A q t := by
      ext x
      have hh : (encode (q,s)).Adj (e (sp (Path.path i))) (e (sp (Path.core x))) ↔
          (encode (q,t)).Adj (e (sp (Path.path i))) (e (sp (Path.core x))) := by rw [h]
      simpa only [encode, comap_adj, Equiv.symm_apply_apply, extended_last hi] using hh
    rw [(hA q).1 heq]
  have hh := classes_lower (S := exceptions k n) encode inj
    (fun p => ⟨encode p, rfl, ((hA p.1).2 p.2).2.map_iso (Iso.comap e.symm _).symm⟩)
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Set _), Fintype.card_set, Fintype.card_fin] at hh

#print axioms lower_free

end EdgeLoss
