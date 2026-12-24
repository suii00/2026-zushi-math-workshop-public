module

public import EdgeLoss.Ready

@[expose] public section

/-!
# 問題13　中心の一点の占有状態を指定する

第21巡「When one edge matters in fool's solitaire」第2節。
中心内だけで跳躍し、指定点以外に一点を保護できる。
空ける場合は二手、埋める場合は一手で足りる。
-/

namespace EdgeLoss

open SimpleGraph Finset Relation
open scoped Classical

variable {n b r : ℕ} {H : SimpleGraph (Fin n)} {T p : Finset (Fin n)}

private theorem subtract_card (A B : Finset (Fin n)) :
    A.card - B.card ≤ (A \ B).card := by
  rw [card_sdiff]
  exact Nat.sub_le_sub_left (card_le_card inter_subset_left) _

/-- z 以外の、駒のある中心内の隣点。 -/
private noncomputable def available (H : SimpleGraph (Fin n)) (T p : Finset (Fin n))
    (x z : Fin n) := ((Tᶜ.filter (H.Adj x)) \ pᶜ).erase z

private theorem mem_available {x y z : Fin n} :
    y ∈ available H T p x z ↔ y ≠ z ∧ y ∉ T ∧ H.Adj x y ∧ y ∈ p := by
  simp [available, and_assoc]

private theorem many_available (hb : 5 ≤ b)
    (hdeg : ∀ x ∉ T, 60*b ≤ (Tᶜ.filter (H.Adj x)).card)
    (hp : Ready T b r p) {x : Fin n} (hx : x ∉ T) (z : Fin n) :
    4*b ≤ (available H T p x z).card := by
  have h := subtract_card (Tᶜ.filter (H.Adj x)) pᶜ
  have hd := hdeg x hx
  have hf := hp.2
  unfold available
  apply le_trans _ pred_card_le_card_erase
  omega

/-- b 点以上の組には交差辺がある。したがって A のうち B と隣接しない点は
b 点未満。残りから辺 uw を選び、u に隣接する v を B で選ぶ。 -/
private theorem find_triple
    (hcut : ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card →
      ∃ x ∈ A, ∃ y ∈ B, H.Adj x y)
    {A B : Finset (Fin n)} (ha : 2*b ≤ A.card) (hb : b ≤ B.card) :
    ∃ u ∈ A, ∃ w ∈ A, ∃ v ∈ B, H.Adj u w ∧ H.Adj u v := by
  let good (u : Fin n) := ∃ v ∈ B, H.Adj u v
  have hf : (A.filter fun u => ¬ good u).card < b := by
    by_contra! h
    obtain ⟨x,hx,y,hy,e⟩ := hcut _ B h hb
    exact (mem_filter.mp hx).2 ⟨y,hy,e⟩
  have hg : b ≤ (A.filter good).card := by
    have := card_filter_add_card_filter_not (s := A) good
    omega
  obtain ⟨u,hu,w,hw,e⟩ := hcut _ _ hg hg
  obtain ⟨hu,v,hv,e'⟩ := mem_filter.mp hu
  exact ⟨u,hu,w,(mem_filter.mp hw).1,v,hv,e,e'⟩


/-- 外側の全点と、指定点 x と異なる保護点 z の占有を変えずに、
中心内の x を所望の状態にする。 -/
theorem set_core (hb : 5 ≤ b)
    (hdeg : ∀ x ∉ T, 60*b ≤ (Tᶜ.filter (H.Adj x)).card)
    (hcut : ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card →
      ∃ x ∈ A, ∃ y ∈ B, H.Adj x y)
    {x : Fin n} (hx : x ∉ T) (z : Fin n) (a : Prop) (hp : Ready T b (r+2) p) :
    ∃ q, ReflTransGen (Jump H) p q ∧ Ready T b r q ∧ (x ∈ q ↔ a) ∧
      ∀ y, y ≠ x → (y ∈ T ∨ y = z) → (y ∈ q ↔ y ∈ p) := by
  by_cases same : x ∈ p ↔ a
  · exact ⟨p,.refl,hp.weaken (by omega),same,fun _ _ _ => Iff.rfl⟩
  have avoid {y u : Fin n} (hy : y ∈ T ∨ y = z) (hu : u ∉ T) (hz : u ≠ z) : y ≠ u := by
    rintro rfl
    exact hy.elim hu hz
  have hsize := many_available hb hdeg hp hx z
  by_cases occ : x ∈ p
  · -- 空ける。h は保護点以外の空き点。
    have ha : ¬ a := by tauto
    have hh : 0 < ((Tᶜ \ p).erase z).card := by
      have h := hp.1
      apply lt_of_lt_of_le _ pred_card_le_card_erase
      omega
    obtain ⟨h,hmem⟩ := card_pos.mp hh
    obtain ⟨hz,hmem⟩ := mem_erase.mp hmem
    obtain ⟨ht,hp'⟩ := mem_sdiff.mp hmem
    have ht' := mem_compl.mp ht
    obtain ⟨A,hA,hcard⟩ := exists_subset_card_eq (show 2*b ≤ (available H T p x z).card by omega)
    let B := ((available H T p h z).erase x) \ A
    have hB : b ≤ B.card := by
      have hfull := many_available hb hdeg hp ht' z
      have he : (available H T p h z).card - 1 ≤ ((available H T p h z).erase x).card :=
        pred_card_le_card_erase
      exact le_trans (by omega) (subtract_card _ _)
    obtain ⟨u,hu,w,hw,v,hv,huw,huv⟩ := find_triple hcut hcard.ge hB
    obtain ⟨uz,ut,hxu,up⟩ := mem_available.mp (hA hu)
    obtain ⟨wz,wt,hxw,wp⟩ := mem_available.mp (hA hw)
    obtain ⟨hv,hva⟩ := mem_sdiff.mp hv
    obtain ⟨vx,hv⟩ := mem_erase.mp hv
    obtain ⟨vz,vt,hhv,vp⟩ := mem_available.mp hv
    have wv : w ≠ v := by rintro rfl; contradiction
    let p' := insert h ((p.erase u).erase v)
    let q := insert u ((p'.erase x).erase w)
    have h₁ : Jump H p p' := jump_fin.mpr ⟨u,v,h,huv,hhv.symm,up,vp,hp',rfl⟩
    have h₂ : Jump H p' q := by
      refine jump_fin.mpr ⟨x,w,u,hxw,huw.symm,?_,?_,?_,rfl⟩
      · simp [p',occ,hxu.ne,vx.symm]
      · simp [p',wp,huw.ne.symm,wv]
      · have uh : u ≠ h := by rintro rfl; contradiction
        simp [p',uh]
    refine ⟨q,(ReflTransGen.single h₁).tail h₂,(hp.step h₁).step h₂,?_,?_⟩
    · simp [q,ha,hxu.ne]
    · intro y hy hkeep
      simp [q,p',hy,avoid hkeep ut uz,avoid hkeep wt wz,avoid hkeep vt vz,avoid hkeep ht' hz]
  · -- 埋める。隣点同士を結ぶ辺から x に跳ぶ。
    have ha : a := by tauto
    have hsize' : b ≤ (available H T p x z).card := by omega
    obtain ⟨u,hu,v,hv,huv⟩ := hcut _ _ hsize' hsize'
    obtain ⟨uz,ut,_,up⟩ := mem_available.mp hu
    obtain ⟨vz,vt,hxv,vp⟩ := mem_available.mp hv
    let q := insert x ((p.erase u).erase v)
    have hj : Jump H p q := jump_fin.mpr ⟨u,v,x,huv,hxv.symm,up,vp,occ,rfl⟩
    refine ⟨q,.single hj,(hp.step hj).weaken (by omega),by simp [q,ha],?_⟩
    intro y hy hkeep
    simp [q,hy,avoid hkeep ut uz,avoid hkeep vt vz]

#print axioms EdgeLoss.set_core

end EdgeLoss
