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


/-- 中心の中だけを使う跳躍。T は中心の外側。 -/
def CoreStep (H : SimpleGraph (Fin n)) (T p q : Finset (Fin n)) : Prop :=
  Jump H p q ∧ ∀ y ∈ T, y ∈ q ↔ y ∈ p

/-- 高々二手。各手で中心の外を固定する。 -/
def CoreTwo (H : SimpleGraph (Fin n)) (T p q : Finset (Fin n)) : Prop :=
  q = p ∨ CoreStep H T p q ∨ ∃ s, CoreStep H T p s ∧ CoreStep H T s q

/-- 補給後は中心に多数の穴があってもよい。各点から十分な駒が見え、
中心に二つ以上の穴があれば、別の一点を保護して x を設定できる。 -/
theorem set_core_local (hb : 1 ≤ b)
    (hocc : ∀ x ∉ T, 4*b+1 ≤ ((Tᶜ.filter (H.Adj x)) ∩ p).card)
    (hcut : ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card →
      ∃ x ∈ A, ∃ y ∈ B, H.Adj x y)
    {x : Fin n} (hx : x ∉ T) (z : Fin n) (a : Prop) (holes : 2 ≤ (Tᶜ \ p).card) :
    ∃ q, CoreTwo H T p q ∧ (x ∈ q ↔ a) ∧
      ∀ y, y ≠ x → (y ∈ T ∨ y = z) → (y ∈ q ↔ y ∈ p) := by
  have many (u : Fin n) (hu : u ∉ T) : 4*b ≤ (available H T p u z).card := by
    unfold available
    rw [sdiff_compl]
    apply le_trans _ pred_card_le_card_erase
    have := hocc u hu
    omega
  by_cases same : x ∈ p ↔ a
  · exact ⟨p,Or.inl rfl,same,fun _ _ _ => Iff.rfl⟩
  have avoid {y u : Fin n} (hy : y ∈ T ∨ y = z) (hu : u ∉ T) (hz : u ≠ z) : y ≠ u := by
    rintro rfl
    exact hy.elim hu hz
  have hsize := many x hx
  by_cases occ : x ∈ p
  · -- 空ける。h は保護点以外の空き点。
    have ha : ¬ a := by tauto
    have hh : 0 < ((Tᶜ \ p).erase z).card := by
      apply lt_of_lt_of_le _ pred_card_le_card_erase
      omega
    obtain ⟨h,hmem⟩ := card_pos.mp hh
    obtain ⟨hz,hmem⟩ := mem_erase.mp hmem
    obtain ⟨ht,hp'⟩ := mem_sdiff.mp hmem
    have ht' := mem_compl.mp ht
    obtain ⟨A,hA,hcard⟩ := exists_subset_card_eq (show 2*b ≤ (available H T p x z).card by omega)
    let B := ((available H T p h z).erase x) \ A
    have hB : b ≤ B.card := by
      have hfull := many h ht'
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
    have first : CoreStep H T p p' := by
      refine ⟨h₁, ?_⟩
      intro y hy
      simp [p', ne_of_mem_of_not_mem hy ht', ne_of_mem_of_not_mem hy ut,
        ne_of_mem_of_not_mem hy vt]
    have second : CoreStep H T p' q := by
      refine ⟨h₂, ?_⟩
      intro y hy
      simp [q, ne_of_mem_of_not_mem hy ut, ne_of_mem_of_not_mem hy hx,
        ne_of_mem_of_not_mem hy wt]
    refine ⟨q,Or.inr (Or.inr ⟨p',first,second⟩),?_,?_⟩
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
    have step : CoreStep H T p q := by
      refine ⟨hj, ?_⟩
      intro y hy
      simp [q, ne_of_mem_of_not_mem hy hx, ne_of_mem_of_not_mem hy ut,
        ne_of_mem_of_not_mem hy vt]
    refine ⟨q,Or.inr (Or.inl step),by simp [q,ha],?_⟩
    intro y hy hkeep
    simp [q,hy,avoid hkeep ut uz,avoid hkeep vt vz]

/-- 外側の全点と、指定点 x と異なる保護点 z の占有を変えずに、
中心内の x を所望の状態にする。 -/
theorem set_core (hb : 5 ≤ b)
    (hdeg : ∀ x ∉ T, 60*b ≤ (Tᶜ.filter (H.Adj x)).card)
    (hcut : ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card →
      ∃ x ∈ A, ∃ y ∈ B, H.Adj x y)
    {x : Fin n} (hx : x ∉ T) (z : Fin n) (a : Prop) (hp : Ready T b (r+2) p) :
    ∃ q, ReflTransGen (Jump H) p q ∧ Ready T b r q ∧ (x ∈ q ↔ a) ∧
      ∀ y, y ≠ x → (y ∈ T ∨ y = z) → (y ∈ q ↔ y ∈ p) := by
  have hocc (u : Fin n) (hu : u ∉ T) : 4*b+1 ≤ ((Tᶜ.filter (H.Adj u)) ∩ p).card := by
    have step := subtract_card (Tᶜ.filter (H.Adj u)) pᶜ
    rw [sdiff_compl] at step
    have := hp.2
    have := hdeg u hu
    omega
  obtain ⟨q,hq,ha,keep⟩ := set_core_local (by omega : 1 ≤ b) hocc hcut hx z a
    (by have := hp.1; omega)
  refine ⟨q,?_,?_,ha,keep⟩
  · rcases hq with rfl | h | ⟨s,h₁,h₂⟩
    · exact .refl
    · exact .single h.1
    · exact (ReflTransGen.single h₁.1).tail h₂.1
  · rcases hq with rfl | h | ⟨s,h₁,h₂⟩
    · exact hp.weaken (by omega)
    · exact (hp.step h.1).weaken (by omega)
    · exact (hp.step h₁.1).step h₂.1

#print axioms EdgeLoss.set_core_local
#print axioms EdgeLoss.set_core

end EdgeLoss
