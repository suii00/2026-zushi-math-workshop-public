module

public import EdgeLoss.CoreSetting

@[expose] public section

/-! Reversing a play by interchanging pegs with holes. To set a vertex
at positive depth, set its parent and grandparent first. At depth one
both helpers are in the core, so protect the first when setting the second. -/

namespace EdgeLoss
open SimpleGraph Finset Relation Cost
open scoped Classical
variable {n b r : ℕ} {H : SimpleGraph (Fin n)} {T p q : Finset (Fin n)}

lemma jump_compl (hj : Jump H p q) : Jump H qᶜ pᶜ := by
  obtain ⟨u,v,w,huv,hvw,hu,hv,hw,rfl⟩ := jump_fin.mp hj
  have h₁ := huv.ne
  have h₂ := hvw.ne
  have h₃ : u ≠ w := by rintro rfl; contradiction
  refine jump_fin.mpr ⟨u,v,w,huv,hvw,by simp [h₃],by simp [h₂],by simp,?_⟩
  ext y
  simp only [mem_compl, mem_erase, mem_insert]
  grind

lemma reverse_play (hj : ReflTransGen (Jump H) p q) : ReflTransGen (Jump H) qᶜ pᶜ := by
  induction hj with
  | refl => exact .refl
  | tail _ h ih => exact ih.head (jump_compl h)

private theorem final_jump {x u v : Fin n} {a : Prop}
    (h₁ : H.Adj x u) (h₂ : H.Adj u v) (hu : u ∈ p)
    (hv : v ∈ p ↔ a) (hx : ¬ (x ∈ p ↔ a)) :
    ∃ q, Jump H p q ∧ (x ∈ q ↔ a) ∧
      ∀ y, y ≠ x → y ≠ u → y ≠ v → (y ∈ q ↔ y ∈ p) := by
  by_cases ha : a
  · have he : x ∉ p := by tauto
    refine ⟨_,jump_fin.mpr ⟨v,u,x,h₂.symm,h₁.symm,hv.mpr ha,hu,he,rfl⟩,by simp [ha],?_⟩
    intro y h k l
    simp [h,k,l]
  · have he : x ∈ p := by tauto
    have hn : v ∉ p := by tauto
    have hne : x ≠ v := by rintro rfl; contradiction
    refine ⟨_,jump_fin.mpr ⟨x,u,v,h₁,h₂,he,hu,hn,rfl⟩,by simp [hne,ha],?_⟩
    intro y h k l
    simp [h,k,l]

variable (hb : 5 ≤ b)
  (hdeg : ∀ x ∉ T, 60*b ≤ (Tᶜ.filter (H.Adj x)).card)
  (hcut : ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card → ∃ x ∈ A, ∃ y ∈ B, H.Adj x y)
  (hc : H.Connected) (ht : T.card < n)

include hb hdeg hcut hc ht

theorem set_vertex (x z : Fin n) (a : Prop) (hp : Ready T b (r + M (depth H T x)) p) :
    ∃ q, ReflTransGen (Jump H) p q ∧ Ready T b r q ∧ (x ∈ q ↔ a) ∧
      ∀ y, y ≠ x → (0 < depth H T y ∧ depth H T x ≤ depth H T y ∨
        depth H T x = 0 ∧ y = z) → (y ∈ q ↔ y ∈ p) := by
  induction hj : depth H T x using Nat.strong_induction_on generalizing x p r z a with
  | ind j ih =>
    by_cases done : x ∈ p ↔ a
    · exact ⟨p,.refl,hp.weaken (by omega),done,fun _ _ _ => Iff.rfl⟩
    by_cases hx : x ∈ T
    case neg =>
      have h₀ : depth H T x = 0 := Nat.eq_zero_of_not_pos (mt (depth_pos_iff hc ht).mp hx)
      rw [h₀] at hp
      obtain ⟨q,hq,hr,ha,hy⟩ := set_core hb hdeg hcut hx z a hp
      exact ⟨q,hq,hr,ha,fun y ne h => hy y ne
        (h.imp (fun h => (depth_pos_iff hc ht).mp h.1) And.right)⟩
    obtain ⟨u,hxu,du⟩ := depth_step hc ht hx
    obtain ⟨v,huv,dv⟩ : ∃ v, H.Adj u v ∧ (depth H T v + 1 = depth H T u ∨
        depth H T v = 0 ∧ depth H T u = 0) := by
      by_cases hu : u ∈ T
      · obtain ⟨v,h,h'⟩ := depth_step hc ht hu
        exact ⟨v,h,.inl h'⟩
      have hg := hdeg u hu
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (Tᶜ.filter (H.Adj u)).card by omega)
      obtain ⟨h,h'⟩ := mem_filter.mp hv
      exact ⟨v,h',.inr ⟨Nat.eq_zero_of_not_pos (mt (depth_pos_iff hc ht).mp (mem_compl.mp h)),
        Nat.eq_zero_of_not_pos (mt (depth_pos_iff hc ht).mp hu)⟩⟩
    have budget : r + 1 + M (depth H T v) + M (depth H T u) ≤ r + M (depth H T x) := by
      rw [← du]
      rcases dv with eq | ⟨ev,eu⟩
      · rw [← eq, show M (depth H T v + 1 + 1) = M (depth H T v + 1) + M (depth H T v) + 2 by rfl]
        omega
      · simp [eu,ev,M]
    obtain ⟨p₁,f₁,r₁,hu,k₁⟩ := ih _ (show depth H T u < j by omega) u u True
      (hp.weaken budget) rfl
    obtain ⟨p₂,f₂,r₂,hv,k₂⟩ := ih _ (show depth H T v < j by omega) v u a r₁ rfl
    have ux : x ≠ u := hxu.ne
    have vx : x ≠ v := by intro e; subst v; omega
    have hx' : x ∈ p₂ ↔ x ∈ p := (k₂ x vx (by omega)).trans (k₁ x ux (by omega))
    have hu' := (k₂ u huv.ne (by rcases dv with h | h; exact .inl (by omega); exact .inr ⟨h.1,rfl⟩)).mpr
      (hu.mpr trivial)
    obtain ⟨q,f,ha,hq⟩ := final_jump hxu huv hu' hv (fun h => done (hx'.symm.trans h))
    refine ⟨q,(f₁.trans f₂).tail f,r₂.step f,ha,?_⟩
    intro y hy dy
    have yu : y ≠ u := by intro e; subst y; omega
    have yv : y ≠ v := by intro e; subst y; omega
    exact (hq y hy yu yv).trans ((k₂ y yv (by omega)).trans (k₁ y yu (by omega)))

/-- Empty the most distant remaining vertex. Later moves never touch
this vertex, including in the case of a tie. -/
theorem clear_set (S : Finset (Fin n)) (hs : S ⊆ T)
    (hp : Ready T b (∑ v ∈ S, M (depth H T v)) p) :
    ∃ q, ReflTransGen (Jump H) p q ∧ Ready T b 0 q ∧ Disjoint q S ∧
      ∀ y ∈ T, y ∉ S → (∀ x ∈ S, depth H T x ≤ depth H T y) → (y ∈ q ↔ y ∈ p) := by
  induction S using Finset.strongInductionOn generalizing p with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · exact ⟨p,.refl,by simpa using hp,by simp,fun _ _ _ _ => Iff.rfl⟩
    obtain ⟨v,hv,hmax⟩ := S.exists_max_image (depth H T) hn
    rw [← sum_erase_add S _ hv] at hp
    obtain ⟨w,hw,rw',he,hkeep⟩ := set_vertex hb hdeg hcut hc ht v v False hp
    obtain ⟨q,hq,rq,hd,hrest⟩ := ih (S.erase v) (erase_ssubset hv)
      ((erase_subset v S).trans hs) rw'
    have hvq := hrest v (hs hv) (notMem_erase v S)
      (fun x hx => hmax x (mem_erase.mp hx).2)
    refine ⟨q,hw.trans hq,rq,disjoint_left.mpr ?_,?_⟩
    · intro y hy hy'
      by_cases eq : y = v
      · subst y; exact he.mp (hvq.mp hy)
      exact disjoint_left.mp hd hy (mem_erase.mpr ⟨eq,hy'⟩)
    · intro y hY hys hle
      exact (hrest y hY (fun h => hys (mem_erase.mp h).2)
        (fun x hx => hle x (mem_erase.mp hx).2)).trans
        (hkeep y (by rintro rfl; contradiction) (.inl ⟨(depth_pos_iff hc ht).mpr hY,hle v hv⟩))

#print axioms clear_set
end EdgeLoss
