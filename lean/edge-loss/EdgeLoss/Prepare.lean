module

public import EdgeLoss.Ready

@[expose] public section

/-!
# 問題 13 の派生問題における消去の準備

第 21 巡の原稿第 2 節。極大独立集合の補集合から出発する。
中心に空きがなければ外側へ一度跳び、次に中心だけで跳躍を繰り返す。
外側のうち深さ 2 以上の点に新しく駒を置かない。
中心に少なくとも `b + 2` 個の空きを作り、かつ全体の空きも制限する。
-/

namespace EdgeLoss

open SimpleGraph Finset Relation
open scoped Classical

variable {n b : ℕ} {H : SimpleGraph (Fin n)} {T I p : Finset (Fin n)}

/-- 極大独立集合に属さない点は、集合内の点と隣接する。 -/
theorem neighbor_in_maximal (hI : Maximal (fun J : Finset (Fin n) => H.IsIndepSet (J : Set (Fin n))) I) {v : Fin n} (hv : v ∉ I) :
    ∃ w ∈ I, H.Adj v w := by
  by_contra! h
  have hnew : H.IsIndepSet (↑(insert v I) : Set (Fin n)) := by
    intro x hx y hy hne
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact (hne rfl).elim
    · exact h y hy'
    · exact fun he => h x hx' he.symm
    · exact hI.1 hx' hy' hne
  exact hv (hI.2 hnew (subset_insert v I) (mem_insert_self v I))

/-- 中心の空きがまだない場合だけ、外側の空きに跳ぶ。 -/
private theorem first_hole (hb : 5 ≤ b) (ht : T.card < n)
    (hdeg : ∀ x ∉ T, 60 * b ≤ (Tᶜ.filter (H.Adj x)).card)
    (hdom : ∀ v ∉ T, v ∉ I → ∃ w ∈ I, H.Adj v w) (hsmall : I.card < 2*b) :
    ∃ p, ReflTransGen (Jump H) Iᶜ p ∧ (Tᶜ \ p).Nonempty ∧ pᶜ.card ≤ 2*b ∧
      ∀ x ∈ p, x ∈ Iᶜ ∨ depth H T x ≤ 1 := by
  by_cases hh : (Tᶜ \ Iᶜ).Nonempty
  · exact ⟨_, .refl, hh, by simpa using hsmall.le, fun _ h => Or.inl h⟩
  have full {v} (hv : v ∈ Tᶜ) : v ∈ Iᶜ := by
    by_contra h
    exact hh ⟨v, mem_sdiff.mpr ⟨hv, h⟩⟩
  obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (univ : Finset (Fin n)).card by simpa)
  have hv' := full (mem_compl.mpr hv)
  obtain ⟨w, hw, hvw⟩ := hdom v hv (mem_compl.mp hv')
  obtain ⟨u, hu⟩ := card_pos.mp (lt_of_lt_of_le (by omega) (hdeg v hv))
  obtain ⟨huT, hvu⟩ := mem_filter.mp hu
  let q := insert w ((Iᶜ.erase u).erase v)
  have hj : Jump H Iᶜ q :=
    jump_fin.mpr ⟨u, v, w, hvu.symm, hvw, full huT, hv', by simp [hw], rfl⟩
  refine ⟨q, .single hj, ⟨v, mem_sdiff.mpr ⟨mem_compl.mpr hv, by simp [q, hvw.ne]⟩⟩, ?_, ?_⟩
  · have hh' := holes_le hj
    rw [compl_compl] at hh'
    omega
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact Or.inr ((depth_le hv).trans_eq (dist_eq_one_iff_adj.mpr hvw.symm))
    · exact Or.inl (mem_erase.mp (mem_erase.mp hx).2).2

/-- 中心の空きの、占有された中心内の近傍に辺がある。
その辺の両端を使って跳ぶと、中心の空きがちょうど 1 増える。 -/
private theorem add_hole (hdeg : ∀ x ∉ T, 60 * b ≤ (Tᶜ.filter (H.Adj x)).card)
    (hcut : ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card → ∃ x ∈ A, ∃ y ∈ B, H.Adj x y)
    (hh : (Tᶜ \ p).Nonempty) (hfew : pᶜ.card ≤ 5 * b) :
    ∃ q, Jump H p q ∧ (Tᶜ \ q).card = (Tᶜ \ p).card + 1 ∧
      ∀ x ∈ q, x ∈ p ∨ depth H T x ≤ 1 := by
  obtain ⟨w, hw⟩ := hh
  obtain ⟨hwT, hwp⟩ := mem_sdiff.mp hw
  let A := (Tᶜ.filter (H.Adj w)) \ pᶜ
  have hA : b ≤ A.card := by
    have hd := hdeg w (mem_compl.mp hwT)
    have hc := card_sdiff_add_card_inter (Tᶜ.filter (H.Adj w)) pᶜ
    have hi := card_le_card (inter_subset_right (s₁ := Tᶜ.filter (H.Adj w)) (s₂ := pᶜ))
    unfold A
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := hcut A A hA hA
  have info {z} (hz : z ∈ A) : z ∈ Tᶜ ∧ H.Adj w z ∧ z ∈ p := by
    obtain ⟨hz', hzp⟩ := mem_sdiff.mp hz
    obtain ⟨hzT, hwz⟩ := mem_filter.mp hz'
    exact ⟨hzT, hwz, by simpa using hzp⟩
  obtain ⟨huT, hwu, hup⟩ := info hu
  obtain ⟨hvT, hwv, hvp⟩ := info hv
  let q := insert w ((p.erase u).erase v)
  have hold (x) (hx : x ∈ q) : x ∈ p ∨ depth H T x ≤ 1 := by
    rcases mem_insert.mp hx with rfl | hx
    · exact Or.inr ((depth_le (mem_compl.mp hwT)).trans (by simp))
    · exact Or.inl (mem_erase.mp (mem_erase.mp hx).2).2
  refine ⟨q, jump_fin.mpr ⟨u, v, w, huv, hwv.symm, hup, hvp, hwp, rfl⟩, ?_, hold⟩
  have he : Tᶜ \ q = insert u (insert v ((Tᶜ \ p).erase w)) := by
    ext x
    simp only [q, mem_sdiff, mem_insert, mem_erase]
    grind
  rw [he, card_insert_of_notMem (by simp [huv.ne, hup]),
    card_insert_of_notMem (by simp [hvp]), card_erase_add_one hw]

/-- 深い位置の空きを保持したまま、中心で消去の準備をする。
初期の空き集合が独立でない場合も、中心の各点がその中にあるか、
その中に近傍を持つならばよい。 -/
theorem prepare_shallow
    (hb : 5 ≤ b) (ht : T.card < n)
    (hdeg : ∀ x ∉ T, 60 * b ≤ (Tᶜ.filter (H.Adj x)).card)
    (hcut : ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card → ∃ x ∈ A, ∃ y ∈ B, H.Adj x y)
    (hdom : ∀ v ∉ T, v ∉ I → ∃ w ∈ I, H.Adj v w) (hsmall : I.card < 2*b) :
    ∃ p, ReflTransGen (Jump H) Iᶜ p ∧ Ready T b b p ∧
      ∀ x ∈ p, x ∈ Iᶜ ∨ depth H T x ≤ 1 := by
  have grow (r : ℕ) (hr : r ≤ b + 1) :
      ∃ p, ReflTransGen (Jump H) Iᶜ p ∧ r + 1 ≤ (Tᶜ \ p).card ∧ pᶜ.card ≤ 2*b + r ∧
        ∀ x ∈ p, x ∈ Iᶜ ∨ depth H T x ≤ 1 := by
    induction r with
    | zero =>
      obtain ⟨p, hp, hh, hf, hkeep⟩ := first_hole hb ht hdeg hdom hsmall
      exact ⟨p, hp, card_pos.mpr hh, hf, hkeep⟩
    | succ r ih =>
      obtain ⟨p, hp, hh, hf, hkeep⟩ := ih (by omega)
      obtain ⟨q, hj, he, hq⟩ := add_hole hdeg hcut (card_pos.mp (by omega : 0 < (Tᶜ \ p).card))
        (by omega)
      have := holes_le hj
      refine ⟨q, hp.tail hj, by omega, by omega, ?_⟩
      exact fun x hx => (hq x hx).elim (hkeep x) Or.inr
  obtain ⟨p, hp, hh, hf, hkeep⟩ := grow (b + 1) le_rfl
  exact ⟨p, hp, ⟨hh, by omega⟩, hkeep⟩

/-- 確保済みの中心の空きと、今後の消去中に使える手数を同時に保証する。 -/
theorem prepare {n b : ℕ} {H : SimpleGraph (Fin n)} {T I : Finset (Fin n)}
    (hb : 5 ≤ b) (ht : T.card < n)
    (hdeg : ∀ x ∉ T, 60 * b ≤ (Tᶜ.filter (H.Adj x)).card)
    (hcut : ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card → ∃ x ∈ A, ∃ y ∈ B, H.Adj x y)
    (hI : Maximal (fun J : Finset (Fin n) => H.IsIndepSet (J : Set (Fin n))) I) :
    ∃ p, ReflTransGen (Jump H) Iᶜ p ∧ Ready T b b p := by
  have hsmall : I.card < b := by
    by_contra! h
    obtain ⟨u, hu, v, hv, huv⟩ := hcut I I h h
    exact hI.1 hu hv huv.ne huv
  obtain ⟨p,hp,hr,_⟩ := prepare_shallow hb ht hdeg hcut
    (fun _ _ hv => neighbor_in_maximal hI hv) (by omega : I.card < 2*b)
  exact ⟨p,hp,hr⟩

#print axioms prepare_shallow
#print axioms prepare

end EdgeLoss
