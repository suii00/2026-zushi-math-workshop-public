module

public import EdgeLoss.Endgame
public import EdgeLoss.Ready
public import EdgeLoss.TreeReplay

@[expose] public section

/-! Prescribing several surviving vertices in the dense part of a board.

Reserve one peg z and make many of its neighbours vacant. Choose a
Hamiltonian cycle on the other active vertices. Only after choosing
the cycle do we decide which one of its pegs must be removed.
-/

namespace EdgeLoss.DenseTarget

open SimpleGraph Finset Relation
open scoped Classical

variable {n b r : ℕ} {H : SimpleGraph (Fin n)} {p q I : Finset (Fin n)}

def Cut (H : SimpleGraph (Fin n)) (b : ℕ) : Prop :=
  ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card →
    ∃ x ∈ A, ∃ y ∈ B, H.Adj x y

def Rich (H : SimpleGraph (Fin n)) (p : Finset (Fin n)) (r : ℕ) : Prop :=
  ∀ x, r ≤ (p.filter (H.Adj x)).card

theorem Rich.weaken (h : Rich H p r) {s : ℕ} (hs : s ≤ r) : Rich H p s :=
  fun x => hs.trans (h x)

theorem Rich.outside (h : Rich H p r) (x : Fin n) (Z : Finset (Fin n))
    (hz : b + Z.card ≤ r) : b ≤ (p.filter (H.Adj x) \ Z).card := by
  have hl := (h x).trans (card_le_card_sdiff_add_card (t := Z))
  omega

theorem Rich.step (h : Rich H p r) (j : Jump H p q) : Rich H q (r-2) := by
  obtain ⟨a,c,d,_,_,_,_,_,rfl⟩ := jump_fin.mp j
  intro x
  let Y := (insert d ((p.erase a).erase c)).filter (H.Adj x)
  have sub : p.filter (H.Adj x) ⊆ insert a (insert c Y) := by
    intro v hv
    simp only [mem_filter, Y, mem_insert, mem_erase] at *
    grind
  change r - 2 ≤ Y.card
  have hu := (h x).trans (card_le_card sub)
  have h₁ := card_insert_le a (insert c Y)
  have h₂ := card_insert_le c Y
  omega

private lemma count (j : Jump H p q) : q.card + 1 = p.card ∧ qᶜ.card = pᶜ.card + 1 := by
  obtain ⟨a,c,d,ac,_,ha,hc,hd,rfl⟩ := jump_fin.mp j
  have e := mem_erase.mpr ⟨ac.ne.symm, hc⟩
  rw [card_compl, card_compl, card_insert_of_notMem (by simp [hd])]
  have := card_erase_add_one e
  have := card_erase_add_one ha
  have := card_le_univ p
  omega

/-- Fill any hole without using a member of the protected set. -/
theorem occupy (cut : Cut H b) (rich : Rich H p r)
    (room : b + I.card ≤ r) {x : Fin n} (hx : x ∉ p) :
    ∃ q, Jump H p q ∧ x ∈ q ∧ ∀ y ∈ I, y ∈ p → y ∈ q := by
  have hn := rich.outside x I room
  obtain ⟨a,ha,c,hc,ac⟩ := cut _ _ hn hn
  obtain ⟨ha,hai⟩ := mem_sdiff.mp ha
  obtain ⟨hc,hci⟩ := mem_sdiff.mp hc
  refine ⟨_,jump_fin.mpr ⟨_,_,_,ac,(mem_filter.mp hc).2.symm,(mem_filter.mp ha).1,
    (mem_filter.mp hc).1,hx,rfl⟩,mem_insert_self _ _,?_⟩
  intro y hy hp
  exact mem_insert_of_mem (mem_erase.mpr ⟨by grind,mem_erase.mpr ⟨by grind,hp⟩⟩)

private lemma cover (cut : Cut H b) (rich : Rich H p r)
    (room : b + 3 * I.card ≤ r) :
    ∃ q, ReflTransGen (Jump H) p q ∧ I ⊆ q ∧ Rich H q (r-2*I.card) ∧
      pᶜ.card ≤ qᶜ.card := by
  induction I using Finset.induction_on with
  | empty => exact ⟨p,.refl,empty_subset _,by simpa,le_rfl⟩
  | @insert x I h ih =>
    rw [card_insert_of_notMem h] at room ⊢
    obtain ⟨s,play,hs,hd,hh⟩ := ih (by omega)
    by_cases hx : x ∈ s
    · exact ⟨s,play,insert_subset hx hs,hd.weaken (by omega),hh⟩
    obtain ⟨q,hj,hq,hq'⟩ := occupy cut hd (I := I) (by omega) hx
    refine ⟨q,play.tail hj,insert_subset hq (fun y hy => hq' y hy (hs hy)),
      (hd.step hj).weaken (by omega),?_⟩
    rw [(count hj).2]
    omega

private lemma holes (cut : Cut H b) (rich : Rich H p r) (hp : 0 < pᶜ.card)
    (hi : I ⊆ p) (t : ℕ) (room : b + I.card + 2*t ≤ r) :
    ∃ q, ReflTransGen (Jump H) p q ∧ I ⊆ q ∧ Rich H q (r-2*t) ∧ t < qᶜ.card := by
  induction t with
  | zero => exact ⟨p,.refl,hi,by simpa,hp⟩
  | succ t ih =>
    obtain ⟨s,play,hs,hd,hh⟩ := ih (by omega)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < sᶜ.card by omega)
    obtain ⟨q,hj,_,hq⟩ := occupy cut hd (I := I) (by omega) (mem_compl.mp hx)
    refine ⟨q,play.tail hj,fun y hy => hq y hy (hs hy),(hd.step hj).weaken (by omega),?_⟩
    rw [(count hj).2]
    omega

/-- Exchange a hole away from z for a hole next to z. -/
private lemma reserve (cut : Cut H b) (rich : Rich H p r)
    (hi : I ⊆ p) (z : Fin n) (t : ℕ) (hh : t ≤ pᶜ.card)
    (room : b + I.card + 2*t ≤ r) :
    ∃ q, ReflTransGen (Jump H) p q ∧ I ⊆ q ∧ Rich H q (r-2*t) ∧
      pᶜ.card ≤ qᶜ.card ∧ t ≤ (qᶜ.filter (H.Adj z)).card := by
  induction t with
  | zero => exact ⟨p,.refl,hi,by simpa,le_rfl,Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨s,play,hs,hd,hc,hl⟩ := ih (by omega) (by omega)
    by_cases he : t+1 ≤ (sᶜ.filter (H.Adj z)).card
    · exact ⟨s,play,hs,hd.weaken (by omega),hc,he⟩
    obtain ⟨x,hx,hxz⟩ := exists_mem_notMem_of_card_lt_card
      (show (sᶜ.filter (H.Adj z)).card < sᶜ.card by omega)
    have nx : x ∉ s := mem_compl.mp hx
    have zx : ¬H.Adj z x := fun h => hxz (mem_filter.mpr ⟨hx,h⟩)
    have small : b + I.card ≤ r-2*t := by omega
    obtain ⟨a,ha,c,hc',ac⟩ := cut _ _ (hd.outside z I small) (hd.outside x I small)
    obtain ⟨ha,hai⟩ := mem_sdiff.mp ha
    obtain ⟨hc',hci⟩ := mem_sdiff.mp hc'
    obtain ⟨has,za⟩ := mem_filter.mp ha
    obtain ⟨hcs,xc⟩ := mem_filter.mp hc'
    let q := insert x ((s.erase a).erase c)
    have hj : Jump H s q := jump_fin.mpr ⟨_,_,_,ac,xc.symm,has,hcs,nx,rfl⟩
    refine ⟨q,play.tail hj,?_,(hd.step hj).weaken (by omega),?_,?_⟩
    · intro y hy
      exact mem_insert_of_mem (mem_erase.mpr ⟨by grind,mem_erase.mpr ⟨by grind,hs hy⟩⟩)
    · rw [(count hj).2]
      omega
    have sub : insert a (sᶜ.filter (H.Adj z)) ⊆ qᶜ.filter (H.Adj z) := by
      intro y hy
      simp only [q, mem_insert, mem_filter, mem_compl, mem_erase] at hy ⊢
      grind
    have hle := card_le_card sub
    rw [card_insert_of_notMem (by simp [has])] at hle
    omega

private lemma parity (cut : Cut H b) (rich : Rich H p r)
    (hi : I ⊆ p) (z : Fin n) (room : b + I.card ≤ r) (m : ℕ)
    (hh : b+1 ≤ (pᶜ.filter (H.Adj z)).card) :
    ∃ q, ReflTransGen (Jump H) p q ∧ I ⊆ q ∧ Rich H q (r-2) ∧
      b ≤ (qᶜ.filter (H.Adj z)).card ∧ q.card % 2 = m % 2 := by
  by_cases h : p.card % 2 = m % 2
  · exact ⟨p,.refl,hi,rich.weaken (by omega),by omega,h⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (pᶜ.filter (H.Adj z)).card by omega)
  obtain ⟨q,hj,_,hq⟩ := occupy cut rich room (mem_compl.mp (mem_filter.mp hx).1)
  refine ⟨q,.single hj,fun y hy => hq y hy (hi hy),rich.step hj,?_,?_⟩
  · obtain ⟨a,c,d,_,_,_,_,_,rfl⟩ := jump_fin.mp hj
    have sub : pᶜ.filter (H.Adj z) ⊆ insert d
        ((insert d ((p.erase a).erase c))ᶜ.filter (H.Adj z)) := by
      intro y hy
      simp only [mem_insert,mem_filter,mem_compl,mem_erase] at hy ⊢
      grind
    have hu := (card_le_card sub).trans (card_insert_le _ _)
    omega
  · have := (count hj).1
    omega

/-- Disable all jumps touching a protected vertex. -/
private def away (H : SimpleGraph (Fin n)) (I : Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj x y := H.Adj x y ∧ x ∉ I ∧ y ∉ I
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private lemma protect (play : ReflTransGen (Jump (away H I)) p q) :
    ReflTransGen (Jump H) (p ∪ I) (q ∪ I) := by
  induction play with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨a,c,d,ac,cd,ha,hc,hd,rfl⟩ := jump_fin.mp step
    have na := ac.2.1
    have nc := ac.2.2
    refine ih.tail (jump_fin.mpr ⟨_,_,_,ac.1,cd.1,mem_union_left _ ha,
      mem_union_left _ hc,by simp [hd,cd.2.2],?_⟩)
    ext v
    simp only [mem_union,mem_insert,mem_erase]
    grind

private lemma separate (cut : Cut H b) (small : I.card ≤ b) : Cut (away H I) (2*b) := by
  intro A B ha hb
  have ha' := card_le_card_sdiff_add_card (s := A) (t := I)
  have hb' := card_le_card_sdiff_add_card (s := B) (t := I)
  obtain ⟨u,hu,v,hv,e⟩ := cut (A \ I) (B \ I) (by omega) (by omega)
  obtain ⟨hu,nu⟩ := mem_sdiff.mp hu
  obtain ⟨hv,nv⟩ := mem_sdiff.mp hv
  exact ⟨u,hu,v,hv,e,nu,nv⟩

/-- On the even occupied set Y one prescribed removal suffices to
finish at v. The choice of the removal comes after finding the cycle. -/
private lemma locate {Y : Finset (Fin n)} {v : Fin n} (hb : 0 < b) (cut : Cut H b)
    (deg : ∀ y ∈ Y, 20*b ≤ (Y.filter (H.Adj y)).card)
    (hv : v ∈ Y) (even : Y.card % 2 = 0) :
    ∃ x ∈ Y, ReflTransGen (Jump H) (Y.erase x) {v} := by
  obtain ⟨l,hn,he,hc⟩ := hamiltonian hb hv deg cut
  have len : (v :: l).length = Y.card :=
    (List.toFinset_card_of_nodup hn).symm.trans (congrArg Finset.card he)
  have size := (deg v hv).trans (card_filter_le _ _)
  match l with
  | [] | [_] | [_,_] => simp at len; omega
  | j :: k :: x :: t =>
    have rot : List.IsRotated (v :: j :: k :: x :: t) (x :: (t ++ [v,j,k])) :=
      List.isRotated_append (l := [v,j,k]) (l' := x :: t)
    have hn' := rot.perm.nodup hn
    have hc' : (x :: (t ++ [v,j,k,x])).IsChain H.Adj := by
      have hc₀ : Cycle.Chain H.Adj (v :: j :: k :: x :: t) := by
        rwa [Cycle.chain_coe_cons]
      have hc₁ : Cycle.Chain H.Adj (x :: (t ++ [v,j,k])) := by
        rwa [← Cycle.coe_eq_coe.mpr rot]
      simpa [Cycle.chain_coe_cons] using hc₁
    have ht : (x :: (t ++ [v,j,k])).toFinset = Y := by
      ext u
      rw [← he, List.mem_toFinset, List.mem_toFinset]
      exact rot.mem_iff.symm
    refine ⟨x, ht ▸ List.mem_toFinset.mpr List.mem_cons_self, ?_⟩
    rw [← ht, List.toFinset_cons, erase_insert (mt List.mem_toFinset.mp hn'.notMem)]
    simp at len
    exact solve_even_cycle_at hn' (by omega) hc'

private lemma remove_pair (cut : Cut H b) {z x : Fin n} (hz : z ∈ p)
    (hx : x ∈ p.erase z) (rich : Rich H p r) (room : b+1 ≤ r)
    (stock : b ≤ (pᶜ.filter (H.Adj z)).card) :
    ReflTransGen (Jump H) p ((p.erase z).erase x) := by
  have h := rich.outside (b := b) x {z} (by simpa)
  obtain ⟨w,hw,u,hu,wu⟩ := cut _ _ h stock
  obtain ⟨hw, nw⟩ := mem_sdiff.mp hw
  obtain ⟨hw,xw⟩ := mem_filter.mp hw
  obtain ⟨hu,zu⟩ := mem_filter.mp hu
  have up := mem_compl.mp hu
  obtain ⟨xz,hx⟩ := mem_erase.mp hx
  have wz : w ≠ z := mt mem_singleton.mpr nw
  let q := insert u ((p.erase x).erase w)
  have hj : Jump H p q := jump_fin.mpr ⟨_,_,_,xw,wu,hx,hw,up,rfl⟩
  refine (ReflTransGen.single hj).tail (jump_fin.mpr ⟨_,_,_,zu,wu.symm,?_,
    mem_insert_self _ _,?_,?_⟩)
  · simp [q,hz,xz.symm,wz.symm]
  · simp [q,wu.ne]
  · ext y
    simp only [q,mem_insert,mem_erase]
    grind

private lemma complete (hb : 1 ≤ b) (cut : Cut H b)
    (rich : Rich H p r) (room : 40*b + I.card + 1 ≤ r) (small : I.card ≤ b)
    {z v : Fin n} (hz : z ∈ p) (nz : z ∉ I) (hv : v ∈ p) (nv : v ∉ I)
    (vz : v ≠ z) (hi : I ⊆ p)
    (stock : b ≤ (pᶜ.filter (H.Adj z)).card) (odd : p.card % 2 = (I.card+1) % 2) :
    ReflTransGen (Jump H) p (insert v I) := by
  let Y := p \ insert z I
  have sub := insert_subset hz hi
  have hvY : v ∈ Y := by simp [Y,hv,vz,nv]
  have even : Y.card % 2 = 0 := by
    have cnt := card_sdiff_add_card_eq_card sub
    rw [card_insert_of_notMem nz] at cnt
    unfold Y
    omega
  have deg : ∀ y ∈ Y, 20*(2*b) ≤ (Y.filter ((away H I).Adj y)).card := by
    intro y hy
    have hy' : y ∉ I := by simp [Y] at hy; exact hy.2.2
    have big := rich.outside (b := 20*(2*b)) y (insert z I)
      (by rw [card_insert_of_notMem nz]; omega)
    apply big.trans
    apply card_le_card
    intro w hw
    simp [Y, away,hy'] at hw ⊢
    grind
  obtain ⟨x,hx,play⟩ := locate (by omega : 0 < 2*b) (separate cut small) deg hvY even
  have hxp : x ∈ p.erase z := by simp [Y] at hx; simp [hx]
  have eq : (p.erase z).erase x = Y.erase x ∪ I := by
    have nx : x ∉ I := by simp [Y] at hx; exact hx.2.2
    ext w
    simp only [Y,mem_union,mem_erase,mem_sdiff,mem_insert]
    grind
  have first := remove_pair cut hz hxp rich (by omega) stock
  rw [eq] at first
  simpa using first.trans (protect play)

/-- Any nonempty target of size at most b. Only the current occupied
neighbourhoods enter the degree hypothesis. The initial hole and
the target may be anywhere. -/
theorem finish (hb : 1 ≤ b) (cut : Cut H b) (rich : Rich H p (60*b))
    (hh : 0 < pᶜ.card) (ne : I.Nonempty) (small : I.card ≤ b) :
    ReflTransGen (Jump H) p I := by
  obtain ⟨v,hv⟩ := ne
  obtain ⟨p₁,a,hi₁,hd₁,hp₁⟩ := cover cut rich (I := I) (by omega)
  have size := (hd₁ v).trans (card_filter_le _ _)
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card (show I.card < p₁.card by omega)
  have vz : v ≠ z := by grind
  have hi := insert_subset hz hi₁
  have sz : (insert z I).card = I.card + 1 := card_insert_of_notMem nz
  obtain ⟨p₂,c,hi₂,hd₂,hp₂⟩ := holes cut hd₁ (by omega) hi (b+1) (by omega)
  obtain ⟨p₃,d,hi₃,hd₃,_,stock⟩ :=
    reserve cut hd₂ hi₂ z (b+1) (by omega) (by omega)
  obtain ⟨q,e,hq,hd',stock',odd⟩ := parity cut hd₃ hi₃ z (by omega)
    ((I.erase v).card+1) stock
  obtain ⟨hz',hi'⟩ := insert_subset_iff.mp hq
  have hu := card_le_card (erase_subset v I)
  have fin := complete (I := I.erase v) hb cut hd' (by omega) (by omega) hz'
    (by simp [nz]) (hi' hv) (notMem_erase _ _) vz ((erase_subset _ _).trans hi')
    stock' odd
  rw [insert_erase hv] at fin
  exact (((a.trans c).trans d).trans e).trans fin


/-! ## Preparing one request in the dense board -/

private lemma empty_site (cut : Cut H b) (rich : Rich H p r)
    (vacant : b ≤ pᶜ.card) (room : b+I.card ≤ r) {x : Fin n}
    (hx : x ∈ p) (nx : x ∉ I) :
    ∃ q, Jump H p q ∧ x ∉ q ∧ ∀ y ∈ I, y ∈ p → y ∈ q := by
  obtain ⟨a,ha,c,hc,ac⟩ := cut _ _ (rich.outside x I room) vacant
  obtain ⟨ha,nai⟩ := mem_sdiff.mp ha
  obtain ⟨ha,xa⟩ := mem_filter.mp ha
  have nc := mem_compl.mp hc
  refine ⟨_,jump_fin.mpr ⟨_,_,_,xa,ac,hx,ha,nc,rfl⟩,?_,?_⟩
  · simp [show x ≠ c by grind]
  · intro y hy h
    exact mem_insert_of_mem (mem_erase.mpr ⟨by grind,mem_erase.mpr ⟨by grind,h⟩⟩)

private lemma ensure (cut : Cut H b) (rich : Rich H p r)
    (hr : b ≤ r) (x : Fin n) :
    ∃ q, ReflTransGen (Jump H) p q ∧ x ∈ q ∧ Rich H q (r-2) ∧ pᶜ.card ≤ qᶜ.card := by
  by_cases hx : x ∈ p
  · exact ⟨p,.refl,hx,rich.weaken (by omega),le_rfl⟩
  obtain ⟨q,h,hx,_⟩ := occupy cut rich (I := ∅) (by simpa) hx
  exact ⟨q,.single h,hx,rich.step h,by rw [(count h).2]; omega⟩

private lemma clear_site (cut : Cut H b) (rich : Rich H p r)
    (vacant : b ≤ pᶜ.card) (room : b+I.card ≤ r) {x : Fin n} (nx : x ∉ I) :
    ∃ q, ReflTransGen (Jump H) p q ∧ x ∉ q ∧ Rich H q (r-2) ∧
      pᶜ.card ≤ qᶜ.card ∧ ∀ y ∈ I, y ∈ p → y ∈ q := by
  by_cases hx : x ∈ p
  · obtain ⟨q,h,nn,keep⟩ := empty_site cut rich vacant room hx nx
    exact ⟨q,.single h,nn,rich.step h,by rw [(count h).2]; omega,keep⟩
  exact ⟨p,.refl,hx,rich.weaken (by omega),le_rfl,by simp⟩

open Sum TreeWords TreeReplay
variable {V : Type} {G : SimpleGraph (V ⊕ Fin n)} {x : V}

private lemma used (rich : Rich H p r) (sub : ∃ a c : Fin n, (p.erase a).erase c ⊆ q)
    (add : ∃ d : Fin n, q ⊆ insert d p) :
    Rich H q (r-2) ∧ pᶜ.card ≤ qᶜ.card+1 := by
  obtain ⟨a,c,sub⟩ := sub
  obtain ⟨d,add⟩ := add
  constructor
  · intro v
    have le : p.filter (H.Adj v) ⊆ insert a (insert c (q.filter (H.Adj v))) := by
      intro y hy
      simp only [mem_insert,mem_filter,subset_iff,mem_erase] at sub hy ⊢
      grind
    have upper := (rich v).trans (card_le_card le)
    have := card_insert_le a (insert c (q.filter (H.Adj v)))
    have := card_insert_le c (q.filter (H.Adj v))
    omega
  · have := (card_le_card add).trans (card_insert_le d p)
    rw [card_compl,card_compl]
    omega

private lemma provide (cut : Cut (G.comap inr) b) (rich : Rich (G.comap inr) p r)
    (vacant : b ≤ pᶜ.card) (room : b + 5 ≤ r)
    {a : Fin n} (edge : G.Adj (inl x) (inr a)) (l : Letter) :
    ∃ s q, ReflTransGen (Jump (G.comap inr)) p s ∧ Provide G x l s q ∧
      Rich (G.comap inr) q (r-6) ∧ pᶜ.card ≤ qᶜ.card+1 := by
  obtain ⟨s,path,ha,hd,hh⟩ := ensure cut rich (by omega) a
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (s.filter ((G.comap inr).Adj a)).card from
    lt_of_lt_of_le (by omega) (hd _))
  obtain ⟨hc,ac⟩ := mem_filter.mp hc
  cases l with
  | F =>
    have keep := used (hd.weaken (s := r-4) (by omega))
      (q := (s.erase c).erase a) ⟨c,a,Subset.rfl⟩
      ⟨a,by intro j hj; simp at hj; simp [hj]⟩
    exact ⟨s,_,path,.fill edge ac ha hc,by simpa [Nat.sub_sub] using keep.1,hh.trans keep.2⟩
  | S =>
    have keep := used (hd.weaken (s := r-4) (by omega))
      (q := s.erase a) ⟨a,a,erase_subset _ _⟩ ⟨a,(erase_subset _ _).trans (subset_insert _ _)⟩
    exact ⟨s,_,path,.send edge ha,by simpa [Nat.sub_sub] using keep.1,hh.trans keep.2⟩
  | E =>
    obtain ⟨t,more,nn,hd',hh',keepa⟩ := clear_site cut hd (vacant.trans hh)
      (show b + ({a} : Finset (Fin n)).card ≤ r-2 by simp; omega)
      (show c ∉ ({a} : Finset (Fin n)) by simp [ac.ne.symm])
    have keep := used hd' (q := insert c (t.erase a))
      ⟨a,a,(erase_subset _ _).trans (subset_insert _ _)⟩ ⟨c,by intro j hj; simp at hj ⊢; grind⟩
    exact ⟨t,_,path.trans more,.emit edge ac (keepa _ (mem_singleton_self _) ha) nn,
      by simpa [Nat.sub_sub] using keep.1,(hh.trans hh').trans keep.2⟩
  | R =>
    obtain ⟨t,first,nn,hd',hh',_⟩ := clear_site cut rich vacant
      (show b + (∅ : Finset (Fin n)).card ≤ r by simp; omega) (notMem_empty a)
    have keep := used (hd'.weaken (s := r-4) (by omega)) (q := insert a t)
      ⟨a,a,((erase_subset _ _).trans (erase_subset _ _)).trans (subset_insert _ _)⟩
      ⟨a,Subset.rfl⟩
    exact ⟨t,_,first,.receive edge nn,by simpa [Nat.sub_sub] using keep.1,hh'.trans keep.2⟩

/-- Requests may address different exterior contacts. -/
def Schedule (G : SimpleGraph (V ⊕ Fin n)) (I : Finset (Fin n)) :
    Finset (Fin n) → List (V × Letter) → Prop
  | S, [] => ReflTransGen (Jump (G.comap inr)) S I
  | S, (x,l) :: w => ∃ U U', ReflTransGen (Jump (G.comap inr)) S U ∧
      Provide G x l U U' ∧ Schedule G I U' w

private lemma before {w : List (V × Letter)}
    (path : ReflTransGen (Jump (G.comap inr)) p q)
    (rest : Schedule G I q w) : Schedule G I p w := by
  cases w with
  | nil => exact path.trans rest
  | cons t w =>
    obtain ⟨u,v,a,b,c⟩ := rest
    exact ⟨u,v,path.trans a,b,c⟩

private lemma serve (hb : 1 ≤ b) (cut : Cut (G.comap inr) b)
    (ne : I.Nonempty) (small : I.card ≤ b) (w : List (V × Letter))
    (access : ∀ t ∈ w, ∃ a, G.Adj (inl t.1) (inr a))
    (rich : Rich (G.comap inr) p (60*b + 6*w.length))
    (vacant : b+w.length ≤ pᶜ.card) :
    Schedule G I p w := by
  induction w generalizing p with
  | nil =>
    simp only [List.length_nil,mul_zero,add_zero] at rich vacant
    exact finish hb cut rich (by omega) ne small
  | cons t w ih =>
    obtain ⟨x,l⟩ := t
    obtain ⟨a,edge⟩ := access _ List.mem_cons_self
    simp only [List.length_cons] at rich vacant
    obtain ⟨s,q,path,h,hd,hh⟩ := provide cut rich (by omega) (by omega) edge l
    exact ⟨s,q,path,h,ih (fun t ht => access t (List.mem_cons_of_mem _ ht))
      (hd.weaken (by omega)) (by omega)⟩

/-- Supply an arbitrary short list from one prescribed initial hole.
Only the number of requests, not their order or type, is bounded. -/
theorem schedule (hb : 1 ≤ b) (cut : Cut (G.comap inr) b)
    (deg : Rich (G.comap inr) univ (80*b))
    (ne : I.Nonempty) (small : I.card ≤ b) (w : List (V × Letter))
    (hw : w.length ≤ b) (access : ∀ t ∈ w, ∃ a, G.Adj (inl t.1) (inr a))
    (h : Fin n) : Schedule G I (univ.erase h) w := by
  have rich : Rich (G.comap inr) (univ.erase h) (80*b-1) := by
    intro x
    have big := deg.outside (b := 80*b-1) x {h} (by simp; omega)
    refine big.trans (card_le_card ?_)
    intro y hy
    simp at hy ⊢
    grind
  have hh : 0 < (univ.erase h)ᶜ.card := card_pos.mpr ⟨h,by simp⟩
  obtain ⟨q,path,_,hd,ha⟩ := holes cut rich hh (empty_subset _) (2*b) (by simp; omega)
  exact before path (serve hb cut ne small w access (hd.weaken (by omega)) (by omega))

private lemma single (w : Word) (ok : Schedule G I p (w.map (fun l => (x,l)))) :
    Supply G x I p w := by
  induction w generalizing p with
  | nil => exact ok
  | cons l w ih =>
    obtain ⟨s,t,h,a,rest⟩ := ok
    exact ⟨s,t,h,a,ih rest⟩

/-- Direct interface to the local play certificates in TreeReplay. -/
theorem supply (hb : 1 ≤ b) (cut : Cut (G.comap inr) b)
    (deg : Rich (G.comap inr) univ (80*b)) (ne : I.Nonempty) (small : I.card ≤ b)
    (w : Word) (hw : w.length ≤ b) (access : ∃ a, G.Adj (inl x) (inr a))
    (h : Fin n) : Supply G x I (univ.erase h) w := by
  apply single
  refine schedule hb cut deg ne small _ (by simpa) ?_ _
  intro t ht
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp ht
  exact access

end EdgeLoss.DenseTarget
