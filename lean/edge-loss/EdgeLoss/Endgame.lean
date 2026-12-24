module

public import EdgeLoss.Terminal
public import EdgeLoss.Hamiltonian

@[expose] public section

/-!
# Finishing on a Hamiltonian subset

On the even cycle, consume consecutive pairs towards the initial hole.
The last vertex then jumps over that hole's replacement. The remaining
alternating pegs give a sweep in the other direction.
-/

namespace EdgeLoss
open Finset Relation
open scoped Classical

variable {n b : ℕ} {H : SimpleGraph (Fin n)} {T p : Finset (Fin n)}

private theorem cycle_jump {x y z : Fin n} {s : Finset (Fin n)}
    (a : H.Adj x y) (b : H.Adj y z) (ne : x ≠ z)
    (hx : x ∉ s) (hy : y ∉ s) (hz : z ∉ s) :
    Jump H (insert x (insert y s)) (insert z s) := by
  refine ⟨x, y, z, a, b, by simp, by simp, by simp [ne.symm, b.ne.symm, hz], ?_⟩
  ext v
  simp only [mem_insert, mem_erase]
  grind

/-- For an odd tail, the first sweep leaves its final vertex `z` and
some alternating pegs `E`. A peg at the predecessor `a` then suffices
to sweep through `E`. The first sweep can preserve any disjoint set `s`. -/
private theorem sweep {a h r : Fin n} {l : List (Fin n)} {s : Finset (Fin n)}
    (hn : (h :: l).Nodup) (hop : l.length % 2 = 1) (hc : (h :: (l ++ [r])).IsChain H.Adj)
    (ha : a ∉ h :: l) (he : H.Adj a h) (hs : ∀ v ∈ h :: l, v ∉ s) :
    ∃ z ∈ l, ∃ E : Finset (Fin n), E ⊆ (h :: l).toFinset ∧ z ∉ E ∧ H.Adj z r ∧
      ReflTransGen (Jump H) (s ∪ l.toFinset) (insert z (s ∪ E)) ∧
      ∃ v, ReflTransGen (Jump H) (insert a E) {v} ∧
        ∀ (t : List (Fin n)) (i j k : Fin n), a :: h :: l = t ++ [i,j,k] → v = i := by
  induction l using List.twoStepInduction generalizing a h s with
  | nil => simp at hop
  | singleton z =>
    refine ⟨z, by simp, ∅, empty_subset _, notMem_empty _, hc.of_cons.rel, ?_, a, .refl, ?_⟩
    · simpa using (ReflTransGen.refl : ReflTransGen (Jump H) (insert z s) (insert z s))
    · intro t i j k ht
      have len := congrArg List.length ht
      simp at len
      subst t
      exact (List.cons.inj ht).1
  | cons_cons x y l ih _ =>
    have hxy := hc.of_cons.rel
    have hhx := hc.rel
    have hchain : (y :: (l ++ [r])).IsChain H.Adj := hc.of_cons.of_cons
    simp only [List.length_cons] at hop
    have hnod : (y :: l).Nodup := hn.tail.tail
    have hxx : x ∉ y :: l := hn.tail.notMem
    have hhh := hn.notMem
    rw [List.mem_cons, not_or] at hhh
    rw [List.mem_cons, not_or, List.mem_cons, not_or] at ha
    have hkeep : ∀ v ∈ y :: l, v ∉ insert h s := by
      intro v hv
      have hv' : v ≠ h := by rintro rfl; exact hhh.2 hv
      simp [hv', hs v (by simp [hv])]
    obtain ⟨z, hz, E, hE, hze, hzr, first, v, last, endAt⟩ :=
      ih hnod (by omega) hchain hxx hxy hkeep
    have hxE : x ∉ E := fun h => hxx (List.mem_toFinset.mp (hE h))
    have hhE : h ∉ E := fun e => hhh.2 (List.mem_toFinset.mp (hE e))
    have haE : a ∉ E := fun e => ha.2.2 (List.mem_toFinset.mp (hE e))
    refine ⟨z, by simp [hz], insert h E, ?_, ?_, hzr, ?_, v, ?_, ?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simp
      · have := List.mem_toFinset.mp (hE hu)
        exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this))
    · have hzh : z ≠ h := by rintro rfl; exact hhh.2 (by simp [hz])
      simp [hzh, hze]
    · have hy : y ∉ s ∪ l.toFinset := by simp [hs y (by simp), hnod.notMem]
      have hx : x ∉ s ∪ l.toFinset := by
        simp only [List.mem_cons, not_or] at hxx
        simp [hs x (by simp), hxx.2]
      have hh : h ∉ s ∪ l.toFinset := by
        simp only [List.mem_cons, not_or] at hhh
        simp [hs h (by simp), hhh.2.2]
      simp only [List.toFinset_cons, union_insert]
      rw [insert_comm x y]
      rw [insert_union, insert_union] at first
      exact first.head (cycle_jump hxy.symm hhx.symm (by rintro rfl; exact hhh.2 (by simp)) hy hx hh)
    · exact last.head (cycle_jump he hhx ha.2.1 haE hhE hxE)

    · intro t i j k ht
      have len := congrArg List.length ht
      simp only [List.length_cons, List.length_append, List.length_nil] at len
      match t with
      | [] | [_] => simp only [List.length_cons,List.length_nil] at len; omega
      | _ :: _ :: r => exact endAt r i j k (List.cons.inj (List.cons.inj ht).2).2

/-- An even cycle of size at least four can be reduced to one peg
starting with the hole at the head. Chords need not be absent. -/
private theorem cycle_finish {h : Fin n} {l : List (Fin n)} (hn : (h :: l).Nodup)
    (hop : l.length % 2 = 1) (hl : 3 ≤ l.length)
    (hc : (h :: (l ++ [h])).IsChain H.Adj) :
    ∃ v, ReflTransGen (Jump H) l.toFinset {v} ∧
      ∀ (t : List (Fin n)) (i j k : Fin n), l = t ++ [i,j,k] → v = i := by
  match l with
  | [] => simp at hl
  | [_] => simp at hl
  | x :: y :: t =>
    have hxy := hc.of_cons.rel
    have hhx := hc.rel
    have hchain : (y :: (t ++ [h])).IsChain H.Adj := hc.of_cons.of_cons
    have hx : x ∉ y :: t := hn.tail.notMem
    have hy : y ∉ t := hn.tail.tail.notMem
    have hh := hn.notMem
    rw [List.mem_cons, not_or] at hh
    have hs : ∀ v ∈ y :: t, v ∉ ({h} : Finset (Fin n)) := by
      intro v hv
      rw [mem_singleton]
      rintro rfl
      exact hh.2 hv
    simp only [List.length_cons] at hop
    obtain ⟨z, hz, E, hE, hze, hzh, first, v, last, endAt⟩ :=
      sweep hn.tail.tail (by omega) hchain hx hxy hs
    have hxE : x ∉ E := fun e => hx (List.mem_toFinset.mp (hE e))
    have hhE : h ∉ E := fun e => hh.2 (List.mem_toFinset.mp (hE e))
    simp only [List.mem_cons, not_or] at hx hh
    have hzx : z ≠ x := by rintro rfl; exact hx.2 hz
    have start := cycle_jump (s := t.toFinset) hxy.symm hhx.symm (Ne.symm hh.2.1)
      (by simpa using hy) (by simpa using hx.2) (by simpa using hh.2.2)
    have close := cycle_jump hzh hhx hzx hze hhE hxE
    simp only [singleton_union] at first
    simp only [List.toFinset_cons]
    rw [insert_comm x y]
    exact ⟨v, ((first.head start).tail close).trans last, endAt⟩

/-- With a chosen orientation, the last peg lands three edges before the hole.
Only the indicated cycle edges are required. -/
theorem solve_even_cycle_at {h i j k : Fin n} {t : List (Fin n)}
    (hn : (h :: (t ++ [i,j,k])).Nodup) (ht : t.length % 2 = 0)
    (hc : (h :: (t ++ [i,j,k,h])).IsChain H.Adj) :
    ReflTransGen (Jump H) (t ++ [i,j,k]).toFinset {i} := by
  obtain ⟨v, path, loc⟩ := cycle_finish (H := H) hn (by simp; omega) (by simp) (by simpa using hc)
  rwa [loc t i j k rfl] at path

theorem solve_even_cycle {h : Fin n} {l : List (Fin n)} (hn : (h :: l).Nodup)
    (hop : l.length % 2 = 1) (hl : 3 ≤ l.length)
    (hc : (h :: (l ++ [h])).IsChain H.Adj) :
    ∃ v, ReflTransGen (Jump H) l.toFinset {v} := by
  obtain ⟨v, path, _⟩ := cycle_finish hn hop hl hc
  exact ⟨v,path⟩

#print axioms solve_even_cycle_at

private theorem retained_degree {s : Finset (Fin n)} {x : Fin n}
    (hfew : sᶜ.card ≤ 5 * b + 1)
    (hd : 60 * b ≤ (Tᶜ.filter (H.Adj x)).card) :
    20 * b ≤ (s.filter (H.Adj x)).card := by
  have hs : Tᶜ.filter (H.Adj x) ⊆ s.filter (H.Adj x) ∪ sᶜ := by
    intro v hv
    by_cases hm : v ∈ s
    · exact mem_union_left _ (mem_filter.mpr ⟨hm, (mem_filter.mp hv).2⟩)
    · exact mem_union_right _ (mem_compl.mpr hm)
  have := (hd.trans (card_le_card hs)).trans (card_union_le _ _)
  omega

/-- Ignore all but one hole in the remaining core. If the retained
order is odd, a single jump fills that hole. Ignore its source and
apply the even-cycle argument with the jumped vertex as the new hole. -/
theorem endgame (hb : 5 ≤ b) (_ht : T.card < n)
    (hdeg : ∀ x ∉ T, 60 * b ≤ (Tᶜ.filter (H.Adj x)).card)
    (hcut : ∀ A B : Finset (Fin n), b ≤ A.card → b ≤ B.card → ∃ x ∈ A, ∃ y ∈ B, H.Adj x y)
    (hp : Disjoint p T) (hfew : pᶜ.card ≤ 5 * b) (hh : ∃ x, x ∉ T ∧ x ∉ p) :
    ∃ v, ReflTransGen (Jump H) p {v} := by
  have even (q : Finset (Fin n)) (h : Fin n) (ht : h ∉ T) (hx : h ∉ q)
      (hq : Disjoint q T) (hf : qᶜ.card ≤ 5 * b + 1) (ho : q.card % 2 = 1) :
      ∃ v, ReflTransGen (Jump H) q {v} := by
    let Y := insert h q
    have hy : h ∈ Y := mem_insert_self _ _
    have hret : Yᶜ.card ≤ 5 * b + 1 := by
      refine le_trans (card_le_card ?_) hf
      exact compl_subset_compl.mpr (subset_insert _ _)
    have hydeg (v) (hv : v ∈ Y) : 20 * b ≤ (Y.filter (H.Adj v)).card := by
      have hvt : v ∉ T := by
        rcases mem_insert.mp hv with rfl | hv
        · exact ht
        · exact disjoint_left.mp hq hv
      exact retained_degree hret (hdeg v hvt)
    obtain ⟨l, hn, he, hc⟩ := hamiltonian (by omega) hy hydeg hcut
    have hl : l.toFinset = q := by
      have he' := congrArg (fun u : Finset (Fin n) => u.erase h) he
      simpa [Y, hx, hn.notMem] using he'
    have hlen : l.length = q.card := (List.toFinset_card_of_nodup hn.tail).symm.trans
      (congrArg Finset.card hl)
    have hsize := (hydeg h hy).trans (card_filter_le _ _)
    rw [show Y.card = q.card + 1 by exact card_insert_of_notMem hx] at hsize
    rw [← hl]
    exact solve_even_cycle hn (by omega) (by omega) hc
  obtain ⟨h, ht, hx⟩ := hh
  by_cases ho : p.card % 2 = 1
  · exact even p h ht hx hp (by omega) ho
  let A := p.filter (H.Adj h)
  have ha : b ≤ A.card := by
    have hd := retained_degree (s := p) (by omega) (hdeg h ht)
    exact le_trans (by omega) hd
  obtain ⟨u, hu, v, hv, huv⟩ := hcut A A ha ha
  obtain ⟨hu', _⟩ := mem_filter.mp hu
  obtain ⟨hv', hhv⟩ := mem_filter.mp hv
  let q := insert h ((p.erase u).erase v)
  have hj : Jump H p q := by
    refine ⟨u, v, h, huv, hhv.symm, hu', hv', hx, ?_⟩
    ext
    simp [q]
  have hvu : v ∈ p.erase u := mem_erase.mpr ⟨huv.ne.symm, hv'⟩
  have hsize : q.card = p.card - 1 := by
    unfold q
    rw [card_insert_of_notMem (by simp [hx]), card_erase_of_mem hvu, card_erase_of_mem hu']
    have hs := ha.trans (card_filter_le _ _)
    omega
  have hq : Disjoint q T := by
    refine disjoint_insert_left.mpr ⟨ht, hp.mono_left ?_⟩
    exact (erase_subset _ _).trans (erase_subset _ _)
  have hvq : v ∉ q := by simp [q, hhv.ne.symm]
  have hf : qᶜ.card ≤ 5 * b + 1 := by
    rw [card_compl] at hfew ⊢
    omega
  have hs := ha.trans (card_filter_le _ _)
  obtain ⟨v', rest⟩ := even q v (disjoint_left.mp hp hv') hvq hq hf (by omega)
  exact ⟨v', rest.head hj⟩

#print axioms solve_even_cycle
#print axioms endgame

end EdgeLoss
