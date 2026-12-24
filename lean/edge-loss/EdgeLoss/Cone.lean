module

public import EdgeLoss.MatchNumber
public import EdgeLoss.TwoWeights

@[expose] public section

/-!
# Reachability from a cone over an arbitrary graph

All spare vertices are adjacent to the connector, but among the spares
anything is allowed. Besides the ordinary Fibonacci weight, count a
maximum matching on the occupied spares and the shifted Fibonacci weight
on the path. This second invariant is not a sum of vertex weights.
-/

namespace EdgeLoss.Delivery
open SimpleGraph Finset Relation Nat
open scoped Classical
noncomputable section

variable {Q : Type} {r t : ℕ} {H : SimpleGraph (Vertex Q r)}
  {p q : Finset (Vertex Q r)} {x y z : Vertex Q r}

def spares (p : Finset (Vertex Q r)) := p.filter fun x => level x = 0

def reserve (H : SimpleGraph (Vertex Q r)) (p : Finset (Vertex Q r)) : ℕ :=
  matchNum H (spares p) + ∑ x ∈ p, fib (level x)

structure Cone (H : SimpleGraph (Vertex Q r)) : Prop where
  sub : H ≤ board Q r
  path : ∀ x y, level y = level x + 1 → H.Adj x y

private lemma shift {a b c : ℕ} (h : b ≤ a+1) (h' : c ≤ b+1)
    (ho : 0 < a ∨ 0 < b) : fib c ≤ fib a + fib b := by
  have hv := fib_mono h'
  cases b with
  | zero =>
    have := fib_mono (show 1 ≤ a by omega)
    simp at hv this
    omega
  | succ b =>
    rw [fib_add_two] at hv
    exact hv.trans (Nat.add_le_add_right (fib_mono (by omega)) _)

/-- A jump consuming two spares frees an edge of the old matching
problem, even if neither endpoint was used by a chosen maximum matching. -/
theorem reserve_jump (hs : H ≤ board Q r) (hj : Jump H p q) :
    reserve H q ≤ reserve H p := by
  obtain ⟨a,b,c,e,f,ha,hb,hc,hq⟩ := hj
  have eq : q = insert c ((p.erase a).erase b) := by rw [hq]; ext; simp
  have hw := (jump_weight (fun x => fib (level x)) e.ne ha hb hc eq).1
  let S := ((spares p).erase a).erase b
  have hm : S ⊆ spares p := (erase_subset _ _).trans (erase_subset _ _)
  have h₁ := match_mono H hm
  have h₂ : matchNum H (spares q) ≤ matchNum H S + 1 := by
    refine (match_erase H _ c).trans (Nat.add_le_add_right (match_mono H ?_) _)
    intro x
    simp only [eq,spares,S,mem_erase,mem_filter,mem_insert]
    tauto
  have h₃ (hn : level c ≠ 0) : matchNum H (spares q) ≤ matchNum H S := by
    apply match_mono
    intro x
    simp only [eq,spares,S,mem_erase,mem_filter,mem_insert]
    grind
  unfold reserve
  have hf := (hs f).2.2
  by_cases both : level a = 0 ∧ level b = 0
  · have hm' : insert a (insert b S) ⊆ spares p :=
      insert_subset (mem_filter.mpr ⟨ha,both.1⟩)
        (insert_subset (mem_filter.mpr ⟨hb,both.2⟩) hm)
    have := (match_add (S := S) e (by simp [S]) (by simp [S])).trans (match_mono H hm')
    have hu := fib_mono (show level c ≤ 1 by omega)
    simp only [both.1,both.2,fib_zero] at hw
    rw [fib_one] at hu
    by_cases hc' : level c = 0
    · rw [hc',fib_zero] at hw
      omega
    have := h₃ hc'
    omega
  have hu := shift (hs e).2.2 hf (by omega)
  by_cases hc' : level c = 0
  · have hp : 1 ≤ fib (level a) + fib (level b) := by
      rcases (show 0 < level a ∨ 0 < level b by omega) with a | b
      · have := fib_mono a; simp only [fib_one] at this; omega
      · have := fib_mono b; simp only [fib_one] at this; omega
    rw [hc',fib_zero] at hw
    omega
  have := h₃ hc'
  omega

lemma withdraw_reserve (H : SimpleGraph (Vertex Q r)) (q : Finset (Vertex Q r))
    (ht : target Q r ∈ q) :
    reserve H (q.erase (target Q r)) + fib (r+1) = reserve H q := by
  have he : spares (q.erase (target Q r)) = spares q := by
    ext x
    simp only [spares,mem_filter,mem_erase]
    have : level (target Q r) = r + 1 := rfl
    grind
  unfold reserve
  rw [he,add_assoc]
  exact congrArg (_ + ·) (sum_erase_add _ (fun x => fib (level x)) ht)

def Stock (H : SimpleGraph (Vertex Q r)) (t : ℕ) (p : Finset (Vertex Q r)) : Prop :=
  t * fib (r+3) ≤ mass p ∧ t * fib (r+1) ≤ reserve H p

theorem stock_needed (hs : H ≤ board Q r) (h : Serves H p t) : Stock H t p :=
  ⟨serves_bound (mass_jump hs) withdraw_mass h,
   serves_bound (reserve_jump hs) (withdraw_reserve H) h⟩

lemma mass_parts (p : Finset (Vertex Q r)) :
    mass p = (spares p).card + spineMass 2 p := by
  simp only [mass,spares,spineMass,card_eq_sum_ones,sum_filter,← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  by_cases h : level x = 0
  · simp [weight,h]
  · simp [weight,h,Nat.pos_of_ne_zero h]

lemma reserve_parts (H : SimpleGraph (Vertex Q r)) (p : Finset (Vertex Q r)) :
    reserve H p = matchNum H (spares p) + spineMass 0 p := by
  unfold reserve spineMass
  rw [sum_filter]
  congr 1
  refine sum_congr rfl (fun x _ => ?_)
  by_cases h : level x = 0
  · simp [h]
  · simp [Nat.pos_of_ne_zero h]

/-- A sparse positive word starting with a peg at the connector
has strict slack in the difference of the two tests. -/
private lemma surplus {s : Finset (Vertex Q r)} (hc : port Q r ∈ s)
    (hn : ∀ x ∈ s, 0 < level x)
    (h : ∀ x ∈ s, ∀ y ∈ s, level y ≠ level x + 1)
    (k : ℕ) (hl : ∀ x ∈ s, level x ≤ k) :
    (∑ x ∈ s, fib (level x - 1)) < fib k := by
  induction s using Finset.strongInductionOn generalizing k with
  | _ s ih =>
    obtain ⟨v,hv,hm⟩ := s.exists_max_image level ⟨_,hc⟩
    have hv0 := hn v hv
    have hvk := hl v hv
    by_cases hv1 : level v = 1
    · have he : s = {v} := by
        ext x
        rw [mem_singleton]
        constructor
        · intro hx; exact unique_pos (by have := hm x hx; have := hn x hx; omega) hv0
        · rintro rfl; exact hv
      rw [he,sum_singleton,hv1]
      exact Nat.fib_pos.mpr (by omega)
    have hp : level (port Q r) = 1 := rfl
    have hv3 : 3 ≤ level v := by have := h _ hc v hv; omega
    have hne : port Q r ≠ v := fun eq => by subst v; omega
    let S := s.erase v
    have le : S ⊆ s := erase_subset v s
    have hi := ih S (erase_ssubset hv) (mem_erase.mpr ⟨hne,hc⟩)
      (fun x hx => hn x (le hx))
      (fun x hx y hy => h x (le hx) y (le hy)) (level v - 2) (by
        intro x hx
        have := hm x (le hx)
        have := h x (le hx) v hv
        have : level x ≠ level v := fun he => (mem_erase.mp hx).1 (unique_pos he hv0)
        omega)
    rw [← sum_erase_add _ _ hv]
    refine lt_of_lt_of_le (Nat.add_lt_add_right hi _) ?_
    rw [show level v - 1 = level v - 2 + 1 by omega, ← Nat.fib_add_two]
    exact Nat.fib_mono (by omega)

private lemma sparse_excess
    (h : ∀ x ∈ p, ∀ y ∈ p, 0 < level x → level y ≠ level x + 1)
    (ht : target Q r ∉ p) (hc : port Q r ∈ p) :
    spineMass 2 p < 2 * spineMass 0 p + fib r := by
  let S := p.filter (fun x => 0 < level x)
  have hs : port Q r ∈ S := mem_filter.mpr ⟨hc,Nat.succ_pos 0⟩
  have hi := surplus hs (fun x hx => (mem_filter.mp hx).2)
    (fun x hx y hy => h x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (mem_filter.mp hx).2) r (by
      intro x hx
      have h₁ := level_le x
      have h₂ : level x ≠ r+1 := fun he =>
        ht (unique_pos (y := target Q r) he (Nat.succ_pos r) ▸ (mem_filter.mp hx).1)
      omega)
  refine lt_of_eq_of_lt ?_ (Nat.add_lt_add_left hi (2 * spineMass 0 p))
  unfold spineMass
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun x hx => ?_)
  have hx0 := (mem_filter.mp hx).2
  have he := Nat.fib_add_two (n := level x - 1)
  rw [show level x - 1 + 2 = level x + 1 by omega, Nat.sub_add_cancel hx0] at he
  rw [Nat.fib_add_two,add_zero]
  omega

private lemma cone_move (h : Stock H t p)
    (e : H.Adj x y) (f : H.Adj y z) (hx : x ∈ p) (hy : y ∈ p) (hz : z ∉ p)
    (he : weight z = weight x + weight y)
    (hcost : t * fib (r+1) + fib (level x) + fib (level y) + matchNum H (spares p) ≤
      reserve H p + fib (level z) + matchNum H (((spares p).erase x).erase y)) :
    ∃ q, Jump H p q ∧ Stock H t q ∧ q.card < p.card := by
  let q := insert z ((p.erase x).erase y)
  obtain ⟨h₁,hc⟩ := jump_weight weight e.ne hx hy hz (q := q) rfl
  have h₂ := (jump_weight (fun x => fib (level x)) e.ne hx hy hz (q := q) rfl).1
  have le : ((spares p).erase x).erase y ⊆ spares q := by
    intro w
    simp only [spares,q,mem_filter,mem_insert,mem_erase]
    tauto
  have := match_mono H le
  refine ⟨q,⟨x,y,z,e,f,hx,hy,hz,?_⟩,?_,hc⟩
  · ext; simp [q]
  · unfold Stock mass reserve at *
    omega

private lemma cone_progress (hs : Cone H) (h : Stock H t p)
    (ht : 0 < t) (he : target Q r ∉ p) :
    ∃ q, Jump H p q ∧ Stock H t q ∧ q.card < p.card := by
  by_contra no
  obtain ⟨h₁,h₂⟩ := h
  have hi := path_pair (p := p) (by
    intro x hx y hy a d z f
    by_contra hz
    refine no (cone_move ⟨h₁,h₂⟩ (hs.path x y d) (hs.path y z f) hx hy hz ?_ ?_)
    · simp only [weight,f,d]; exact fib_add_two
    · have hxy : ((spares p).erase x).erase y = spares p := by
        have nx : x ∉ spares p := by simp [spares,a.ne']
        have ny : y ∉ spares p := by simp [spares,d]
        rw [erase_eq_of_notMem nx, erase_eq_of_notMem ny]
      rw [hxy,f,d,show fib (level x+1+1) = fib (level x) + fib (level x+1) from fib_add_two]
      omega) he
  have hm := mass_parts p
  have hr := reserve_parts H p
  have ht₁ := Nat.le_mul_of_pos_left (fib (r+1)) ht
  have ht₃ := Nat.le_mul_of_pos_left (fib (r+3)) ht
  have hf (x) (hx : x ∈ p) : level x < r + 1 :=
    lt_of_le_of_ne (level_le x) (fun hl => he (unique_pos
      (y := target Q r) hl (Nat.succ_pos r) ▸ hx))
  have bound (j a : ℕ) (ha : a ≤ 1) (hn : ∀ x ∈ p, 0 < level x → a < level x) :
      spineMass j p + fib (a+j) ≤ fib (r+1+j) := by
    apply sparse (fun x hx => hn x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
      (fun x hx y hy => hi x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (mem_filter.mp hx).2)
      _ _ (by omega)
    exact fun x hx => hf x (mem_filter.mp hx).1
  have hp : level (port Q r) = 1 := rfl
  have wp : weight (port Q r) = 2 := by simp [weight,hp,fib_add_two]
  by_cases hc : port Q r ∈ p
  case neg =>
    have b₀ : spineMass 0 p + 1 ≤ fib (r+1) := bound 0 1 le_rfl (by
      intro x hx hpx
      by_contra! hn
      exact hc (unique_pos (x := x) (y := port Q r) (by omega) (by omega) ▸ hx))
    obtain ⟨x,hx,y,hy,e,hmx⟩ := match_edge (show 0 < matchNum H (spares p) by omega)
    obtain ⟨hx',lx⟩ := mem_filter.mp hx
    obtain ⟨hy',ly⟩ := mem_filter.mp hy
    refine no (cone_move ⟨h₁,h₂⟩ e (hs.path y _ (by omega)) hx' hy' hc ?_ ?_)
    · simp [weight,hp,lx,ly,fib_add_two]
    · simp only [lx,ly,hp,fib_zero,fib_one]
      omega
  have b₂ : spineMass 2 p + 1 ≤ fib (r+3) := bound 2 0 (by decide) (fun _ _ a => a)
  have pos := hf _ hc
  let z : Vertex Q r := .inr ⟨1,by omega⟩
  have lz : level z = 2 := rfl
  have hz : z ∉ p := fun hz => hi _ hc _ hz (by omega) rfl
  have wit : ∃ x ∈ spares p, t * fib (r+1) + matchNum H (spares p) ≤
      reserve H p + matchNum H ((spares p).erase x) := by
    rcases (match_double H (spares p)).eq_or_lt with tight | spare
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (spares p).card by omega)
      have hs' := sparse_excess hi he hc
      have hb : fib (r+3) = 2*fib (r+1) + fib r := by
        rw [fib_add_two,fib_add_two]
        omega
      have hc' : t * fib (r+3) = 2 * (t*fib (r+1)) + t*fib r := by rw [hb]; ring
      have := Nat.le_mul_of_pos_left (fib r) ht
      have := match_erase H (spares p) x
      exact ⟨x,hx,by omega⟩
    obtain ⟨x,hx,hu⟩ := match_spare spare
    exact ⟨x,hx,by omega⟩
  obtain ⟨x,hx,hcost⟩ := wit
  obtain ⟨hx',lx⟩ := mem_filter.mp hx
  refine no (cone_move ⟨h₁,h₂⟩ (hs.path x _ (by omega)) (hs.path _ z rfl) hx' hc hz ?_ ?_)
  · simp [weight,lx,hp,lz,fib_add_two]
  · have hn : port Q r ∉ (spares p).erase x := by simp [spares,hp]
    rw [erase_eq_of_notMem hn,lx,hp,lz,fib_zero,fib_one,fib_two]
    omega

/-- The matching condition and the ordinary mass condition together
give the exact number of external withdrawals attainable. -/
theorem cone_service (hs : Cone H) : Serves H p t ↔ Stock H t p := by
  refine ⟨stock_needed hs.sub,fun h => serves_of_steps (P := Stock H) (cone_progress hs) ?_ h⟩
  intro t p h ht
  have := withdraw_mass p ht
  have := withdraw_reserve H p ht
  simp only [Stock,succ_mul] at *
  omega

/-- Reachability by ordinary legal jumps, without withdrawals. -/
theorem cone_iff (hs : Cone H) :
    reaches H p ↔ fib (r+3) ≤ mass p ∧ fib (r+1) ≤ reserve H p := by
  simpa [serves_one,Stock] using (cone_service (p := p) (t := 1) hs)

#print axioms reserve_jump
#print axioms cone_service
#print axioms cone_iff
end
end EdgeLoss.Delivery
