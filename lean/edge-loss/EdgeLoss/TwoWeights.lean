module

public import EdgeLoss.Delivery

@[expose] public section

/-!
# Two simultaneous Fibonacci tests for delivery from a dense graph

Level one is the connector. The two weights assign the following values
to non-neighbours, neighbours, connector, and path sites respectively.

* 1, 1, 2, 3, 5, 8, ...
* 1, 2, 3, 5, 8, 13, ...

The first test charges for the number of spares. The second detects
shortage of neighbours at the connector. Both are necessary. With a
cross-edge condition on the spares, an additive margin suffices.
-/

namespace EdgeLoss.Delivery
open SimpleGraph Finset Relation Nat
open scoped Classical
noncomputable section

variable {Q : Type} {r b : ℕ} {H : SimpleGraph (Vertex Q r)}
  {p q : Finset (Vertex Q r)} {x y z : Vertex Q r}

def port (Q : Type) (r : ℕ) : Vertex Q r := .inr 0

def raised (H : SimpleGraph (Vertex Q r)) (x : Vertex Q r) : ℕ :=
  if level x = 0 ∧ ¬ H.Adj x (port Q r) then 0 else level x + 1

def price (H : SimpleGraph (Vertex Q r)) (x : Vertex Q r) : ℕ := fib (raised H x + 2)

def value (H : SimpleGraph (Vertex Q r)) (p : Finset (Vertex Q r)) : ℕ :=
  ∑ x ∈ p, price H x

def reaches (H : SimpleGraph (Vertex Q r)) (p : Finset (Vertex Q r)) : Prop :=
  ∃ q, ReflTransGen (Jump H) p q ∧ target Q r ∈ q

lemma raised_step (h : H ≤ board Q r) (e : H.Adj x y) : raised H y ≤ raised H x + 1 := by
  have a := (h e).2.2
  unfold raised
  split_ifs with hy hx hx
  · omega
  · omega
  · by_cases h0 : level y = 0
    · omega
    have eq : y = port Q r := unique_pos (by change level y = 1; omega) (Nat.succ_pos 0)
    exact (hx.2 (eq ▸ e)).elim
  · omega

theorem value_le (h : H ≤ board Q r) (hj : Jump H p q) : value H q ≤ value H p := by
  obtain ⟨a,b,c,e,f,ha,hb,hc,hq⟩ := hj
  have eq : q = insert c ((p.erase a).erase b) := by rw [hq]; ext; simp
  have hs := (jump_weight (price H) e.ne ha hb hc eq).1
  have hn : price H c ≤ price H a + price H b :=
    numeric _ _ _ (raised_step h e) (raised_step h f)
  unfold value
  omega

theorem necessary (h : H ≤ board Q r) (hr : reaches H p) :
    fib (r+3) ≤ mass p ∧ fib (r+4) ≤ value H p := by
  obtain ⟨q,hq,ht⟩ := hr
  have hp : mass q ≤ mass p ∧ value H q ≤ value H p := by
    clear ht
    induction hq with
    | refl => exact ⟨le_rfl,le_rfl⟩
    | tail _ hj ih =>
      refine ⟨le_trans (mass_le ?_) ih.1, (value_le h hj).trans ih.2⟩
      obtain ⟨u,v,w,e,f,g⟩ := hj
      exact ⟨u,v,w,h e,h f,g⟩
  have a : weight (target Q r) ≤ mass q := single_le_sum (f := weight) (fun _ _ => Nat.zero_le _) ht
  have d : price H (target Q r) ≤ value H q := single_le_sum (f := price H) (fun _ _ => Nat.zero_le _) ht
  refine ⟨a.trans hp.1,?_⟩
  simpa [price,raised,target,level] using d.trans hp.2

/-- On a sparse word the sum at any nonnegative Fibonacci shift is
bounded by the next weight. -/
lemma sparse {s : Finset (Vertex Q r)}
    {base : ℕ} (hn : ∀ x ∈ s, base < level x)
    (h : ∀ x ∈ s, ∀ y ∈ s, level y ≠ level x + 1)
    (k j : ℕ) (hk : base ≤ k) (hl : ∀ x ∈ s, level x < k) :
    (∑ x ∈ s, fib (level x + j)) + fib (base + j) ≤ fib (k + j) := by
  induction s using Finset.strongInductionOn generalizing k with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using Nat.fib_mono (show base + j ≤ k + j by omega)
    obtain ⟨v,hv,hm⟩ := s.exists_max_image level hs
    have hv0 := hn v hv
    have hvk := hl v hv
    let S := s.erase v
    have le : S ⊆ s := erase_subset v s
    have hi := ih S (erase_ssubset hv) (fun x hx => hn x (le hx))
      (fun x hx y hy => h x (le hx) y (le hy)) (level v - 1) (by omega) (by
        intro x hx
        have h1 := hm x (le hx)
        have h2 := h x (le hx) v hv
        have h3 : level x ≠ level v := fun he => (mem_erase.mp hx).1 (unique_pos he (by omega))
        omega)
    rw [← sum_erase_add _ _ hv, add_right_comm]
    refine (Nat.add_le_add_right hi _).trans ?_
    have he : level v + j = level v - 1 + j + 1 := by omega
    rw [he, ← Nat.fib_add_two]
    exact Nat.fib_mono (by omega)

def near (H : SimpleGraph (Vertex Q r)) (p : Finset (Vertex Q r)) :=
  p.filter fun x => level x = 0 ∧ H.Adj x (port Q r)

def far (H : SimpleGraph (Vertex Q r)) (p : Finset (Vertex Q r)) :=
  p.filter fun x => level x = 0 ∧ ¬ H.Adj x (port Q r)

def spineMass (j : ℕ) (p : Finset (Vertex Q r)) :=
  ∑ x ∈ p.filter (fun x => 0 < level x), fib (level x + j)

lemma decompose (H : SimpleGraph (Vertex Q r)) (p : Finset (Vertex Q r)) :
    mass p = (near H p).card + (far H p).card + spineMass 2 p ∧
    value H p = mass p + (near H p).card + spineMass 1 p ∧
    2 * mass p = value H p + (far H p).card + spineMass 0 p := by
  simp only [mass, value, near, far, spineMass, card_eq_sum_ones, sum_filter,
    ← sum_add_distrib, mul_sum]
  refine ⟨sum_congr rfl ?_,sum_congr rfl ?_,sum_congr rfl ?_⟩ <;>
    intro x _ <;> simp only [weight, price, raised] <;>
    by_cases hz : level x = 0
  all_goals
    first
    | (have hpos : 0 < level x := Nat.pos_of_ne_zero hz
       simp [hpos, hz, Nat.fib_add_two])
    | (by_cases e : H.Adj x (port Q r) <;> simp [e,hz,Nat.fib_add_two])
  all_goals omega

/-- No requirement is imposed on edges among the spares except cut
expansion. The tail has no extra edges, and it need never be perturbed. -/
structure Supply (H : SimpleGraph (Vertex Q r)) (b : ℕ) : Prop where
  positive : 0 < b
  sub : H ≤ board Q r
  path : ∀ x y, 0 < level x → level y = level x + 1 → H.Adj x y
  many : ∃ D : Finset (Vertex Q r), 2*b ≤ D.card ∧
    ∀ x ∈ D, level x = 0 ∧ H.Adj x (port Q r)
  cut : ∀ A B : Finset (Vertex Q r), (∀ x ∈ A, level x = 0) → (∀ y ∈ B, level y = 0) →
    b ≤ A.card → b ≤ B.card → ∃ x ∈ A, ∃ y ∈ B, H.Adj x y

private lemma gap (hs : Supply H b) (hD : (near H p).card < b)
    (hF : 2*b ≤ (far H p).card) :
    ∃ x ∈ far H p, ∃ y ∈ far H p, ∃ z ∉ p, level z = 0 ∧
      H.Adj z (port Q r) ∧ H.Adj x y ∧ H.Adj y z := by
  obtain ⟨D,hd,hd'⟩ := hs.many
  let A := far H p
  let B := D \ p
  have h₁ : ∀ x ∈ A, level x = 0 := fun _ hx => (mem_filter.mp hx).2.1
  have h₂ : ∀ x ∈ B, level x = 0 := fun x hx => (hd' x (mem_sdiff.mp hx).1).1
  have hb : b ≤ B.card := by
    have he : D ∩ p ⊆ near H p := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_inter.mp hx).2,hd' x (mem_inter.mp hx).1⟩
    have := card_le_card he
    have := card_sdiff_add_card_inter D p
    unfold B
    omega
  let P (y) := ∃ z ∈ B, H.Adj y z
  have hgood : b ≤ (A.filter P).card := by
    by_contra! h
    have hn : b ≤ (A.filter (fun y => ¬P y)).card := by
      have hc := card_filter_add_card_filter_not (s := A) P
      change 2*b ≤ A.card at hF
      omega
    obtain ⟨y,hy,z,hz,e⟩ := hs.cut _ B
      (fun x hx => h₁ x (mem_filter.mp hx).1) h₂ hn hb
    exact (mem_filter.mp hy).2 ⟨z,hz,e⟩
  obtain ⟨x,hx,y,hy,e⟩ := hs.cut A _ h₁ (fun y hy => h₁ y (mem_filter.mp hy).1)
    ((Nat.le_mul_of_pos_left b (by decide : 0 < 2)).trans hF) hgood
  obtain ⟨hya,z,hz,f⟩ := mem_filter.mp hy
  exact ⟨x,hx,y,hya,z,(mem_sdiff.mp hz).2,h₂ z hz,(hd' z (mem_sdiff.mp hz).1).2,e,f⟩

private lemma near_cost (hx : x ∈ near H p) : x ∈ p ∧ level x = 0 ∧
    H.Adj x (port Q r) ∧ weight x = 1 ∧ price H x = 2 := by
  obtain ⟨a,b,c⟩ := mem_filter.mp hx
  exact ⟨a,b,c,by simp [weight,b],by simp [price,raised,b,c,fib_add_two]⟩

private lemma far_cost (hx : x ∈ far H p) :
    x ∈ p ∧ weight x = 1 ∧ price H x = 1 := by
  obtain ⟨a,b,c⟩ := mem_filter.mp hx
  exact ⟨a,by simp [weight,b],by simp [price,raised,b,c]⟩

variable {t : ℕ}

def Enough (H : SimpleGraph (Vertex Q r)) (b t : ℕ) (p : Finset (Vertex Q r)) : Prop :=
  t * fib (r+3) + 3*b ≤ mass p ∧ t * fib (r+4) + 4*b ≤ value H p

private lemma move (he : H.Adj x y) (hf : H.Adj y z) (hx : x ∈ p)
    (hy : y ∈ p) (hz : z ∉ p)
    (a : t * fib (r+3) + 3*b + weight x + weight y ≤ mass p + weight z)
    (d : t * fib (r+4) + 4*b + price H x + price H y ≤ value H p + price H z) :
    ∃ q, Jump H p q ∧ Enough H b t q ∧ q.card < p.card := by
  let q := insert z ((p.erase x).erase y)
  obtain ⟨h₁,hc⟩ := jump_weight weight he.ne hx hy hz (q := q) rfl
  have h₂ := (jump_weight (price H) he.ne hx hy hz (q := q) rfl).1
  refine ⟨q,⟨x,y,z,he,hf,hx,hy,hz,?_⟩,?_,hc⟩
  · ext; simp [q]
  · unfold Enough mass value at *
    omega

private lemma preserve (he : H.Adj x y) (hf : H.Adj y z) (hx : x ∈ p)
    (hy : y ∈ p) (hz : z ∉ p) (h : Enough H b t p)
    (h₁ : weight z = weight x + weight y) (h₂ : price H z = price H x + price H y) :
    ∃ q, Jump H p q ∧ Enough H b t q ∧ q.card < p.card := by
  unfold Enough at h
  exact move he hf hx hy hz (by omega) (by omega)

private lemma path_step (hpath : ∀ x y, 0 < level x → level y = level x + 1 → H.Adj x y) (h : Enough H b t p)
    (hx : x ∈ p) (hy : y ∈ p) (hz : z ∉ p)
    (a : 0 < level x) (d : level y = level x + 1) (f : level z = level y + 1) :
    ∃ q, Jump H p q ∧ Enough H b t q ∧ q.card < p.card := by
  refine preserve (hpath x y a d) (hpath y z (by omega) f) hx hy hz h ?_ ?_
  · simp only [weight,f,d]; exact fib_add_two
  · simp [price,raised,a.ne',f,d]
    exact fib_add_two

/-- If the path has a consecutive pair, push it first. Otherwise its
three shifted Fibonacci sums are bounded. Spend one unit of the first
test only when neighbours are scarce, and one of the second only when
non-neighbours are scarce. -/
private lemma dense_progress (hs : Supply H b) (h : Enough H b t p) (hpos : 0 < t) (ht : target Q r ∉ p) :
    ∃ q, Jump H p q ∧ Enough H b t q ∧ q.card < p.card := by
  by_contra no
  have hi := path_pair (p := p) (by
    intro x hx y hy a d z f
    by_contra hz
    exact no (path_step hs.path h hx hy hz a d f)) ht
  have bound (j : ℕ) : spineMass j p ≤ fib (r + 1 + j) := by
    refine le_trans (Nat.le_add_right _ (fib (0+j))) (sparse (fun _ hx => (mem_filter.mp hx).2)
      (fun x hx y hy => hi x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (mem_filter.mp hx).2) _ _ (by omega) ?_)
    intro x hx
    exact lt_of_le_of_ne (level_le x) (fun he =>
      ht (unique_pos (y := target Q r) he (Nat.succ_pos r) ▸ (mem_filter.mp hx).1))
  have b₀ : spineMass 0 p ≤ fib (r+1) := bound 0
  have b₁ : spineMass 1 p ≤ fib (r+2) := bound 1
  have b₂ : spineMass 2 p ≤ fib (r+3) := bound 2
  obtain ⟨m₀,m₁,m₂⟩ := decompose H p
  have t₁ : fib (r+4) = fib (r+2) + fib (r+3) := fib_add_two
  have t₂ : fib (r+3) = fib (r+1) + fib (r+2) := fib_add_two
  have t₃ := Nat.le_mul_of_pos_left (fib (r+1)) hpos
  have t₄ := Nat.le_mul_of_pos_left (fib (r+2)) hpos
  have t₅ := Nat.le_mul_of_pos_left (fib (r+3)) hpos
  have t₆ := congrArg (t * ·) t₁
  have t₇ := congrArg (t * ·) t₂
  simp only [mul_add] at t₆ t₇
  obtain ⟨u,v⟩ := h
  by_cases few : (near H p).card < b
  · obtain ⟨x,hx,y,hy,z,hz,hl,hz',e,f⟩ := gap hs few (by omega)
    obtain ⟨hx',wx,cx⟩ := far_cost hx
    obtain ⟨hy',wy,cy⟩ := far_cost hy
    have wz : weight z = 1 := by simp [weight,hl]
    have cz : price H z = 2 := by simp [price,raised,hl,hz',fib_add_two]
    exact no (move e f hx' hy' hz (by omega) (by omega))
  have wp : weight (port Q r) = 2 := by simp [weight,port,level,fib_add_two]
  have cp : price H (port Q r) = 3 := by simp [price,raised,port,level,fib_add_two]
  have hh := hs.positive
  have near₀ : ∀ x ∈ near H p, level x = 0 := fun _ hx => (mem_filter.mp hx).2.1
  by_cases hp : port Q r ∈ p
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (near H p).card by omega)
    obtain ⟨hx',_,e,wx,cx⟩ := near_cost hx
    have hr : 0 < r := by
      by_contra! zero
      have hh : port Q r = target Q r := unique_pos
        (by change 1 = r + 1; omega) (Nat.succ_pos r)
      exact ht (hh ▸ hp)
    let z : Vertex Q r := .inr ⟨1, by omega⟩
    have hl : level z = 2 := rfl
    have hz : z ∉ p := fun hz => hi _ hp _ hz (Nat.succ_pos 0) rfl
    have wz : weight z = 3 := by simp [weight,hl,fib_add_two]
    have cz : price H z = 5 := by simp [price,raised,hl,fib_add_two]
    have f : H.Adj (port Q r) z := hs.path _ _ (Nat.succ_pos 0) rfl
    exact no (move e f hx' hp hz (by omega) (by omega))
  by_cases hF : b ≤ (far H p).card
  · obtain ⟨x,hx,y,hy,e⟩ := hs.cut (far H p) (near H p)
      (fun _ hx => (mem_filter.mp hx).2.1) near₀ hF (not_lt.mp few)
    obtain ⟨hx',wx,cx⟩ := far_cost hx
    obtain ⟨hy',_,f,wy,cy⟩ := near_cost hy
    exact no (move e f hx' hy' hp (by omega) (by omega))
  obtain ⟨x,hx,y,hy,e⟩ := hs.cut _ _ near₀ near₀ (not_lt.mp few) (not_lt.mp few)
  obtain ⟨hx',_,_,wx,cx⟩ := near_cost hx
  obtain ⟨hy',_,f,wy,cy⟩ := near_cost hy
  exact no (move e f hx' hy' hp (by omega) (by omega))

/-- Spares form a clique. The connector may be joined to any
nonempty subset of the spares. The tail beyond it is induced. -/
structure PortClique (H : SimpleGraph (Vertex Q r)) : Prop where
  sub : H ≤ board Q r
  path : ∀ x y, 0 < level x → level y = level x + 1 → H.Adj x y
  clique : ∀ x y, level x = 0 → level y = 0 → x ≠ y → H.Adj x y
  link : ∃ z, level z = 0 ∧ H.Adj z (port Q r)

private lemma clique_progress (hs : PortClique H) (h : Enough H 0 t p) (hpos : 0 < t) (ht : target Q r ∉ p) :
    ∃ q, Jump H p q ∧ Enough H 0 t q ∧ q.card < p.card := by
  by_contra no
  have hi := path_pair (p := p) (by
    intro x hx y hy a d z f
    by_contra hz
    exact no (path_step hs.path h hx hy hz a d f)) ht
  have bound (j t : ℕ) (hk : t ≤ 1) (hn : ∀ x ∈ p, 0 < level x → t < level x) :
      spineMass j p + fib (t+j) ≤ fib (r+1+j) := by
    apply sparse (fun x hx => hn x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
      (fun x hx y hy => hi x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (mem_filter.mp hx).2)
      _ _ (by omega)
    intro x hx
    exact lt_of_le_of_ne (level_le x) (fun he =>
      ht (unique_pos (y := target Q r) he (Nat.succ_pos r) ▸ (mem_filter.mp hx).1))
  have b₁ : spineMass 1 p + 1 ≤ fib (r+2) := bound 1 0 (by decide) (fun _ _ a => a)
  have b₂ : spineMass 2 p + 1 ≤ fib (r+3) := bound 2 0 (by decide) (fun _ _ a => a)
  obtain ⟨m₀,m₁,m₂⟩ := decompose H p
  have t₁ : fib (r+4) = fib (r+2) + fib (r+3) := fib_add_two
  have t₂ : fib (r+3) = fib (r+1) + fib (r+2) := fib_add_two
  have t₃ := Nat.le_mul_of_pos_left (fib (r+1)) hpos
  have t₄ := Nat.le_mul_of_pos_left (fib (r+2)) hpos
  have t₅ := Nat.le_mul_of_pos_left (fib (r+3)) hpos
  have t₆ := congrArg (t * ·) t₁
  have t₇ := congrArg (t * ·) t₂
  simp only [mul_add] at t₆ t₇
  obtain ⟨u,v⟩ := h
  have wp : weight (port Q r) = 2 := by simp [weight,port,level,fib_add_two]
  have cp : price H (port Q r) = 3 := by simp [price,raised,port,level,fib_add_two]
  by_cases hd : (near H p).card = 0
  · obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (far H p).card by omega)
    obtain ⟨z,hl,hz'⟩ := hs.link
    have hz : z ∉ p := fun hzp => (card_pos.mpr
      (show (near H p).Nonempty from ⟨z,mem_filter.mpr ⟨hzp,hl,hz'⟩⟩)).ne' hd
    obtain ⟨hx',wx,cx⟩ := far_cost hx
    obtain ⟨hy',wy,cy⟩ := far_cost hy
    have e := hs.clique x y (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1 hxy
    have f := hs.clique y z (mem_filter.mp hy).2.1 hl (by rintro rfl; contradiction)
    have wz : weight z = 1 := by simp [weight,hl]
    have cz : price H z = 2 := by simp [price,raised,hl,hz',fib_add_two]
    exact no (move e f hx' hy' hz (by omega) (by omega))
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hd)
  obtain ⟨hy',ly,f,wy,cy⟩ := near_cost hy
  by_cases hp : port Q r ∈ p
  · have hr : 0 < r := by
      by_contra! zero
      have hh : port Q r = target Q r := unique_pos
        (by change 1 = r + 1; omega) (Nat.succ_pos r)
      exact ht (hh ▸ hp)
    let z : Vertex Q r := .inr ⟨1, by omega⟩
    have hl : level z = 2 := rfl
    have hz : z ∉ p := fun hz => hi _ hp _ hz (Nat.succ_pos 0) rfl
    have wz : weight z = 3 := by simp [weight,hl,fib_add_two]
    have cz : price H z = 5 := by simp [price,raised,hl,fib_add_two]
    have g : H.Adj (port Q r) z := hs.path _ _ (Nat.succ_pos 0) rfl
    exact no (move f g hy' hp hz (by omega) (by omega))
  by_cases hF : 0 < (far H p).card
  · obtain ⟨x,hx⟩ := card_pos.mp hF
    obtain ⟨hx',wx,cx⟩ := far_cost hx
    have e := hs.clique x y (mem_filter.mp hx).2.1 ly
      (by rintro rfl; exact (mem_filter.mp hx).2.2 f)
    exact no (move e f hx' hy' hp (by omega) (by omega))
  have hmin (x) (hx : x ∈ p) (hl : 0 < level x) : 1 < level x := by
    by_contra! hn
    exact hp (unique_pos (y := port Q r) (by change level x = 1; omega) (Nat.succ_pos 0) ▸ hx)
  have b₂' : spineMass 2 p + 2 ≤ fib (r+3) := bound 2 1 le_rfl hmin
  have b₀ : spineMass 0 p + 1 ≤ fib (r+1) := bound 0 1 le_rfl hmin
  obtain ⟨x,hx,z,hz,hxz⟩ := one_lt_card.mp (show 1 < (near H p).card by omega)
  obtain ⟨hx',lx,_,wx,cx⟩ := near_cost hx
  obtain ⟨hz',lz,g,wz,cz⟩ := near_cost hz
  exact no (move (hs.clique x z lx lz hxz) g hx' hz' hp (by omega) (by omega))


/-- External withdrawals are explicitly separated from genuine jumps.
No other vertex is reset between withdrawals. -/
def Serves (H : SimpleGraph (Vertex Q r)) (p : Finset (Vertex Q r)) : ℕ → Prop
  | 0 => True
  | t+1 => ∃ q, ReflTransGen (Jump H) p q ∧ target Q r ∈ q ∧
      Serves H (q.erase (target Q r)) t

theorem serves_one : Serves H p 1 ↔ reaches H p := by
  simp [Serves,reaches]

theorem serves_bound {w : Finset (Vertex Q r) → ℕ} {cost : ℕ}
    (hjump : ∀ {a b}, Jump H a b → w b ≤ w a)
    (hwithdraw : ∀ (q : Finset (Vertex Q r)), target Q r ∈ q →
      w (q.erase (target Q r)) + cost = w q)
    (h : Serves H p t) : t * cost ≤ w p := by
  induction t generalizing p with
  | zero => simp
  | succ t ih =>
    obtain ⟨q,hq,ht,h'⟩ := h
    have hn : w q ≤ w p := by
      clear ht h'
      induction hq with
      | refl => exact le_rfl
      | tail _ hj hi => exact (hjump hj).trans hi
    rw [succ_mul]
    exact ((Nat.add_le_add_right (ih h') _).trans_eq (hwithdraw q ht)).trans hn

lemma serves_of_steps {P : ℕ → Finset (Vertex Q r) → Prop}
    (step : ∀ {t p}, P t p → 0 < t → target Q r ∉ p →
      ∃ q, Jump H p q ∧ P t q ∧ q.card < p.card)
    (withdraw : ∀ {t p}, P (t+1) p → target Q r ∈ p → P t (p.erase (target Q r)))
    (h : P t p) : Serves H p t := by
  induction hk : p.card using Nat.strong_induction_on generalizing p t with
  | ind k ih =>
    cases t with
    | zero => trivial
    | succ t =>
      by_cases ht : target Q r ∈ p
      · have hsize := card_erase_add_one ht
        exact ⟨p,.refl,ht,ih _ (by omega : (p.erase (target Q r)).card < k) (withdraw h ht) rfl⟩
      obtain ⟨q,hq,h',hlt⟩ := step h (Nat.succ_pos _) ht
      obtain ⟨w,path,hw,h''⟩ := ih _ (by omega : q.card < k) h' rfl
      exact ⟨w,path.head hq,hw,h''⟩

lemma mass_jump (hs : H ≤ board Q r) (hj : Jump H p q) : mass q ≤ mass p := by
  obtain ⟨u,v,w,e,f,g⟩ := hj
  exact mass_le ⟨u,v,w,hs e,hs f,g⟩

lemma withdraw_mass (q : Finset (Vertex Q r)) (ht : target Q r ∈ q) :
    mass (q.erase (target Q r)) + fib (r+3) = mass q := sum_erase_add _ weight ht

lemma withdraw_value (H : SimpleGraph (Vertex Q r)) (q : Finset (Vertex Q r))
    (ht : target Q r ∈ q) :
    value H (q.erase (target Q r)) + fib (r+4) = value H q := by
  have he : price H (target Q r) = fib (r+4) := by simp [price,raised,target,level]
  rw [← he]
  exact sum_erase_add _ _ ht

lemma withdraw_enough (h : Enough H b (t+1) p) (ht : target Q r ∈ p) :
    Enough H b t (p.erase (target Q r)) := by
  have := withdraw_mass p ht
  have := withdraw_value H p ht
  simp only [Enough, succ_mul] at *
  omega

theorem serves_necessary (hs : H ≤ board Q r) (h : Serves H p t) :
    t * fib (r+3) ≤ mass p ∧ t * fib (r+4) ≤ value H p :=
  ⟨serves_bound (mass_jump hs) withdraw_mass h,
    serves_bound (value_le hs) (withdraw_value H) h⟩

/-- The margin is paid only once, regardless of the number of deliveries. -/
theorem serves_sufficient (hs : Supply H b) (h : Enough H b t p) : Serves H p t :=
  serves_of_steps (P := Enough H b) (dense_progress hs) withdraw_enough h

theorem sufficient (hs : Supply H b)
    (h : fib (r+3) + 3*b ≤ mass p ∧ fib (r+4) + 4*b ≤ value H p) : reaches H p :=
  serves_one.mp (serves_sufficient hs (by simpa [Enough] using h))

theorem service_iff (hs : PortClique H) :
    Serves H p t ↔ t * fib (r+3) ≤ mass p ∧ t * fib (r+4) ≤ value H p := by
  refine ⟨serves_necessary hs.sub,fun h =>
    serves_of_steps (P := Enough H 0) (clique_progress hs) withdraw_enough ?_⟩
  simpa [Enough] using h

theorem two_tests (hs : PortClique H) :
    reaches H p ↔ fib (r+3) ≤ mass p ∧ fib (r+4) ≤ value H p := by
  simpa [serves_one] using (service_iff (p := p) (t := 1) hs)

#print axioms necessary
#print axioms sufficient
#print axioms two_tests
#print axioms service_iff
#print axioms serves_sufficient
end
end EdgeLoss.Delivery
