module

public import EdgeLoss.Cone

@[expose] public section

/-!
# Exact simultaneous delivery to a prescribed set on the arm

Build a plan on positive levels, recording the two kinds of supply
requests. Then realize it by genuine jumps. Exact occupation refers to
the arm, not the rest of the board. No external withdrawals are used.
-/

namespace EdgeLoss.Delivery
open SimpleGraph Finset Relation Nat
open scoped Classical
noncomputable section

variable {Q : Type} {r : ℕ} {H : SimpleGraph (Vertex Q r)}
  {p q X Y T : Finset (Vertex Q r)} {x y z : Vertex Q r} {u v k : ℕ}

def arm (p : Finset (Vertex Q r)) := p.filter fun x => 0 < level x

/-- Prescribe exactly the occupied positive levels and keep at least
`k` pegs on the supply vertices. No terminal condition is imposed. -/
def SetsArm (H : SimpleGraph (Vertex Q r)) (p T : Finset (Vertex Q r)) (k : ℕ) : Prop :=
  ∃ q, ReflTransGen (Jump H) p q ∧ arm q = T ∧ k ≤ (spares q).card

namespace Targets

/-- Requests are counted separately for a pair to the port and a
single via an occupied port. The intermediate states are arm masks. -/
inductive Plan : Finset (Vertex Q r) → Finset (Vertex Q r) → ℕ → ℕ → Prop
  | skip (X : Finset (Vertex Q r)) : Plan X X 0 0
  | pair {X : Finset (Vertex Q r)} (hc : port Q r ∉ X) : Plan X (insert (port Q r) X) 1 0
  | single {X : Finset (Vertex Q r)} {z : Vertex Q r} (hz : level z = 2) (he : z ∉ X) (hc : port Q r ∉ X) :
      Plan (insert (port Q r) X) (insert z X) 0 1
  | merge {X : Finset (Vertex Q r)} {x y z : Vertex Q r} (a : 0 < level x) (b : level y = level x + 1)
      (c : level z = level y + 1) (hx : x ∉ X) (hy : y ∉ X) (hz : z ∉ X) :
      Plan (insert x (insert y X)) (insert z X) 0 0
  | chain {X Y Z : Finset (Vertex Q r)} {u v m n : ℕ} :
      Plan X Y u v → Plan Y Z m n → Plan X Z (u+m) (v+n)

/-- The arm may start with its port occupied. -/
def start (e : Bool) (X : Finset (Vertex Q r)) :=
  if e then insert (port Q r) X else X

private lemma port_level : level (port Q r) = 1 := rfl

/-- Build the larger predecessor first, leaving it alone while
building the smaller predecessor. -/
lemma build_one {z : Vertex Q r} {X : Finset (Vertex Q r)} (e : Bool) (hz : 0 < level z)
    (hX : ∀ x ∈ X, level z < level x) :
    ∃ u v, Plan (start e X) (insert z X) u v := by
  have no (x : Vertex Q r) (hx : level x ≤ level z) : x ∉ X :=
    fun h => (hX x h).not_ge hx
  have hc := no (port Q r) hz
  have first : ∃ u v, Plan (start e X) (insert (port Q r) X) u v := by
    cases e
    · exact ⟨1,0,.pair hc⟩
    · exact ⟨0,0,.skip _⟩
  by_cases h₁ : level z = 1
  · rwa [unique_pos (y := port Q r) h₁ (Nat.succ_pos 0)]
  have ne := no z le_rfl
  by_cases h₂ : level z = 2
  · obtain ⟨u,v,hu⟩ := first
    exact ⟨_,_,hu.chain (.single h₂ ne hc)⟩
  have := level_le z
  let x : Vertex Q r := .inr ⟨level z - 3, by omega⟩
  let y : Vertex Q r := .inr ⟨level z - 2, by omega⟩
  have ax : level x = level z - 3 + 1 := rfl
  have ay : level y = level z - 2 + 1 := rfl
  obtain ⟨u,v,hy⟩ := build_one (z := y) (X := X) e (by omega)
    (fun w hw => by have := hX w hw; omega)
  obtain ⟨s,t,hx⟩ := build_one (z := x) (X := insert y X) false (by omega) (by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · omega
    have := hX w hw
    omega)
  exact ⟨_,_,(hy.chain hx).chain (.merge (x := x) (y := y) (by omega) (by omega)
    (by omega) (no _ (by omega)) (no _ (by omega)) ne)⟩
termination_by level z
decreasing_by
  all_goals
    first | change level z - 2 + 1 < level z | change level z - 3 + 1 < level z
    omega

theorem build (e : Bool) (ht : T.Nonempty) (hp : ∀ x ∈ T, 0 < level x) :
    ∃ u v, Plan (start e ∅) T u v := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain ⟨z,hz,hm⟩ := T.exists_min_image level ht
    have high (x) (hx : x ∈ T.erase z) : level z < level x := by
      obtain ⟨hn,hx⟩ := mem_erase.mp hx
      exact lt_of_le_of_ne (hm x hx) (fun he => hn (unique_pos he.symm (hp z hz)))
    rw [← insert_erase hz]
    rcases (T.erase z).eq_empty_or_nonempty with he|he
    · obtain ⟨u,v,hs⟩ := build_one e (hp z hz) high
      rw [he] at hs ⊢
      exact ⟨_,_,hs⟩
    obtain ⟨s,t,h⟩ := ih _ (erase_ssubset hz) he (fun x hx => hp x (mem_erase.mp hx).2)
    obtain ⟨a,b,ha⟩ := build_one false (hp z hz) high
    exact ⟨_,_,h.chain ha⟩

def pairs (X : Finset (Vertex Q r)) := ∑ x ∈ X, fib (level x)

private lemma pos_price (H : SimpleGraph (Vertex Q r)) (hx : 0 < level x) :
    price H x = fib (level x + 3) := by simp [price, raised, hx.ne']

theorem Plan.counts (H : SimpleGraph (Vertex Q r)) (h : Plan X Y u v) :
    mass Y = mass X + 2*u + v ∧ value H Y = value H X + 3*u + 2*v ∧
    pairs Y = pairs X + u := by
  induction h with
  | skip => simp
  | pair hc =>
    simp only [mass, value, pairs, sum_insert hc, weight,
      pos_price H (x := port Q r) (Nat.succ_pos 0), port_level,
      show fib (1+2) = 2 by rfl, show fib (1+3) = 3 by rfl, fib_one]
    omega
  | @single X z hz he hc =>
    simp only [mass, value, pairs, sum_insert he, sum_insert hc, weight,
      pos_price H (x := port Q r) (Nat.succ_pos 0), pos_price H (x := z) (by omega),
      hz, port_level, show fib (1+2) = 2 by rfl, show fib (1+3) = 3 by rfl,
      show fib (2+3) = 5 by rfl, fib_one, fib_two]
    omega
  | @merge X x y z a b c hx hy hz =>
    have hxy : x ≠ y := by intro h; subst y; omega
    have eq (j : ℕ) : fib (level z + j) = fib (level x + j) + fib (level y + j) := by
      rw [show level z + j = level x + j + 2 by omega, fib_add_two,
        show level y + j = level x + j + 1 by omega]
    have e0 := eq 0
    simp only [add_zero] at e0
    simp only [mass, value, pairs, sum_insert hz, sum_insert hy,
      sum_insert (show x ∉ insert y X by simp [hx,hxy]), weight,
      pos_price H a, pos_price H (x := y) (by omega), pos_price H (x := z) (by omega)]
    have := eq 2
    have := eq 3
    omega
  | chain _ _ ih₁ ih₂ => omega

abbrev Demand (Q : Type) (r : ℕ) := Finset (Vertex Q r) → ℕ → ℕ → Prop

def PairStep (H : SimpleGraph (Vertex Q r)) (F : Demand Q r) : Prop :=
  ∀ {p u v}, port Q r ∉ arm p → F (spares p) (1+u) v →
    ∃ q, ReflTransGen (Jump H) p q ∧ arm q = insert (port Q r) (arm p) ∧ F (spares q) u v

def SingleStep (H : SimpleGraph (Vertex Q r)) (F : Demand Q r) : Prop :=
  ∀ {p z u v}, level z = 2 → z ∉ arm p → port Q r ∈ arm p → F (spares p) u (1+v) →
    ∃ q, ReflTransGen (Jump H) p q ∧ arm q = insert z ((arm p).erase (port Q r)) ∧
      F (spares q) u v

def PathEdges (H : SimpleGraph (Vertex Q r)) : Prop :=
  ∀ x y, 0 < level x → level y = level x + 1 → H.Adj x y

private lemma jump_actual (e : H.Adj x y) (f : H.Adj y z)
    (hx : x ∈ p) (hy : y ∈ p) (hz : z ∉ p) :
    ∃ q, Jump H p q ∧
      arm q = (if 0 < level z then insert z (((arm p).erase x).erase y)
        else ((arm p).erase x).erase y) ∧
      spares q = (if level z = 0 then insert z (((spares p).erase x).erase y)
        else ((spares p).erase x).erase y) := by
  refine ⟨insert z ((p.erase x).erase y),⟨x,y,z,e,f,hx,hy,hz,by ext; simp⟩,?_,?_⟩
  all_goals
    ext w
    split <;> simp only [arm,spares,mem_filter,mem_insert,mem_erase] <;> grind

lemma Plan.execute {l : ℕ} {F : Demand Q r} (path : PathEdges H) (pair : PairStep H F)
    (sing : SingleStep H F) (h : Plan X Y u v) (hx : arm p = X)
    (hf : F (spares p) (u+k) (v+l)) :
    ∃ q, ReflTransGen (Jump H) p q ∧ arm q = Y ∧ F (spares q) k l := by
  induction h generalizing p k l with
  | skip => exact ⟨_,.refl,hx,by simpa using hf⟩
  | pair hc =>
    subst_vars
    exact pair hc (by simpa using hf)
  | @single X z hz he hc =>
    obtain ⟨q,hq,ha,hs⟩ := sing hz (by rw [hx]; simp [he,show z ≠ port Q r by
      intro h; subst z; rw [port_level] at hz; omega]) (by rw [hx]; simp)
      (by simpa using hf : F (spares p) k (1+l))
    exact ⟨q,hq,by simpa [hx,hc] using ha,hs⟩
  | @merge X x y z a b c nx ny nz =>
    have hxy : x ≠ y := by intro he; subst y; omega
    have hzx : z ≠ x := by intro he; subst z; omega
    have hzy : z ≠ y := by intro he; subst z; omega
    have hxp : x ∈ arm p := by rw [hx]; simp
    have hyp : y ∈ arm p := by rw [hx]; simp
    have hzp : z ∉ p := by
      intro he
      have hm : z ∈ arm p := mem_filter.mpr ⟨he,by omega⟩
      simp [hx,hzx,hzy,nz] at hm
    obtain ⟨q,hq,ha,hs⟩ := jump_actual (path _ _ a b) (path _ _ (by omega) c)
      (mem_filter.mp hxp).1 (mem_filter.mp hyp).1 hzp
    have xs : x ∉ spares p := by simp [spares,a.ne']
    have ys : y ∉ spares p := by simp [spares,b]
    have zx : 0 < level z := by omega
    refine ⟨q,.single hq,?_,?_⟩
    · rw [ha,ite_eq_left zx,hx,erase_insert (by simp [nx,hxy]),erase_insert ny]
    · rw [hs,ite_eq_right zx.ne',erase_eq_of_notMem xs,erase_eq_of_notMem ys]
      simpa using hf
  | @chain X Y Z u v m n _ _ ih₁ ih₂ =>
    rw [add_assoc,add_assoc] at hf
    obtain ⟨q,hq,hy,hf'⟩ := ih₁ hx hf
    obtain ⟨w,hw,hz,hf''⟩ := ih₂ hy hf'
    exact ⟨w,hq.trans hw,hz,hf''⟩

private lemma admit_pair (hx : x ∈ spares p) (hy : y ∈ spares p)
    (e : H.Adj x y) (f : H.Adj y (port Q r)) (hc : port Q r ∉ arm p) :
    ∃ q, ReflTransGen (Jump H) p q ∧ arm q = insert (port Q r) (arm p) ∧
      spares q = ((spares p).erase x).erase y := by
  obtain ⟨hx,lx⟩ := mem_filter.mp hx
  obtain ⟨hy,ly⟩ := mem_filter.mp hy
  obtain ⟨q,hq,ha,hs⟩ := jump_actual e f hx hy
    (fun h => hc (mem_filter.mpr ⟨h,Nat.succ_pos 0⟩))
  have xa : x ∉ arm p := by simp [arm,lx]
  have ya : y ∉ arm p := by simp [arm,ly]
  exact ⟨q,.single hq,by simpa [port_level,erase_eq_of_notMem xa,erase_eq_of_notMem ya] using ha,
    by simpa [port_level] using hs⟩

private lemma admit_single (path : PathEdges H) (hx : x ∈ spares p)
    (e : H.Adj x (port Q r)) (hz : level z = 2) (he : z ∉ arm p) (hc : port Q r ∈ arm p) :
    ∃ q, ReflTransGen (Jump H) p q ∧ arm q = insert z ((arm p).erase (port Q r)) ∧
      spares q = (spares p).erase x := by
  obtain ⟨hx,lx⟩ := mem_filter.mp hx
  obtain ⟨q,hq,ha,hs⟩ := jump_actual e (path _ _ (Nat.succ_pos 0) hz) hx
    (mem_filter.mp hc).1 (fun h => he (mem_filter.mpr ⟨h,by omega⟩))
  have xa : x ∉ arm p := by simp [arm,lx]
  have cs : port Q r ∉ (spares p).erase x := by simp [spares,port_level]
  exact ⟨q,.single hq,by simpa [hz,erase_eq_of_notMem xa] using ha,
    by simpa [hz,erase_eq_of_notMem cs] using hs⟩

/-- In a cone, reserve a matching for the remaining pair requests. -/
def coneFuel (H : SimpleGraph (Vertex Q r)) (k : ℕ) : Demand Q r :=
  fun S u v => 2*u+v+k ≤ S.card ∧ u ≤ matchNum H S

lemma cone_pair (hs : Cone H) : PairStep H (coneFuel H k) := by
  intro p u v hc hf
  obtain ⟨hm,hf⟩ := hf
  obtain ⟨x,hx,y,hy,e,h⟩ := match_edge (show 0 < matchNum H (spares p) by omega)
  obtain ⟨q,hq,ha,hb⟩ := admit_pair hx hy e (hs.path _ _ (by
    rw [port_level,(mem_filter.mp hy).2])) hc
  refine ⟨q,hq,ha,?_⟩
  rw [hb]
  have := card_erase_add_one hx
  have := card_erase_add_one (show y ∈ (spares p).erase x from mem_erase.mpr ⟨e.ne.symm,hy⟩)
  unfold coneFuel
  omega

lemma cone_single (hs : Cone H) : SingleStep H (coneFuel H k) := by
  intro p z u v hz he hc hf
  obtain ⟨hm,hf⟩ := hf
  have find : ∃ x ∈ spares p, u ≤ matchNum H ((spares p).erase x) := by
    by_cases hu : u < matchNum H (spares p)
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (spares p).card by omega)
      have := match_erase H (spares p) x
      exact ⟨x,hx,by omega⟩
    obtain ⟨x,hx,h⟩ := match_spare (show 2*matchNum H (spares p) < (spares p).card by omega)
    exact ⟨x,hx,hf.trans h⟩
  obtain ⟨x,hx,h⟩ := find
  obtain ⟨q,hq,ha,hb⟩ := admit_single (fun x y _ => hs.path x y) hx
    (hs.path _ _ (by rw [port_level,(mem_filter.mp hx).2])) hz he hc
  refine ⟨q,hq,ha,?_⟩
  rw [hb]
  have := card_erase_add_one hx
  exact ⟨by omega,h⟩

/-- Each pair request costs (2,3) and each single costs (1,2).
The two prices for a residual peg can both be lower-bounded by one. -/
def fuel (H : SimpleGraph (Vertex Q r)) (b k : ℕ) : Demand Q r :=
  fun S u v => 2*u+v+k+3*b ≤ S.card ∧ 3*u+2*v+k+4*b ≤ value H S

private lemma split_cost (H : SimpleGraph (Vertex Q r)) (p : Finset (Vertex Q r)) :
    (spares p).card = (near H p).card + (far H p).card ∧
      value H (spares p) = (near H p).card * 2 + (far H p).card := by
  simp only [spares, near, far, value, card_eq_sum_ones, sum_filter, sum_mul,
    ← sum_add_distrib]
  constructor <;> refine sum_congr rfl (fun x _ => ?_) <;>
    by_cases hz : level x = 0 <;> by_cases he : H.Adj x (port Q r) <;>
    simp [price,raised,hz,he,fib_add_two]

private lemma near_info (h : x ∈ near H p) :
    x ∈ spares p ∧ H.Adj x (port Q r) ∧ price H x = 2 := by
  obtain ⟨hx,hl,he⟩ := mem_filter.mp h
  exact ⟨mem_filter.mpr ⟨hx,hl⟩,he,by simp [price,raised,hl,he,fib_add_two]⟩

private lemma far_info (h : x ∈ far H p) : x ∈ spares p ∧ price H x = 1 := by
  obtain ⟨hx,hl,he⟩ := mem_filter.mp h
  exact ⟨mem_filter.mpr ⟨hx,hl⟩,by simp [price,raised,hl,he]⟩

variable {b : ℕ}

/-- A port clique has zero loss margins. With cut expansion, promote
a distant pair while there are too few occupied neighbours. -/
structure Provider (H : SimpleGraph (Vertex Q r)) (b : ℕ) : Prop where
  path : PathEdges H
  promote : ∀ (p : Finset (Vertex Q r)), (near H p).card ≤ b →
    ((near H p).card = 0 ∨ (near H p).card < b) → 2 ≤ (far H p).card →
    2*b ≤ (far H p).card →
    ∃ x ∈ far H p, ∃ y ∈ far H p, ∃ z ∉ p, level z = 0 ∧ H.Adj z (port Q r) ∧
      H.Adj x y ∧ H.Adj y z
  mixed : ∀ (p : Finset (Vertex Q r)), 0 < (near H p).card → b ≤ (near H p).card →
    0 < (far H p).card → b ≤ (far H p).card →
    ∃ x ∈ far H p, ∃ y ∈ near H p, H.Adj x y
  double : ∀ (p : Finset (Vertex Q r)), 2 ≤ (near H p).card → b ≤ (near H p).card →
    ∃ x ∈ near H p, ∃ y ∈ near H p, H.Adj x y

lemma clique_provider (hs : PortClique H) : Provider H 0 where
  path := hs.path
  promote := by
    intro p ha _ hf _
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hf
    obtain ⟨z,hz,he⟩ := hs.link
    have hp : z ∉ p := fun h => (Nat.not_lt_of_ge ha)
      (card_pos.mpr ⟨z,mem_filter.mpr ⟨h,hz,he⟩⟩)
    have ly := (mem_filter.mp hy).2.1
    exact ⟨x,hx,y,hy,z,hp,hz,he,hs.clique _ _ (mem_filter.mp hx).2.1 ly hxy,
      hs.clique _ _ ly hz (by rintro rfl; exact hp (mem_filter.mp hy).1)⟩
  mixed := by
    intro p ha _ hf _
    obtain ⟨x,hx⟩ := card_pos.mp hf
    obtain ⟨y,hy⟩ := card_pos.mp ha
    exact ⟨x,hx,y,hy,hs.clique _ _ (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1
      (by rintro rfl; exact (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2)⟩
  double := by
    intro p h _
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h
    exact ⟨x,hx,y,hy,hs.clique _ _ (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1 hxy⟩

/-- Promote two distant pegs while the set of occupied port neighbours
is too small. The ordinary mass has slack whenever promotion is required. -/
lemma prepare {p : Finset (Vertex Q r)} (hs : Provider H b) (h : fuel H b k (spares p) u v) (hp : 0 < u+v) :
    ∃ q, ReflTransGen (Jump H) p q ∧ arm q = arm p ∧ fuel H b k (spares q) u v ∧
      0 < (near H q).card ∧ b ≤ (near H q).card := by
  by_cases good : 0 < (near H p).card ∧ b ≤ (near H p).card
  · exact ⟨p,.refl,rfl,h,good⟩
  obtain ⟨hm,hv⟩ := h
  obtain ⟨hc,hcost⟩ := split_cost H p
  obtain ⟨x,hx,y,hy,z,hz,hl,he,e,f⟩ :=
    hs.promote p (by omega) (by omega) (by omega) (by omega)
  obtain ⟨qx,px⟩ := far_info hx
  obtain ⟨qy,py⟩ := far_info hy
  have xa : x ∉ arm p := by simp [arm,(mem_filter.mp qx).2]
  have ya : y ∉ arm p := by simp [arm,(mem_filter.mp qy).2]
  obtain ⟨q,hq,ha,hb⟩ := jump_actual e f (mem_filter.mp qx).1 (mem_filter.mp qy).1 hz
  simp only [hl,lt_self_iff_false,ite_false,ite_true,erase_eq_of_notMem xa,
    erase_eq_of_notMem ya] at ha hb
  have pc : price H z = 2 := by simp [price,raised,hl,he,fib_add_two]
  have := (jump_weight (price H) e.ne qx qy (by simp [spares,hz]) hb).1
  have hy' := mem_erase.mpr ⟨e.ne.symm,qy⟩
  have := card_erase_add_one qx
  have := card_erase_add_one hy'
  have hsize : (spares q).card = (((spares p).erase x).erase y).card + 1 := by
    rw [hb,card_insert_of_notMem (by simp [spares,hz])]
  have hf : fuel H b k (spares q) u v := by
    unfold fuel value at *
    omega
  obtain ⟨w,hw,hw',hs'⟩ := prepare hs hf hp
  exact ⟨w,hw.head hq,hw'.trans ha,hs'⟩
termination_by (spares p).card
decreasing_by omega

lemma supply_pair (hs : Provider H b) : PairStep H (fuel H b k) := by
  intro p u v hc hf
  obtain ⟨q,hq,ha,⟨hm,hv⟩,hn,hb⟩ := prepare hs hf (by omega)
  obtain ⟨hcard,hcost⟩ := split_cost H q
  have choose : ∃ x ∈ spares q, ∃ y ∈ near H q, H.Adj x y ∧
      3*u+2*v+k+4*b + (price H x + price H y) ≤ value H (spares q) := by
    by_cases good : 0 < (far H q).card ∧ b ≤ (far H q).card
    · obtain ⟨x,hx,y,hy,e⟩ := hs.mixed q hn hb good.1 good.2
      obtain ⟨h,px⟩ := far_info hx
      have := (near_info hy).2.2
      exact ⟨x,h,y,hy,e,by omega⟩
    obtain ⟨x,hx,y,hy,e⟩ := hs.double q (by omega) hb
    obtain ⟨h,_,px⟩ := near_info hx
    have := (near_info hy).2.2
    exact ⟨x,h,y,hy,e,by omega⟩
  obtain ⟨x,hx,y,hy,e,h⟩ := choose
  obtain ⟨hy',f,_⟩ := near_info hy
  obtain ⟨w,hw,hw',hs'⟩ := admit_pair hx hy' e f (ha.symm ▸ hc)
  refine ⟨w,hq.trans hw,by rw [hw',ha],?_⟩
  have hy'' := mem_erase.mpr ⟨e.ne.symm,hy'⟩
  have := card_erase_add_one hx
  have := card_erase_add_one hy''
  have := sum_erase_add _ (price H) hx
  have := sum_erase_add _ (price H) hy''
  rw [hs']
  unfold fuel value at *
  omega

lemma supply_single (hs : Provider H b) : SingleStep H (fuel H b k) := by
  intro p z u v hz he hc hf
  obtain ⟨q,hq,ha,⟨hm,hv⟩,hn,_⟩ := prepare hs hf (by omega)
  obtain ⟨x,hx⟩ := card_pos.mp hn
  obtain ⟨hx',e,px⟩ := near_info hx
  obtain ⟨w,hw,hw',hs'⟩ := admit_single hs.path hx' e hz (ha.symm ▸ he) (ha.symm ▸ hc)
  refine ⟨w,hq.trans hw,by rw [hw',ha],?_⟩
  have := card_erase_add_one hx'
  have := sum_erase_add _ (price H) hx'
  rw [hs']
  unfold fuel value at *
  omega

/-- The cut argument uses the same neighbourhood estimate as the gap
lemma in TwoWeights. The requests here are independent of the arm length. -/
lemma dense_provider (hs : Supply H b) : Provider H b where
  path := hs.path
  promote := by
    intro p _ few _ enough
    have := hs.positive
    obtain ⟨D,hd,hD⟩ := hs.many
    let A := far H p
    let B := D \ p
    have low (x) (hx : x ∈ A) := (mem_filter.mp hx).2.1
    have low' (x) (hx : x ∈ B) := (hD x (mem_sdiff.mp hx).1).1
    have hb : b ≤ B.card := by
      have sub : D ∩ p ⊆ near H p := by
        intro x hx
        exact mem_filter.mpr ⟨(mem_inter.mp hx).2,hD x (mem_inter.mp hx).1⟩
      have := card_le_card sub
      have := card_sdiff_add_card_inter D p
      unfold B
      omega
    let C (y) := ∃ z ∈ B, H.Adj y z
    have hc : b ≤ (A.filter C).card := by
      by_contra! h
      have bad : b ≤ (A.filter (fun y => ¬C y)).card := by
        have := card_filter_add_card_filter_not (s := A) C
        change 2*b ≤ A.card at enough
        omega
      obtain ⟨y,hy,z,hz,e⟩ := hs.cut _ B
        (fun x hx => low x (mem_filter.mp hx).1) low' bad hb
      exact (mem_filter.mp hy).2 ⟨z,hz,e⟩
    obtain ⟨x,hx,y,hy,e⟩ := hs.cut A _ low (fun y hy => low y (mem_filter.mp hy).1)
      (show b ≤ (far H p).card by omega) hc
    obtain ⟨hy',z,hz,f⟩ := mem_filter.mp hy
    exact ⟨x,hx,y,hy',z,(mem_sdiff.mp hz).2,low' z hz,(hD z (mem_sdiff.mp hz).1).2,e,f⟩
  mixed := fun p _ ha _ hf => hs.cut (far H p) (near H p)
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.1) hf ha
  double := fun p _ ha => hs.cut (near H p) (near H p)
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.1) ha ha

lemma build_from (hl : ∀ x ∈ p, level x ≤ 1) (ht : T.Nonempty)
    (hp : ∀ x ∈ T, 0 < level x) :
    ∃ u v, Plan (arm p) T u v := by
  have only (x) (hx : x ∈ arm p) : x = port Q r := by
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    have := hl x hx
    exact unique_pos (by rw [port_level]; omega) (Nat.succ_pos 0)
  by_cases hc : port Q r ∈ arm p
  · have eq : arm p = start true ∅ := by
      ext x
      simp only [start,ite_true,mem_insert,notMem_empty,or_false]
      exact ⟨only x,fun h => h.symm ▸ hc⟩
    rw [eq]
    exact build true ht hp
  have eq : arm p = start false ∅ := by
    ext x
    simp [start]
    exact fun h => hc (only x h ▸ h)
  rw [eq]
  exact build false ht hp

lemma split_all (H : SimpleGraph (Vertex Q r)) (p : Finset (Vertex Q r)) :
    mass p = mass (arm p) + (spares p).card ∧
    value H p = value H (arm p) + value H (spares p) ∧
    reserve H p = pairs (arm p) + matchNum H (spares p) ∧
    (spares p).card ≤ value H (spares p) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [mass_parts,add_comm]; rfl
  · simp only [value,spares,arm,sum_filter,← sum_add_distrib]
    refine sum_congr rfl (fun x _ => ?_)
    by_cases h : level x = 0
    · simp [h]
    · simp [h,Nat.pos_of_ne_zero h]
  · rw [reserve_parts,add_comm]; rfl
  · obtain ⟨hc,hv⟩ := split_cost H p
    omega

lemma required (hs : H ≤ board Q r) (h : SetsArm H p T k) :
    mass T + k ≤ mass p ∧ value H T + k ≤ value H p ∧ pairs T ≤ reserve H p := by
  obtain ⟨q,hq,ha,hk⟩ := h
  subst T
  have monotone : mass q ≤ mass p ∧ value H q ≤ value H p ∧ reserve H q ≤ reserve H p := by
    clear hk
    induction hq with
    | refl => exact ⟨le_rfl,le_rfl,le_rfl⟩
    | tail _ hj ih =>
      exact ⟨(mass_jump hs hj).trans ih.1,(value_le hs hj).trans ih.2.1,
        (reserve_jump hs hj).trans ih.2.2⟩
  obtain ⟨hm,hv,hr,hc⟩ := split_all H q
  omega

lemma sufficient (hs : Provider H b) (hl : ∀ x ∈ p, level x ≤ 1)
    (ht : T.Nonempty) (hp : ∀ x ∈ T, 0 < level x)
    (hm : mass T + k + 3*b ≤ mass p) (hv : value H T + k + 4*b ≤ value H p) :
    SetsArm H p T k := by
  obtain ⟨u,v,h⟩ := build_from hl ht hp
  obtain ⟨hm',hv',_⟩ := h.counts H
  obtain ⟨hc,hd,_⟩ := split_all H p
  have hf : fuel H b k (spares p) (u+0) (v+0) := by unfold fuel; omega
  obtain ⟨q,hq,ha,hf'⟩ := h.execute hs.path (supply_pair hs) (supply_single hs) rfl hf
  exact ⟨q,hq,ha,by have := hf'.1; omega⟩

end Targets

/-- A clique of spares with a nonempty port neighbourhood.
Both costs include the requested residual spare count. -/
theorem clique_targets (hs : PortClique H) (hl : ∀ x ∈ p, level x ≤ 1)
    (ht : T.Nonempty) (hp : ∀ x ∈ T, 0 < level x) :
    SetsArm H p T k ↔ mass T + k ≤ mass p ∧ value H T + k ≤ value H p := by
  constructor
  · intro h
    obtain ⟨hm,hv,_⟩ := Targets.required hs.sub h
    exact ⟨hm,hv⟩
  · rintro ⟨hm,hv⟩
    exact Targets.sufficient (Targets.clique_provider hs) hl ht hp (by simpa) (by simpa)

/-- In a cone the matching test is the only obstruction besides
ordinary mass, even when prescribing every positive level at once. -/
theorem cone_targets (hs : Cone H) (hl : ∀ x ∈ p, level x ≤ 1)
    (ht : T.Nonempty) (hp : ∀ x ∈ T, 0 < level x) :
    SetsArm H p T k ↔ mass T + k ≤ mass p ∧ (∑ x ∈ T, fib (level x)) ≤ reserve H p := by
  constructor
  · intro h
    obtain ⟨hm,_,hr⟩ := Targets.required hs.sub h
    exact ⟨hm,hr⟩
  rintro ⟨hm,hr⟩
  obtain ⟨u,v,h⟩ := Targets.build_from hl ht hp
  obtain ⟨hm',_,hr'⟩ := h.counts H
  obtain ⟨hc,_,hd,_⟩ := Targets.split_all H p
  change Targets.pairs T ≤ reserve H p at hr
  have hf : Targets.coneFuel H k (spares p) (u+0) (v+0) := by
    unfold Targets.coneFuel
    omega
  obtain ⟨q,hq,ha,hf'⟩ := h.execute (fun x y _ => hs.path x y)
    (Targets.cone_pair hs) (Targets.cone_single hs) rfl hf
  exact ⟨q,hq,ha,by have := hf'.1; omega⟩

/-- The same margins as for single delivery suffice for arbitrary
simultaneous prescribed goals on an initially clear arm. -/
theorem dense_targets {b : ℕ} (hs : Supply H b) (hl : ∀ x ∈ p, level x ≤ 1)
    (ht : T.Nonempty) (hp : ∀ x ∈ T, 0 < level x)
    (hm : mass T + k + 3*b ≤ mass p) (hv : value H T + k + 4*b ≤ value H p) :
    SetsArm H p T k :=
  Targets.sufficient (Targets.dense_provider hs) hl ht hp hm hv

#print axioms clique_targets
#print axioms cone_targets
#print axioms dense_targets

end
end EdgeLoss.Delivery
