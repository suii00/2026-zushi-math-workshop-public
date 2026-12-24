module

public import Mathlib
public import EdgeLoss.Branch

@[expose] public section

/-!
# Two units of exterior weight are necessary

A quotient of a play after deleting the edge between the hubs. The two
sides are distinguished, and the first path vertex is kept separate from
the rest of the exterior. A root hole is recorded immediately after its
forced first jump. The abstraction takes the local inequalities for a
jump as input. It does not assume any bound on a whole play or on its
number of crossings.
-/

namespace EdgeLoss.TwoVisits
open Relation

structure Side where
  score : ℤ
  full : Bool

structure State where
  side : Bool → Side
  center : Bool
  first : Bool
  rest : ℕ

/-- Two hub contributions plus the branch scores, the center and the offset. -/
def W (s : State) : ℤ :=
  2 + (s.side true).score + (s.side false).score + s.center.toNat

/-- Weight of holes on the path and in the core. -/
def E (Z : ℤ) (s : State) : ℤ := s.rest + if s.first then 0 else Z

def potential (Z : ℤ) (s : State) : ℤ := Z * W s - E Z s

def Closed (s : State) : Prop :=
  s.center = true ∧ ∀ b, (s.side b).full = true ∧ (s.side b).score = 2

def Cap (a : Side) (k : ℤ) : Prop := a.full = true ∨ a.score ≤ k

/-- On a weight-preserving internal move, opening a full side leaves
score at most one. Already open sides cannot gain. -/
def Internal (a b : Side) : Prop :=
  (a.full = true → b.full = true ∨ b.score ≤ 1) ∧
  (a.full = false → b.score ≤ a.score)

variable {s t : State} {Z Y : ℤ}

/-- Z and Y are the weights of the first two exterior vertices. For a
one-vertex path the second weight is that of an attachment vertex.
The four crossing rules are listed in the order of the proof table. -/
inductive Step (Z Y : ℤ) (s t : State) : Prop
  | inside (hole : ¬Closed s) (same : t.first = s.first) (rest : t.rest = s.rest)
      (le : W t ≤ W s)
      (eq : W t = W s → ∀ b, Internal (s.side b) (t.side b))
  | outside (hole : 0 < E Z s) (side : t.side = s.side) (center : t.center = s.center)
      (le : E Z s ≤ E Z t)
      (fill : s.first = false → s.rest = 0 → t.first = true)
      (empty : s.first = true → t.first = false → E Z s + Z ≤ E Z t)
  | toHub (b : Bool) (openHub : (s.side b).full = false)
      (gain : (t.side b).score = (s.side b).score + 2) (other : t.side (!b) = s.side (!b))
      (d : s.center = true) (d' : t.center = false)
      (f : s.first = true) (f' : t.first = false) (rest : t.rest = s.rest)
  | toCenter (side : t.side = s.side) (d : s.center = false) (d' : t.center = true)
      (f : s.first = true) (f' : t.first = false) (rest : (t.rest : ℤ) = s.rest + Y)
  | fromHub (b : Bool)
      (loss : (t.side b).score = (s.side b).score - 2) (other : t.side (!b) = s.side (!b))
      (d : s.center = true) (d' : t.center = false)
      (f : s.first = false) (f' : t.first = true) (rest : t.rest = s.rest)
  | fromCenter (side : t.side = s.side) (d : s.center = true) (d' : t.center = false)
      (f : s.first = true) (f' : t.first = false) (rest : (s.rest : ℤ) = t.rest + Y)

/-- Initial hole outside the trunk, or a trunk hole after the
normalization of a root hole described above. -/
def Start (s : State) : Prop :=
  Closed s ∨ (s.first = true ∧ s.rest = 0 ∧ W s ≤ 6 ∧ ∀ b, Cap (s.side b) 1)

/-- Both sides and the core contain edges. Independence forces holes
there and precludes simultaneous occupancy of the center and t₁. -/
def Terminal (s : State) : Prop :=
  (∀ b, (s.side b).full = false) ∧ 0 < s.rest ∧
  (s.center = true → s.first = false)

/-- Before the first expensive crossing both sides have the ordinary
bound, with the exception of a full side not yet opened. Only one of
them can have received a jump over the center. -/
private def Sides (Z : ℤ) (s : State) : Prop :=
  ((∀ b, Cap (s.side b) 1) ∧ (E Z s = 0 ∨ Z ≤ E Z s)) ∨
    ∃ b, Cap (s.side b) 3 ∧ Cap (s.side (!b)) 1 ∧ Z ≤ E Z s ∧
      (s.first = true ∨ s.rest = 0)

private def Safe (Z : ℤ) (s : State) : Prop :=
  potential Z s ≤ 6 * Z ∧
    (potential Z s ≤ 5 * Z ∨ 2 * Z ≤ E Z s ∨ Sides Z s)

private theorem carry {a b : Side} {k : ℤ} (hi : Internal a b)
    (hk : 1 ≤ k) (ha : Cap a k) : Cap b k := by
  rcases hf : a.full with _|_
  · exact Or.inr ((hi.2 hf).trans (ha.resolve_left (by simp [hf])))
  exact (hi.1 hf).imp_right (fun h => h.trans hk)

private theorem toHub_eq {b : Bool} (ha : (t.side b).score = (s.side b).score + 2)
    (hb : t.side (!b) = s.side (!b)) (hd : s.center = true) (hd' : t.center = false) :
    W t = W s + 1 := by
  cases b <;> simp at hb <;> simp [W,hd,hd',ha,hb] <;> omega

private theorem fromHub_eq {b : Bool} (ha : (t.side b).score = (s.side b).score - 2)
    (hb : t.side (!b) = s.side (!b)) (hd : s.center = true) (hd' : t.center = false) :
    W t = W s - 3 := by
  cases b <;> simp at hb <;> simp [W,hd,hd',ha,hb] <;> omega

private theorem cheap (hz : 0 < Z) (h : potential Z t ≤ 5 * Z) : Safe Z t :=
  ⟨by linarith, Or.inl h⟩

private theorem step_safe (hz : 0 < Z) (hy : 0 < Y) (hyz : Y ≤ Z)
    (hs : Safe Z s) (st : Step Z Y s t) : Safe Z t := by
  obtain ⟨hp,hs⟩ := hs
  cases st with
  | inside _ same rest le eq =>
    have he : E Z t = E Z s := by simp [E,same,rest]
    rcases le.eq_or_lt with h|h
    · have hv : potential Z t = potential Z s := by simp [potential,he,h]
      unfold Safe
      rw [hv,he]
      refine ⟨hp,hs.imp_right (Or.imp_right ?_)⟩
      rintro (⟨all,hzero⟩ | ⟨b,hb,hb',h₁,h₂⟩)
      · exact .inl ⟨fun b => carry (eq h b) le_rfl (all b),by rwa [he]⟩
      exact .inr ⟨b,carry (eq h b) (by decide) hb,carry (eq h (!b)) le_rfl hb',
        by rwa [he],by rwa [same,rest]⟩
    · have hle := mul_le_mul_of_nonneg_left (show W t + 1 ≤ W s by omega) hz.le
      apply cheap hz
      unfold potential at *
      linarith
  | outside hole side center le fill empty =>
    have hw : W t = W s := by simp [W,side,center]
    have hv : potential Z t ≤ potential Z s := by unfold potential; rw [hw]; linarith
    refine ⟨hv.trans hp,?_⟩
    rcases hs with low | big | ⟨all,hzero⟩ | ⟨b,hb,hb',h₁,h₂⟩
    · exact .inl (hv.trans low)
    · exact .inr (.inl (big.trans le))
    · exact .inr (.inr (.inl ⟨by rwa [side],Or.inr ((hzero.resolve_left hole.ne').trans le)⟩))
    by_cases ht : 2 * Z ≤ E Z t
    · exact .inr (.inl ht)
    refine .inr (.inr (.inr ⟨b,by rwa [side],by rwa [side],h₁.trans le,Or.inl ?_⟩))
    cases hf : s.first with
    | false => exact fill hf (h₂.resolve_left (by simp [hf]))
    | true =>
      by_contra! h
      linarith [empty hf (Bool.eq_false_iff.mpr h)]
  | toHub b openHub gain other d d' f f' rest =>
    have hw := toHub_eq gain other d d'
    have he : E Z t = E Z s + Z := by simp [E,rest,f,f']
    have hv : potential Z t = potential Z s := by unfold potential; rw [hw,he]; ring
    refine ⟨hv.le.trans hp,?_⟩
    rcases hs with low | big | ⟨all,hzero⟩ | ⟨b',_,_,h₁,_⟩
    · exact .inl (hv.le.trans low)
    · exact .inr (.inl (by linarith))
    · rcases hzero with heq|hzero
      · have hn : s.rest = 0 := by simpa [E,f] using heq
        have h := (all b).resolve_left (by simp [openHub])
        exact .inr (.inr (.inr ⟨b,Or.inr (by omega),by rw [other]; exact all _,
          by simp [E,f',rest,hn],Or.inr (rest.trans hn)⟩))
      exact .inr (.inl (by linarith))
    · exact .inr (.inl (by linarith))
  | toCenter side d d' f f' rest =>
    have hw : W t = W s + 1 := by simp [W,side,d,d']
    have he : E Z t = E Z s + Z + Y := by simp [E,f,f',rest]; ring
    have hv : potential Z t ≤ potential Z s := by unfold potential; rw [hw,he]; linarith
    refine ⟨hv.trans hp,?_⟩
    rcases hs with low | big | ⟨all,hzero⟩ | ⟨_,_,_,h₁,_⟩
    · exact .inl (hv.trans low)
    · exact .inr (.inl (by linarith))
    · exact .inr (.inr (.inl ⟨by rwa [side],Or.inr (by rcases hzero with h|h <;> linarith)⟩))
    · exact .inr (.inl (by linarith))
  | fromHub b loss other d d' f f' rest =>
    have hw := fromHub_eq loss other d d'
    have he : E Z t = E Z s - Z := by simp [E,rest,f,f']
    apply cheap hz
    unfold potential at *
    rw [hw,he]
    linarith
  | fromCenter side d d' f f' rest =>
    have hw : W t = W s - 1 := by simp [W,side,d,d']
    have he : E Z s = E Z t - Z + Y := by simp [E,f,f',rest]
    apply cheap hz
    unfold potential at *
    rw [hw]
    linarith

private theorem closed_step (hz : 0 < Z) (hs : Closed s)
    (st : Step Z Y s t) : Closed t ∨ Safe Z t := by
  obtain ⟨hd,hs⟩ := hs
  cases st with
  | inside hole _ _ _ _ => exact False.elim (hole ⟨hd,hs⟩)
  | outside _ side center _ _ _ => exact .inl ⟨center.trans hd,by rwa [side]⟩
  | toHub b openHub _ _ _ _ _ _ _ => simp [(hs b).1] at openHub
  | toCenter _ d _ _ _ _ => simp [hd] at d
  | fromHub b loss other d d' _ f' _ =>
    have he : 0 ≤ E Z t := by simp [E,f']
    have hw : W t = 4 := by
      rw [fromHub_eq loss other d d']
      norm_num [W,hd,(hs true).2,(hs false).2]
    right
    apply cheap hz
    unfold potential
    rw [hw]
    linarith
  | fromCenter side _ d' _ f' _ =>
    have he : Z ≤ E Z t := by simp [E,f']
    have hw : W t = 6 := by norm_num [W,d',side,(hs true).2,(hs false).2]
    right
    apply cheap hz
    unfold potential
    rw [hw]
    linarith

private theorem terminal_safe (hz : 0 < Z) (hy : 0 < Y) (hyz : Y ≤ Z)
    (start : Start s) (play : ReflTransGen (Step Z Y) s t) (fin : Terminal t) : Safe Z t := by
  have reachable : Closed t ∨ Safe Z t := by
    clear fin
    induction play with
    | refl =>
      rcases start with h|⟨f,r,w,c⟩
      · exact .inl h
      have he : E Z s = 0 := by simp [E,f,r]
      refine .inr ⟨?_,.inr (.inr (.inl ⟨c,Or.inl he⟩))⟩
      unfold potential
      rw [he]
      linarith [mul_le_mul_of_nonneg_left w hz.le]
    | tail _ step ih =>
      rcases ih with h|h
      · exact closed_step hz h step
      exact .inr (step_safe hz hy hyz h step)
  exact reachable.resolve_left fun h => by simpa [fin.1 true] using (h.2 true).1

private theorem cap_of_open {a : Side} {k : ℤ} (ha : a.full = false)
    (h : Cap a k) : a.score ≤ k := h.resolve_left (by simp [ha])

/-- The potential bound alone yields only Z in the case W = 7.
Tracking which side received a jump and when the first path vertex
was emptied yields a second Z. -/
theorem two_visits (hz : 0 < Z) (hy : 0 < Y) (hyz : Y ≤ Z)
    (start : Start s) (play : ReflTransGen (Step Z Y) s t)
    (fin : Terminal t) (hw : 7 ≤ W t) : 2 * Z ≤ E Z t := by
  have safe := terminal_safe hz hy hyz start play fin
  rcases safe.2 with low | big | ⟨all,_⟩ | ⟨b,h₁,h₂,_,front⟩
  · unfold potential at low
    linarith [mul_le_mul_of_nonneg_left hw hz.le]
  · exact big
  · have ha := cap_of_open (fin.1 true) (all true)
    have hb := cap_of_open (fin.1 false) (all false)
    cases hd : t.center <;> simp [W,hd] at hw <;> omega
  · have ha := cap_of_open (fin.1 b) h₁
    have hb := cap_of_open (fin.1 (!b)) h₂
    have hf := front.resolve_right fin.2.1.ne'
    have hd : t.center = false := Bool.eq_false_iff.mpr fun h => by
      have := fin.2.2 h
      simp [hf] at this
    cases b <;> simp [W,hd] at hw ha hb <;> omega

/-- If at most J units are needed for the occupied path at maximum
cardinality, and J is less than 2Z, a missed peg on the path or in
the core pays for the extra unit in the r = 1 case as well. -/
theorem supply_bound {r i j α J total : ℤ}
    (hz : 0 < Z) (hy : 0 < Y) (hyz : Y ≤ Z)
    (start : Start s) (play : ReflTransGen (Step Z Y) s t) (fin : Terminal t)
    (hr : 1 ≤ r) (hi : 0 ≤ i) (hj : 0 ≤ j) (hJ : J < 2*Z)
    (target : 6 + r + 3*(i+j) ≤ W t)
    (outside : E Z t + (if i = 0 ∧ j = 0 then J else 0) + α - j ≤ total) :
    max 2 r * Z + J + α ≤ total := by
  have hp := (terminal_safe hz hy hyz start play fin).1
  unfold potential at hp
  have hh := mul_le_mul_of_nonneg_right target hz.le
  have hmul : i+j ≤ (i+j)*Z := by
    nlinarith [mul_nonneg (show 0 ≤ i+j by omega) (show 0 ≤ Z-1 by omega)]
  by_cases h : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := h
    simp only [and_self,ite_true] at outside
    rcases le_total 2 r with h|h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith [two_visits hz hy hyz start play fin (by omega)]
  have hi' : 1 ≤ i+j := by omega
  have hmul' := mul_le_mul_of_nonneg_right hi' hz.le
  have hmax : max 2 r * Z ≤ (r+1)*Z :=
    mul_le_mul_of_nonneg_right (by omega) hz.le
  have hmore := mul_nonneg (show 0 ≤ i+j-1 by omega) (show 0 ≤ Z-1 by omega)
  have hJ' : J+1 ≤ 2*Z := by omega
  rw [ite_eq_right h] at outside
  linarith

open Finset

/-- Information remaining from a terminal configuration, after forgetting
the labels of the leaves. The two hubs are separate from the roots. -/
structure Endgame (ι : Type) where
  peg : ι → Bool
  holes : ι → ℕ
  left : Bool
  right : Bool
  center : Bool

variable {ι : Type} [Fintype ι] (g : Endgame ι)

def Endgame.surplus : ℤ :=
  (g.left.toNat : ℤ) + g.right.toNat + g.center.toNat +
    ∑ x, ((g.peg x).toNat - (g.holes x : ℤ))

def Endgame.weight : ℤ :=
  2 + 2*((g.left.toNat : ℤ) + g.right.toNat) + g.center.toNat +
    ∑ x, w (g.peg x) (g.holes x)

def Endgame.independent : Prop :=
  g.left.toNat + g.center.toNat ≤ 1 ∧ g.right.toNat + g.center.toNat ≤ 1 ∧
  ∀ x, g.peg x = true → 2 ≤ g.holes x

theorem terminal_weight (hind : g.independent) :
    Fintype.card ι + 3*g.surplus ≤ g.weight := by
  have ht := trunk_terminal _ _ _ hind.1 hind.2.1
  have hb : ∑ x, (1 + 3*((g.peg x).toNat - (g.holes x : ℤ))) ≤
      ∑ x, w (g.peg x) (g.holes x) :=
    sum_le_sum fun x _ => branch_terminal _ _ (hind.2.2 x)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one] at hb
  unfold Endgame.weight Endgame.surplus
  omega

/-! ## From a trace and a terminal peg count to a supply threshold

Positions on the path are numbered from the core, starting at zero.
The branch multiplicities need not be equal. The terminal projection
below uses the number of roots and the surplus over the leaf count,
so there is no restriction to branches with exactly two leaves.
-/

def pathWeight (b : ℕ) (I : Finset ℕ) : ℤ := ∑ i ∈ I, (Nat.fib (i+b+2) : ℤ)

def packed (b d : ℕ) : ℤ := ∑ i ∈ range d, (Nat.fib (2*i+b+2) : ℤ)

theorem weight_all (b l : ℕ) :
    pathWeight b (range l) + Nat.fib (b+3) = Nat.fib (l+b+3) := by
  induction l with
  | zero => simp [pathWeight]
  | succ l ih =>
    unfold pathWeight at *
    rw [sum_range_succ,show l+1+b+3 = l+b+2+2 by omega,Nat.fib_add_two (n := l+b+2),
      show l+b+2+1 = l+b+3 by rfl]
    omega

theorem weight_packed (b d : ℕ) :
    packed b d + Nat.fib (b+1) = Nat.fib (2*d+b+1) := by
  induction d with
  | zero => simp [packed]
  | succ d ih =>
    unfold packed at *
    rw [sum_range_succ,show 2*(d+1)+b+1 = 2*d+b+1+2 by omega,Nat.fib_add_two (n := 2*d+b+1),
      show 2*d+b+1+1 = 2*d+b+2 by rfl]
    omega

def OnPath (l : ℕ) (I : Finset ℕ) : Prop :=
  (∀ i ∈ I, i < l) ∧ ∀ i ∈ I, i+1 ∉ I

theorem path_cap {l : ℕ} {I : Finset ℕ} (b : ℕ) (h : OnPath l I) :
    I.card ≤ (l+1)/2 ∧
    (I.card = (l+1)/2 → packed b ((l+1)/2) ≤ pathWeight b I) := by
  let f (x : ℕ) := x/2
  have hinj : Set.InjOn f (I : Set ℕ) := by
    intro i hi j hj he
    have h₁ : i+1 ≠ j := fun e => h.2 i hi (e.symm ▸ hj)
    have h₂ : j+1 ≠ i := fun e => h.2 j hj (e.symm ▸ hi)
    unfold f at he
    omega
  have hs : I.image f ⊆ range ((l+1)/2) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [mem_range]
    have := h.1 i hi
    unfold f
    omega
  refine ⟨by simpa [card_image_of_injOn hinj] using card_le_card hs,?_⟩
  intro he
  have eq := eq_of_subset_of_card_le hs (by rw [card_range,card_image_of_injOn hinj,he])
  unfold packed pathWeight
  rw [← eq,sum_image hinj]
  apply sum_le_sum
  intro i _
  exact_mod_cast (Nat.fib_mono (show 2*f i+b+2 ≤ i+b+2 by unfold f; omega))

private theorem packed_lt (b l : ℕ) :
    packed b ((l+1)/2) < 2 * (Nat.fib (l+b+1) : ℤ) := by
  have h₁ := weight_packed b ((l+1)/2)
  have h₂ := Nat.fib_mono (show 2*((l+1)/2)+b+1 ≤ l+b+2 by omega)
  have h₃ := Nat.fib_mono (show l+b ≤ l+b+1 by omega)
  have h₄ := Nat.fib_pos.mpr (show 0 < b+1 by omega)
  rw [Nat.fib_add_two] at h₂
  omega

/-- The game-specific interface. The terminal exterior weights of the q
remaining core pegs are bounded below by q. Supply is N or N+c. -/
def Trace (l b : ℕ) (I : Finset ℕ) (q supply : ℤ) : Prop :=
  ∃ s t, Start s ∧
    ReflTransGen (Step (Nat.fib (l+b+1)) (Nat.fib (l+b))) s t ∧
    Terminal t ∧ W t = g.weight ∧
    E (Nat.fib (l+b+1)) t + pathWeight b I + q ≤ pathWeight b (range l) + supply

variable {l b : ℕ} {I : Finset ℕ} {q supply α k : ℤ}

private theorem with_weight {J bonus : ℤ} (hJ : J+bonus < 2 * (Nat.fib (l+b+1) : ℤ))
    (hb : 0 ≤ bonus)
    (packed_lower : q = α → I.card = (l+1)/2 → J ≤ pathWeight b I)
    (hl : 1 ≤ l) (hind : g.independent) (hp : OnPath l I) (hq : q ≤ α)
    (hr : 1 ≤ (Fintype.card ι : ℤ) - 3*k - 3)
    (target : 1 + ((l+1)/2 : ℕ) + α - k ≤ g.surplus + I.card + q)
    (tr : Trace g l b I (q + if q = α then bonus else 0) supply) :
    max 2 ((Fintype.card ι : ℤ) - 3*k - 3) * Nat.fib (l+b+1) +
      (J+bonus) + α ≤ pathWeight b (range l) + supply := by
  obtain ⟨s,t,start,play,fin,hw,hpgt⟩ := tr
  have hcount := (path_cap b hp).1
  have hy : 0 < (Nat.fib (l+b) : ℤ) := by exact_mod_cast Nat.fib_pos.mpr (show 0 < l+b by omega)
  have hyz : (Nat.fib (l+b) : ℤ) ≤ Nat.fib (l+b+1) := by
    exact_mod_cast Nat.fib_mono (show l+b ≤ l+b+1 by omega)
  refine supply_bound (lt_of_lt_of_le hy hyz) hy hyz start play fin hr
    (i := ((l+1)/2 : ℕ) - (I.card : ℤ)) (j := α-q)
    (by omega) (by omega) hJ ?_ ?_
  · have := terminal_weight g hind
    omega
  split
  · have hqa : q = α := by omega
    have := packed_lower hqa (by omega)
    rw [ite_eq_left hqa] at hpgt
    omega
  · have h₀ : 0 ≤ pathWeight b I := sum_nonneg fun _ _ => by positivity
    split at hpgt <;> omega

theorem trace_bound (hl : 1 ≤ l) (hind : g.independent) (hp : OnPath l I) (hq : q ≤ α)
    (hr : 1 ≤ (Fintype.card ι : ℤ) - 3*k - 3)
    (target : 1 + ((l+1)/2 : ℕ) + α - k ≤ g.surplus + I.card + q)
    (tr : Trace g l b I q supply) :
    max 2 ((Fintype.card ι : ℤ) - 3*k - 3) * Nat.fib (l+b+1) +
      packed b ((l+1)/2) + α ≤ pathWeight b (range l) + supply := by
  simpa using with_weight g (J := packed b ((l+1)/2)) (bonus := 0) (b := b)
    (supply := supply) (by simpa using packed_lt b l) le_rfl (fun _ => (path_cap b hp).2)
    hl hind hp hq hr target (by simpa using tr)

/-- This includes the third weight, with b = 3. The core then has
total weight N+2c+|B|, where B is the set of non-ports adjacent to
at least one port. -/
theorem usual {r : ℤ} (hl : 1 ≤ l) (hind : g.independent)
    (hp : OnPath l I) (hq : q ≤ α) (hr : 1 ≤ r)
    (heq : r = (Fintype.card ι : ℤ) - 3*k - 3)
    (target : 1 + ((l+1)/2 : ℕ) + α - k ≤ g.surplus + I.card + q)
    (tr : Trace g l b I q supply) :
    let s := max 2 r
    let Z : ℤ := Nat.fib (l+b+1)
    let Z' : ℤ := Nat.fib (l+b+2)
    if Even l then s*Z - Z' + Nat.fib (b+2) + α ≤ supply
    else (s-1)*Z + Nat.fib (b+2) + α ≤ supply := by
  have ht := trace_bound g hl hind hp hq (by omega) target tr
  rw [← heq] at ht
  have hu := weight_all b l
  have hj := weight_packed b ((l+1)/2)
  have hf : (Nat.fib (l+b+3) : ℤ) = Nat.fib (l+b+1) + (Nat.fib (l+b+2) : ℤ) := by
    exact_mod_cast Nat.fib_add_two (n := l+b+1)
  have hc : (Nat.fib (b+3) : ℤ) = Nat.fib (b+1) + (Nat.fib (b+2) : ℤ) := by
    exact_mod_cast Nat.fib_add_two (n := b+1)
  dsimp only
  simp only [Nat.even_iff]
  split
  · rw [show 2*((l+1)/2) = l by omega] at hj
    linarith
  · rw [show 2*((l+1)/2)+b+1 = l+b+2 by omega] at hj
    linarith

/-- On an even path at full independence number, forbidding the
last vertex shifts the extremal packing by one. -/
theorem path_without_last (b : ℕ) (he : Even l) (h : OnPath l I) (h₀ : 0 ∉ I)
    (hcard : I.card = (l+1)/2) :
    packed (b+1) ((l+1)/2) ≤ pathWeight b I := by
  let f (i : ℕ) := i-1
  have pos (i : ℕ) (hi : i ∈ I) : 1 ≤ i :=
    Nat.one_le_iff_ne_zero.mpr (by rintro rfl; contradiction)
  have hinj : Set.InjOn f (I : Set ℕ) := by
    intro i hi j hj eq
    have := pos i hi
    have := pos j hj
    unfold f at eq
    omega
  have hp : OnPath (l-1) (I.image f) := by
    constructor
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have := h.1 i hi
      have := pos i hi
      unfold f
      omega
    intro x hx hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,hij⟩ := mem_image.mp hn
    have := pos i hi
    have := pos j hj
    unfold f at hij
    exact h.2 i hi (by rwa [show i+1 = j by omega])
  have eq : (l-1+1)/2 = (l+1)/2 := by rw [Nat.even_iff] at he; omega
  have hw := (path_cap (b+1) hp).2 (by rw [card_image_of_injOn hinj,hcard,eq])
  rw [eq] at hw
  refine hw.trans ?_
  unfold pathWeight
  rw [sum_image hinj]
  apply sum_le_sum
  intro i hi
  have := pos i hi
  rw [show f i + (b+1) + 2 = i+b+2 by unfold f; omega]

/-- If reaching the core cap forces t_ℓ empty on an even path, the
supply threshold rises. A bonus records the extra core weight paid by
a maximum independent set. Zero gives the unpriced version. -/
theorem forced_weight {r bonus : ℤ} (hl : 1 ≤ l) (he : Even l)
    (hind : g.independent) (hp : OnPath l I) (hq : q ≤ α)
    (last : q = α → 0 ∉ I) (hr : 1 ≤ r)
    (heq : r = (Fintype.card ι : ℤ) - 3*k - 3)
    (target : 1 + ((l+1)/2 : ℕ) + α - k ≤ g.surplus + I.card + q)
    (hb : 0 ≤ bonus) (hb' : bonus < Nat.fib (b+2))
    (tr : Trace g l b I (q + if q = α then bonus else 0) supply) :
    (max 2 r - 1) * (Nat.fib (l+b+1) : ℤ) + Nat.fib (b+1) + bonus + α ≤ supply := by
  have hu := weight_all b l
  have hj := weight_packed (b+1) ((l+1)/2)
  have hpar := Nat.even_iff.mp he
  rw [show 2*((l+1)/2)+(b+1)+1 = l+b+2 by omega,show b+1+1 = b+2 by rfl] at hj
  have hJ : packed (b+1) ((l+1)/2) + bonus < 2 * (Nat.fib (l+b+1) : ℤ) := by
    have h₁ := Nat.fib_mono (show l+b ≤ l+b+1 by omega)
    have h₂ := Nat.fib_add_two (n := l+b)
    omega
  have ht := with_weight g hJ hb (fun h => path_without_last b he hp (last h))
    hl hind hp hq (by omega) target tr
  rw [← heq] at ht
  have hf : (Nat.fib (l+b+3) : ℤ) = Nat.fib (l+b+1) + (Nat.fib (l+b+2) : ℤ) := by
    exact_mod_cast Nat.fib_add_two (n := l+b+1)
  have hc : (Nat.fib (b+3) : ℤ) = Nat.fib (b+1) + (Nat.fib (b+2) : ℤ) := by
    exact_mod_cast Nat.fib_add_two (n := b+1)
  linarith

/-- Pair of unpriced bounds, using only q as a lower bound on the
weight of the surviving core. -/
theorem forced {N c r : ℤ} (hl : 1 ≤ l) (he : Even l) (hind : g.independent)
    (hp : OnPath l I) (hq : q ≤ α) (last : q = α → 0 ∉ I)
    (hr : 1 ≤ r) (heq : r = (Fintype.card ι : ℤ) - 3*k - 3)
    (target : 1 + ((l+1)/2 : ℕ) + α - k ≤ g.surplus + I.card + q)
    (m : Trace g l 1 I q N) (v : Trace g l 2 I q (N+c)) :
    (max 2 r - 1) * (Nat.fib (l+2) : ℤ) + 1 + α ≤ N ∧
    (max 2 r - 1) * (Nat.fib (l+3) : ℤ) + 2 + α ≤ N+c := by
  have hm := forced_weight g (b := 1) (supply := N) (bonus := 0) hl he hind hp hq last hr
    heq target le_rfl (by decide) (by simpa using m)
  have hv := forced_weight g (b := 2) (supply := N+c) (bonus := 0) hl he hind hp hq last hr
    heq target le_rfl (by decide) (by simpa using v)
  rw [show (Nat.fib (1+1) : ℤ) = 1 by decide,add_zero] at hm
  rw [show (Nat.fib (2+1) : ℤ) = 2 by decide,add_zero] at hv
  exact ⟨hm,hv⟩

/-- Both necessary inequalities, including the extra unit at r = 1,
from the two traces of a game. The parity is the number of internal
path vertices. No parity is required of either branch count. -/
theorem necessary {N c r : ℤ} (hl : 1 ≤ l) (hind : g.independent)
    (hp : OnPath l I) (hq : q ≤ α) (hr : 1 ≤ r)
    (heq : r = (Fintype.card ι : ℤ) - 3*k - 3)
    (target : 1 + ((l+1)/2 : ℕ) + α - k ≤ g.surplus + I.card + q)
    (m : Trace g l 1 I q N) (v : Trace g l 2 I q (N+c)) :
    let s := max 2 r
    let P : ℤ := Nat.fib (l+2)
    let P' : ℤ := Nat.fib (l+3)
    if Even l then
      s*P - P' + 2 + α ≤ N ∧ s*P' - (P+P') + 3 + α ≤ N+c
    else
      (s-1)*P + 2 + α ≤ N ∧ (s-1)*P' + 3 + α ≤ N+c := by
  have hm := usual g hl hind hp hq hr heq target m
  have hv := usual g hl hind hp hq hr heq target v
  have h : (Nat.fib (l+4) : ℤ) = Nat.fib (l+2) + (Nat.fib (l+3) : ℤ) := by
    exact_mod_cast Nat.fib_add_two (n := l+2)
  dsimp only at hm hv ⊢
  rw [show (Nat.fib (1+2) : ℤ) = 2 by decide] at hm
  rw [show (Nat.fib (2+2) : ℤ) = 3 by decide] at hv
  split <;> rename_i he
  · rw [ite_eq_left he] at hm hv
    constructor <;> linarith
  · rw [ite_eq_right he] at hm hv
    constructor <;> linarith

/-! ## Attachments meeting every maximum independent set

The second and third tests gain one and two additional units,
respectively. At maximum core occupancy at least one surviving peg is
on a port. Below maximum occupancy the deficit argument absorbs these
units. No penalty is charged to the first test.
-/

variable {X : Type} [Fintype X] [DecidableEq X]
  {Q : SimpleGraph X} {A T : Finset X}

def Hits (Q : SimpleGraph X) (A : Finset X) : Prop :=
  ∀ S : Finset X, Q.IsIndepSet (S : Set X) → S.card = Q.indepNum → (S ∩ A).Nonempty

private theorem hit_weight {r bonus paid : ℤ}
    (hl : 1 ≤ l) (he : Even l) (hind : g.independent) (hp : OnPath l I)
    (hit : Hits Q A) (core : Q.IsIndepSet (T : Set X))
    (noEdge : 0 ∈ I → Disjoint T A)
    (hr : 1 ≤ r) (heq : r = (Fintype.card ι : ℤ) - 3*k - 3)
    (target : 1 + ((l+1)/2 : ℕ) + (Q.indepNum : ℤ) - k ≤ g.surplus + I.card + T.card)
    (hb : 0 ≤ bonus) (hb' : bonus < Nat.fib (b+2))
    (hpay : T.card + ((T ∩ A).card : ℤ) * bonus ≤ paid)
    (tr : Trace g l b I paid supply) :
    (max 2 r - 1) * (Nat.fib (l+b+1) : ℤ) + Nat.fib (b+1) + bonus + Q.indepNum ≤ supply := by
  have hqa : (T.card : ℤ) ≤ Q.indepNum := by exact_mod_cast core.card_le_indepNum
  have h₁ (h : (T.card : ℤ) = Q.indepNum) : 1 ≤ ((T ∩ A).card : ℤ) := by
    have := card_pos.mpr (hit T core (by omega))
    omega
  have empty (h : (T.card : ℤ) = Q.indepNum) : 0 ∉ I := by
    intro hi
    have := h₁ h
    rw [disjoint_iff_inter_eq_empty.mp (noEdge hi),card_empty] at this
    omega
  apply forced_weight g hl he hind hp hqa empty hr heq target hb hb'
  obtain ⟨s,t,start,play,fin,hwt,ext⟩ := tr
  refine ⟨s,t,start,play,fin,hwt,?_⟩
  split
  · rename_i h
    linarith [mul_le_mul_of_nonneg_right (h₁ h) hb]
  · linarith [mul_nonneg (show 0 ≤ ((T ∩ A).card : ℤ) by positivity) hb]

/-- Here I and T are the terminal path and core subsets. Position 0
on the path is the last interior vertex t_ℓ. The actual core weights
are used in both traces. -/
theorem forced_pair {r : ℤ}
    (hl : 1 ≤ l) (he : Even l) (hind : g.independent) (hp : OnPath l I)
    (hit : Hits Q A) (core : Q.IsIndepSet (T : Set X)) (noEdge : 0 ∈ I → Disjoint T A)
    (hr : 1 ≤ r) (heq : r = (Fintype.card ι : ℤ) - 3*k - 3)
    (target : 1 + ((l+1)/2 : ℕ) + (Q.indepNum : ℤ) - k ≤ g.surplus + I.card + T.card)
    (m : Trace g l 1 I T.card (Fintype.card X))
    (v : Trace g l 2 I ((T.card : ℤ) + (T ∩ A).card) ((Fintype.card X : ℤ) + A.card)) :
    (max 2 r - 1) * (Nat.fib (l+2) : ℤ) + 1 + Q.indepNum ≤ Fintype.card X ∧
    (max 2 r - 1) * (Nat.fib (l+3) : ℤ) + 3 + Q.indepNum ≤ (Fintype.card X : ℤ) + A.card := by
  have hm := hit_weight g (bonus := 0) hl he hind hp hit core noEdge hr heq target
    le_rfl (by decide) (by simp) m
  have hv := hit_weight g (bonus := 1) hl he hind hp hit core noEdge hr heq target
    (by decide) (by decide) (by simp) v
  rw [show (Nat.fib (1+1) : ℤ) = 1 by decide,add_zero] at hm
  rw [show (Nat.fib (2+1) : ℤ) = 2 by decide] at hv
  exact ⟨hm,by linarith⟩

open scoped Classical in
noncomputable def nearPorts (Q : SimpleGraph X) (A : Finset X) : Finset X :=
  (univ \ A).filter fun x => ∃ a ∈ A, Q.Adj x a

/-- The third test counts weight three on A, two on its external
neighborhood and one elsewhere. -/
theorem forced_third {r : ℤ}
    (hl : 1 ≤ l) (he : Even l) (hind : g.independent) (hp : OnPath l I)
    (hit : Hits Q A) (core : Q.IsIndepSet (T : Set X)) (noEdge : 0 ∈ I → Disjoint T A)
    (hr : 1 ≤ r) (heq : r = (Fintype.card ι : ℤ) - 3*k - 3)
    (target : 1 + ((l+1)/2 : ℕ) + (Q.indepNum : ℤ) - k ≤ g.surplus + I.card + T.card)
    (tr : Trace g l 3 I ((T.card : ℤ) + 2 * (T ∩ A).card + (T ∩ nearPorts Q A).card)
      ((Fintype.card X : ℤ) + 2 * A.card + (nearPorts Q A).card)) :
    (max 2 r - 1) * (Nat.fib (l+4) : ℤ) + 5 + Q.indepNum ≤
      (Fintype.card X : ℤ) + 2 * A.card + (nearPorts Q A).card := by
  have ht := hit_weight g (bonus := 2) hl he hind hp hit core noEdge hr heq target
    (by decide) (by decide) (by omega) tr
  rw [show (Nat.fib (3+1) : ℤ) = 3 by decide] at ht
  linarith

/-! ## Sharpness

For two roots at each hub, one path vertex and five core vertices
(two of them attached), both exterior costs are exact. This witness
uses initial hole d. The two jumps from the core each raise the
weight of the holes in the core by exactly the weight of t₁.
-/

namespace Example

private def state (a b : ℤ) (ha hb d f : Bool) (n : ℕ) : State :=
  ⟨fun i => if i then ⟨a,ha⟩ else ⟨b,hb⟩, d, f, n⟩

/-- Using the notation of the odd-length table, the row with s = 2
and p = q = 2 is x02 120 y02 Uu1 320 v12 321. The fourth step
preserves all the data of this quotient, so we omit it. -/
private def row (z : ℕ) : ℕ → State
  | 0 => state 2 2 true true false true 0
  | 1 => state 1 2 false true true true 0
  | 2 => state 3 0 false false false true 0
  | 3 => state 2 0 false false true true 0
  | 4 => state 4 0 false false false false 0
  | 5 => state 4 0 false false false true z
  | 6 => state 4 (-1) false false true true z
  | 7 => state 4 1 false false false false z
  | _ => state 4 1 false false false true (2*z)

private theorem moves {z : ℕ} (hz : 0 < z) (Y : ℤ) :
    ReflTransGen (Step z Y) (row z 0) (row z 8) := by
  have step (i : ℕ) (hi : i < 8) : Step z Y (row z i) (row z (i+1)) := by
    interval_cases i
    · apply Step.inside <;> norm_num [Closed,W,Internal,row,state,Bool.forall_bool]
    · apply Step.inside <;> norm_num [Closed,W,Internal,row,state,Bool.forall_bool]
    · apply Step.inside <;> norm_num [Closed,W,Internal,row,state,Bool.forall_bool]
    · exact .toHub true rfl rfl rfl rfl rfl rfl rfl rfl
    · apply Step.outside <;> simp [E,row,state]
      omega
    · apply Step.inside <;> norm_num [Closed,W,Internal,row,state,Bool.forall_bool]
    · exact .toHub false rfl rfl rfl rfl rfl rfl rfl rfl
    · apply Step.outside <;> simp [E,row,state] <;> omega
  suffices ∀ i ≤ 8, ReflTransGen (Step z Y) (row z 0) (row z i) from this 8 le_rfl
  intro i hi
  induction i with
  | zero => exact .refl
  | succ i ih => exact (ih (by omega)).tail (step i (by omega))

def finish : Endgame (Fin 4) :=
  ⟨fun _ => false,fun i => if i = 0 then 1 else 0,true,true,false⟩

private theorem example_trace {b supply : ℕ}
    (hs : supply = 2 * Nat.fib (1+b+1) + 1) :
    Trace finish 1 b {0} 1 supply := by
  have hz := Nat.fib_pos.mpr (show 0 < 1+b+1 by omega)
  refine ⟨_,_,.inr ?_,moves hz _,?_,?_,?_⟩
  · norm_num [W,row,state,Cap,Bool.forall_bool]
  · simp [Terminal,row,state,hz]
  · change (7 : ℤ) = finish.weight
    decide
  · simp [E,row,state,pathWeight,hs]
    omega

/-- The two traces are simultaneously realizable in this example, with
r = 1 and equality in both tests. -/
theorem sharp : finish.independent ∧ OnPath 1 {0} ∧
    1 + 1 + 1 - (0 : ℤ) = finish.surplus + 1 + 1 ∧
    Trace finish 1 1 {0} 1 5 ∧ Trace finish 1 2 {0} 1 (5+2) := by
  refine ⟨?_,?_,?_,example_trace (supply := 5) (by decide),
    example_trace (supply := 7) (by decide)⟩
  · simp [Endgame.independent,finish]
  · simp [OnPath]
  · decide

/-! The same hub sequence also attains all three tests when t_ℓ is
forced empty. Use a clique on 0,...,4 with a pendant edge 4--5.
Attach 0,...,3. For l=2, use the initial t₁. Then (1,t₂,t₁)
replenishes it. After the second withdrawal play (4,2,t₂) and
(3,t₂,t₁), leaving {0,5} in the core. The first of these last
two moves preserves the abstract state. -/

def pendant : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ ((i ≠ 5 ∧ j ≠ 5) ∨ i = 4 ∨ j = 4)
  symm := ⟨by rintro i j ⟨h,h'⟩; exact ⟨h.symm,by tauto⟩⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

def ports : Finset (Fin 6) := {0,1,2,3}
def remain : Finset (Fin 6) := {0,5}

private theorem remain_independent : pendant.IsIndepSet (remain : Set (Fin 6)) := by
  intro i hi j hj ne h
  simp [remain] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> norm_num [pendant] at h

theorem pendant_cap : pendant.indepNum = 2 := by
  apply le_antisymm
  · obtain ⟨S,hS⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := pendant)
    rw [SimpleGraph.isNIndepSet_iff] at hS
    have h : (S.erase 5).card ≤ 1 := by
      by_contra! he
      obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp he
      obtain ⟨hi₁,hi₂⟩ := mem_erase.mp hi
      obtain ⟨hj₁,hj₂⟩ := mem_erase.mp hj
      exact hS.1 hi₂ hj₂ hij ⟨hij,Or.inl ⟨hi₁,hj₁⟩⟩
    have hc := hS.2
    by_cases hm : 5 ∈ S
    · rw [card_erase_of_mem hm] at h
      omega
    · rw [erase_eq_of_notMem hm] at h
      omega
  · exact (show remain.card = 2 by decide) ▸ remain_independent.card_le_indepNum

theorem pendant_hits : Hits pendant ports := by
  intro S hs hc
  rw [pendant_cap] at hc
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (by omega : 1 < S.card)
  by_cases ha : i ∈ ports
  · exact ⟨i,mem_inter.mpr ⟨hi,ha⟩⟩
  by_cases hb : j ∈ ports
  · exact ⟨j,mem_inter.mpr ⟨hj,hb⟩⟩
  exfalso
  apply hs hi hj ne
  refine ⟨ne,?_⟩
  simp [ports] at ha hb
  omega

theorem neighbors : nearPorts pendant ports = {4} := by
  ext i
  fin_cases i <;> norm_num [nearPorts,ports,pendant]

private theorem priced {b paid supply : ℕ}
    (hs : supply = Nat.fib (2+b+1) + Nat.fib (b+1) + paid) :
    Trace finish 2 b {1} paid supply := by
  have hz := Nat.fib_pos.mpr (show 0 < 2+b+1 by omega)
  refine ⟨_,_,.inr ?_,moves hz _,?_,?_,?_⟩
  · norm_num [W,row,state,Cap,Bool.forall_bool]
  · simp [Terminal,row,state,hz]
  · change (7 : ℤ) = finish.weight
    decide
  · simp [E,row,state,pathWeight,show 2 = Nat.succ 1 by rfl,sum_range_succ,hs]
    rw [show 2+b+1 = b+1+2 by omega, Nat.fib_add_two (n := b+1),
      show b+1+1 = b+2 by rfl]
    omega

/-- Realization of the new tests in the abstract system. The core
cap is 2, the port count is 4, and the external neighborhood has a
single vertex. With s=2, the required budgets are 6,10,15. -/
theorem forced_sharp :
    Hits pendant ports ∧ pendant.indepNum = 2 ∧
    pendant.IsIndepSet (remain : Set (Fin 6)) ∧
    (remain ∩ ports).card = 1 ∧ nearPorts pendant ports = {4} ∧
    finish.independent ∧ OnPath 2 {1} ∧
    1 + 1 + 2 - (0 : ℤ) = finish.surplus + 1 + 2 ∧
    Trace finish 2 1 {1} 2 6 ∧ Trace finish 2 2 {1} 3 10 ∧
    Trace finish 2 3 {1} 4 15 := by
  refine ⟨pendant_hits,pendant_cap,remain_independent,by decide,neighbors,
    sharp.1,?_,by decide,priced (supply := 6) (paid := 2) (by decide),
    priced (supply := 10) (paid := 3) (by decide),priced (supply := 15) (paid := 4) (by decide)⟩
  simp [OnPath]

end Example

#print axioms two_visits
#print axioms necessary
#print axioms usual
#print axioms forced
#print axioms forced_pair
#print axioms forced_third
#print axioms Example.sharp
#print axioms Example.forced_sharp

end EdgeLoss.TwoVisits
