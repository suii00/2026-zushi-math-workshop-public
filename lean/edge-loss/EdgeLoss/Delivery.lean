module

public import EdgeLoss.Game

@[expose] public section

/-!
# Exact delivery along a pendant path from a clique

Level 0 consists of the spare clique vertices, level 1 is the connector,
and level r+1 is the target. The weights 1, 2, 3, 5, ... form a pagoda
function. Greedy outward moves suffice, even with arbitrary initial
occupation of every level. No assumption on the size of the clique.
-/

namespace EdgeLoss.Delivery
open SimpleGraph Finset Relation
open scoped Classical
noncomputable section

abbrev Vertex (Q : Type) (r : ℕ) := Q ⊕ Fin (r+1)

variable {Q : Type} {r : ℕ}

def level : Vertex Q r → ℕ
  | .inl _ => 0
  | .inr i => i.val + 1

/-- The spare vertices and the connector form a clique.
Every positive level is a singleton. -/
def board (Q : Type) (r : ℕ) : SimpleGraph (Vertex Q r) where
  Adj x y := x ≠ y ∧ level x ≤ level y + 1 ∧ level y ≤ level x + 1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def target (Q : Type) (r : ℕ) : Vertex Q r := .inr (Fin.last r)

def weight (x : Vertex Q r) : ℕ := Nat.fib (level x + 2)

def mass (p : Finset (Vertex Q r)) : ℕ := ∑ x ∈ p, weight x

lemma unique_pos {x y : Vertex Q r} (h : level x = level y)
    (hp : 0 < level y) : x = y := by
  cases x <;> cases y <;> simp [level] at hp h ⊢
  exact Fin.ext h

lemma level_le (x : Vertex Q r) : level x ≤ r + 1 := by
  cases x with
  | inl _ => simp [level]
  | inr i => simp only [level]; omega

lemma numeric (a b c : ℕ) (ha : b ≤ a+1) (hb : c ≤ b+1) :
    Nat.fib (c+2) ≤ Nat.fib (a+2) + Nat.fib (b+2) := by
  calc
    _ ≤ Nat.fib ((b+1)+2) := Nat.fib_mono (by omega)
    _ = Nat.fib (b+1) + Nat.fib (b+2) := Nat.fib_add_two
    _ ≤ _ := Nat.add_le_add_right (Nat.fib_mono (by omega)) _

lemma jump_weight {V : Type} [DecidableEq V] (w : V → ℕ) {p q : Finset V} {a b c : V}
    (hab : a ≠ b) (ha : a ∈ p) (hb : b ∈ p) (hc : c ∉ p)
    (hq : q = insert c ((p.erase a).erase b)) :
    (∑ x ∈ q, w x) + (w a + w b) = (∑ x ∈ p, w x) + w c ∧
    q.card < p.card := by
  have hba : b ∈ p.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
  have h' : c ∉ (p.erase a).erase b := by simp [hc]
  rw [hq, sum_insert h', card_insert_of_notMem h']
  have h₁ := sum_erase_add _ w ha
  have h₂ := sum_erase_add _ w hba
  have h₃ := card_erase_add_one ha
  have h₄ := card_erase_add_one hba
  omega

variable {p q : Finset (Vertex Q r)}

/-- No jump, including a backward jump or a jump inside the clique, can create weight. -/
theorem mass_le (h : Jump (board Q r) p q) : mass q ≤ mass p := by
  obtain ⟨a,b,c,h₁,h₂,ha,hb,hc,hq⟩ := h
  have hq₁ : q = insert c ((p.erase a).erase b) := by rw [hq]; ext; simp
  have hs := (jump_weight weight h₁.1 ha hb hc hq₁).1
  have hn : weight c ≤ weight a + weight b :=
    numeric _ _ _ h₁.2.2 h₂.2.2
  unfold mass
  omega

lemma can_jump {a b c : Vertex Q r} (h₁ : (board Q r).Adj a b)
    (h₂ : (board Q r).Adj b c) (ha : a ∈ p) (hb : b ∈ p) (hc : c ∉ p)
    (hw : weight c = weight a + weight b) :
    ∃ q, Jump (board Q r) p q ∧ mass q = mass p ∧ q.card < p.card := by
  obtain ⟨q,hj⟩ : ∃ q, Jump (board Q r) p q ∧ q = insert c ((p.erase a).erase b) := by
    refine ⟨_, ?_, rfl⟩
    unfold Jump
    refine ⟨a,b,c,h₁,h₂,ha,hb,hc,?_⟩
    ext
    simp
  have hj' := jump_weight weight h₁.1 ha hb hc (show q = insert c ((p.erase a).erase b) from hj.2)
  refine ⟨q,hj.1,?_,hj'.2⟩
  unfold mass
  omega

/-- If no outward step through two positive levels is possible and
the tip is empty, no pair of consecutive positive levels is occupied. -/
theorem path_pair
    (hprop : ∀ x ∈ p, ∀ y ∈ p, 0 < level x → level y = level x + 1 →
      ∀ z, level z = level y + 1 → z ∈ p)
    (ht : target Q r ∉ p) :
    ∀ x ∈ p, ∀ y ∈ p, 0 < level x → level y ≠ level x + 1 := by
  intro x hx y hy hpos he
  let pairs := p.filter (fun v => ∃ u ∈ p, 0 < level u ∧ level v = level u + 1)
  have hn : pairs.Nonempty := ⟨y,mem_filter.mpr ⟨hy,x,hx,hpos,he⟩⟩
  obtain ⟨w,hw,hmax⟩ := pairs.exists_max_image level hn
  obtain ⟨hw',u,hu,hup,huw⟩ := mem_filter.mp hw
  have hs : level w ≠ r+1 := by
    intro h
    exact ht ((unique_pos (y := target Q r) h (Nat.succ_pos r)) ▸ hw')
  have hl := level_le w
  let z : Vertex Q r := .inr ⟨level w, by omega⟩
  have ez : level z = level w + 1 := rfl
  have hz := hprop u hu w hw' hup huw z ez
  have := hmax z (mem_filter.mpr ⟨hz,w,hw',by omega,ez⟩)
  omega

/-- A gap above a saturated prefix bounds that prefix by the next
Fibonacci number. A accounts for unused reserve, if any. -/
theorem prefix_bound {A : ℕ}
    (hbase : (∀ z : Vertex Q r, level z = 1 → z ∉ p) →
      (p.filter (fun x => level x = 0)).card ≤ 1 + A)
    (hprop : ∀ x ∈ p, ∀ y ∈ p, level y = level x + 1 →
      ∀ z, level z = level y + 1 → z ∈ p)
    (t : ℕ) (ht : t ≤ r + 1) (hgap : ∀ z : Vertex Q r, level z = t → z ∉ p) :
    mass (p.filter (fun x => level x < t)) < Nat.fib (t+2) + A := by
  induction t using Nat.twoStepInduction with
  | zero => simp [mass,Nat.fib_add_two]
  | one =>
    have h := hbase hgap
    simp only [Nat.lt_one_iff, mass]
    have eq : (∑ x ∈ p.filter (fun x => level x = 0), weight x)
        = ∑ _x ∈ p.filter (fun x => level x = 0), (1 : ℕ) := by
      apply sum_congr rfl
      intro x hx
      rw [weight,(mem_filter.mp hx).2]
      rfl
    rw [eq]
    simp only [sum_const, smul_eq_mul, mul_one, show Nat.fib (1 + 2) = 2 by rfl]
    omega
  | more t ih₀ ih₁ =>
    by_cases h : ∀ y : Vertex Q r, level y = t + 1 → y ∉ p
    · have eq : p.filter (fun x => level x < t+2) = p.filter (fun x => level x < t+1) := by
        ext x
        simp only [mem_filter]
        have hh := h x
        by_cases hx : x ∈ p
        · have ne : level x ≠ t + 1 := fun e => hh e hx
          simp [hx]; omega
        · simp [hx]
      rw [eq]
      exact lt_of_lt_of_le (ih₁ (by omega) h) (Nat.add_le_add_right (Nat.fib_mono (by omega)) _)
    push Not at h
    obtain ⟨y,hy,hyp⟩ := h
    have h' : ∀ x : Vertex Q r, level x = t → x ∉ p := by
      intro x hx hxp
      let z : Vertex Q r := .inr ⟨t+1, by omega⟩
      exact hgap z rfl (hprop x hxp y hyp (by omega) z (by change t+1+1 = _; omega))
    have eq : p.filter (fun x => level x < t+2) =
        insert y (p.filter (fun x => level x < t)) := by
      ext x
      simp only [mem_insert,mem_filter]
      by_cases hxy : x = y
      · subst x; simp [hy,hyp]
      have ne : level x ≠ t+1 := fun e => hxy (unique_pos (e.trans hy.symm) (by omega))
      by_cases hx : x ∈ p
      · have nt : level x ≠ t := fun e => h' x e hx
        simp [hx,hxy]; omega
      · simp [hx,hxy]
    rw [eq,mass,sum_insert (by simp [hy]),weight,hy,@Nat.fib_add_two (t+2), show t+1+2=t+2+1 by rfl]
    have ih := ih₀ (by omega) h'
    unfold mass at ih
    omega

theorem normal_bound {A : ℕ}
    (hbase : (∀ z : Vertex Q r, level z = 1 → z ∉ p) →
      (p.filter (fun x => level x = 0)).card ≤ 1 + A)
    (hprop : ∀ x ∈ p, ∀ y ∈ p, level y = level x + 1 →
      ∀ z, level z = level y + 1 → z ∈ p)
    (ht : target Q r ∉ p) : mass p < Nat.fib (r+3) + A := by
  have hg : ∀ x : Vertex Q r, level x = r+1 → x ∉ p :=
    fun _ h hx => ht ((unique_pos (y := target Q r) h (Nat.succ_pos r)) ▸ hx)
  have h := prefix_bound hbase hprop (r+1) le_rfl hg
  rw [filter_true_of_mem (fun x hx => lt_of_le_of_ne (level_le x) (fun e => hg x e hx))] at h
  exact h

theorem mass_mono (h : ReflTransGen (Jump (board Q r)) p q) : mass q ≤ mass p := by
  induction h with
  | refl => exact le_rfl
  | tail _ hj ih => exact (mass_le hj).trans ih

theorem target_weight (h : target Q r ∈ p) : Nat.fib (r + 3) ≤ mass p :=
  single_le_sum (f := weight) (fun _ _ => Nat.zero_le _) h

/-- If the target is still empty, the threshold guarantees a
weight-preserving jump. Choose any one and continue. -/
theorem progress (hw : Nat.fib (r+3) ≤ mass p) (ht : target Q r ∉ p) :
    ∃ q, Jump (board Q r) p q ∧ mass q = mass p ∧ q.card < p.card := by
  by_contra h
  suffices mass p < Nat.fib (r+3) + 0 by omega
  apply normal_bound _ _ ht
  · intro gap
    by_contra! hm
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hm
    obtain ⟨hap,hla⟩ := mem_filter.mp ha
    obtain ⟨hbp,hlb⟩ := mem_filter.mp hb
    let c : Vertex Q r := .inr 0
    have hlc : level c = 1 := rfl
    refine h (can_jump ⟨hab,by omega,by omega⟩
      ⟨by intro e; rw [e] at hlb; omega,by omega,by omega⟩ hap hbp (gap c hlc) ?_)
    rw [weight,weight,weight,hla,hlb,hlc]
    rfl
  · intro x hx y hy hxy z hyz
    by_contra hz
    have h₁ : x ≠ y := by intro e; rw [e] at hxy; omega
    have h₂ : y ≠ z := by intro e; rw [e] at hyz; omega
    refine h (can_jump ⟨h₁,by omega,by omega⟩ ⟨h₂,by omega,by omega⟩ hx hy hz ?_)
    rw [weight,weight,weight,hyz,hxy]
    exact Nat.fib_add_two

/-- There is a delivery wasting no weight, even if one allows
unrestricted plays in the definition of reachability. -/
theorem deliver_exact {p : Finset (Vertex Q r)} (hw : Nat.fib (r+3) ≤ mass p) :
    ∃ q, ReflTransGen (Jump (board Q r)) p q ∧ target Q r ∈ q ∧ mass q = mass p := by
  by_cases ht : target Q r ∈ p
  · exact ⟨p,.refl,ht,rfl⟩
  obtain ⟨q,hj,he,hl⟩ := progress hw ht
  obtain ⟨s,hs,hts,he'⟩ := deliver_exact (p := q) (hw.trans_eq he.symm)
  exact ⟨s,hs.head hj,hts,he'.trans he⟩
termination_by p.card

/-- Exact potential criterion for arbitrary occupation of the complete
reservoir and of the entire attached path. -/
theorem deliver_iff :
    (∃ q, ReflTransGen (Jump (board Q r)) p q ∧ target Q r ∈ q) ↔
      Nat.fib (r+3) ≤ mass p := by
  constructor
  · rintro ⟨q,hq,h⟩
    exact (target_weight h).trans (mass_mono hq)
  · intro hw
    obtain ⟨q,hq,h,_⟩ := deliver_exact hw
    exact ⟨q,hq,h⟩

#print axioms deliver_iff
#print axioms deliver_exact

/-- This is an external service specification. Each delivery consists
of legal jumps followed by withdrawal of the tip peg. The withdrawal
is not itself a solitaire move. -/
def Harvest (p : Finset (Vertex Q r)) : ℕ → Prop
  | 0 => True
  | t+1 => ∃ q, ReflTransGen (Jump (board Q r)) p q ∧ target Q r ∈ q ∧
      Harvest (q.erase (target Q r)) t

/-- No resetting of the reservoir or of intermediate vertices. -/
theorem harvest_iff (t : ℕ) :
    Harvest p t ↔ t * Nat.fib (r+3) ≤ mass p := by
  induction t generalizing p with
  | zero => simp [Harvest]
  | succ t ih =>
    rw [Harvest,Nat.succ_mul]
    have sub (q : Finset (Vertex Q r)) (ht : target Q r ∈ q) :
        mass (q.erase (target Q r)) + Nat.fib (r+3) = mass q :=
      sum_erase_add _ weight ht
    constructor
    · rintro ⟨q,hj,ht,h⟩
      exact ((Nat.add_le_add_right (ih.mp h) _).trans_eq (sub q ht)).trans (mass_mono hj)
    · intro hw
      obtain ⟨q,hq,ht,he⟩ := deliver_exact (p := p) (by omega)
      have := sub q ht
      exact ⟨q,hq,ht,ih.mpr (by omega)⟩

/-- All spare vertices and the connector occupied, the path empty. -/
def full [Fintype Q] (r : ℕ) : Finset (Vertex Q r) :=
  insert (.inr 0) (univ.map (Function.Embedding.inl : Q ↪ Vertex Q r))

theorem mass_full [Fintype Q] : mass (full (Q := Q) r) = Fintype.card Q + 2 := by
  unfold full mass
  rw [sum_insert (by simp),sum_map]
  have h : (fun x : Q => weight ((Function.Embedding.inl : Q ↪ Vertex Q r) x)) =
      fun _ => 1 := by funext; rfl
  rw [h,show weight (Q := Q) (r := r) (.inr 0) = 2 by rfl]
  simp [Nat.add_comm]

/-- If N = #Q + 1 is the clique size including the connector, the
threshold is precisely N + 1 ≥ F_{r+3}. -/
theorem full_iff (Q : Type) [Fintype Q] (r : ℕ) :
    (∃ q, ReflTransGen (Jump (board Q r)) (full r) q ∧ target Q r ∈ q) ↔
      Nat.fib (r+3) ≤ Fintype.card Q + 2 := by
  rw [deliver_iff,mass_full]

#print axioms harvest_iff
#print axioms full_iff

end
end EdgeLoss.Delivery
