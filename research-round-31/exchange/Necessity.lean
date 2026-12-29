import SolitaireGain.ExchangeCriterion

/-!
For any set X in a one-input system, an internal consumption forces two
different entries when initial stock and final space are counted as entries.
Identical actions are counted with multiplicity. A single action arriving at
several sites of X contributes just once.
-/

noncomputable section
open scoped Classical
namespace EdgeLoss.Entries
open EdgeLoss.Batch.Local

structure Action (V : Type*) where
  src : V
  out : V → ℕ
  own : out src = 0

variable {V : Type*} {b s t u : V → ℕ} {a : Action V} {m : Multiset (Action V)}

def Fire (b : V → ℕ) (a : Action V) (s t : V → ℕ) : Prop :=
  (∀ v, s v ≤ b v) ∧ (∀ v, t v ≤ b v) ∧ 0 < s a.src ∧
  ∀ v, t v + (if a.src = v then 1 else 0) = s v + a.out v

def consumes (m : Multiset (Action V)) (v : V) : ℕ :=
  (m.map fun a => if a.src = v then 1 else 0).sum

def produces (m : Multiset (Action V)) (v : V) : ℕ :=
  (m.map fun a => a.out v).sum

theorem balance (h : Chain (Fire b) s m t) (v : V) :
    t v + consumes m v = s v + produces m v := by
  induction h with
  | nil => simp [consumes, produces]
  | @snoc q z l c _ f ih =>
    have e := f.2.2.2 v
    simp only [consumes, produces, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    omega

variable (X : Set V)

def hit (a : Action V) : Prop := ∃ v ∈ X, 0 < a.out v

def entered (m : Multiset (Action V)) : ℕ :=
  (m.map fun a => if a.src ∉ X ∧ hit X a then 1 else 0).sum

def stock (s : V → ℕ) : Prop := ∃ v ∈ X, 0 < s v

def space (b t : V → ℕ) : Prop := ∃ v ∈ X, t v < b v

def active (m : Multiset (Action V)) : Prop := ∃ a ∈ m, a.src ∈ X

def flag (P : Prop) : ℕ := if P then 1 else 0

lemma unchanged (f : Fire b a s t) (hp : a.src ∉ X) (hn : ¬hit X a) :
    (stock X t ↔ stock X s) ∧ (space X b t ↔ space X b s) := by
  have e : ∀ v ∈ X, t v = s v := by
    intro v hv
    have ne : a.src ≠ v := fun h => hp (h.symm ▸ hv)
    have out : a.out v = 0 := Nat.eq_zero_of_not_pos fun h => hn ⟨v,hv,h⟩
    simpa only [if_neg ne, out, Nat.add_zero] using f.2.2.2 v
  unfold stock space
  grind

theorem cut (h : Chain (Fire b) s m t) :
    ((stock X t ∨ active X m) → 1 ≤ entered X m + flag (stock X s)) ∧
    (active X m → 2 ≤ entered X m + flag (stock X s) + flag (space X b t)) := by
  induction h with
  | nil =>
    simp only [active, Multiset.notMem_zero, false_and, exists_false, or_false,
      false_implies, and_true]
    intro h
    simp [flag, h]
  | @snoc q z l c _ f ih =>
    have e : entered X (c ::ₘ l) =
        (if c.src ∉ X ∧ hit X c then 1 else 0) + entered X l := by
      simp [entered]
    have i : active X (c ::ₘ l) ↔ c.src ∈ X ∨ active X l := by
      simp [active, or_and_right, exists_or]
    rw [e, i]
    by_cases hp : c.src ∈ X
    · have full : stock X q := ⟨c.src,hp,f.2.2.1⟩
      have hole : space X b z := by
        refine ⟨c.src,hp,?_⟩
        have step := f.2.2.2 c.src
        have bound := f.1 c.src
        simp [c.own] at step
        omega
      have w := ih.1 (Or.inl full)
      simp only [flag, if_pos hole] at w ⊢
      constructor <;> intro <;> omega
    by_cases hn : hit X c
    · rw [if_pos ⟨hp,hn⟩]
      constructor
      · intro; omega
      · rintro (he | he)
        · contradiction
        have w := ih.1 (Or.inr he)
        omega
    · obtain ⟨r,k⟩ := unchanged X f hp hn
      simpa only [r,k,hp,hn, false_or, and_false, if_false, zero_add] using ih

theorem necessary (h : Chain (Fire b) s m t) (used : active X m) :
    2 ≤ entered X m + flag (stock X s) + flag (space X b t) :=
  (cut X h).2 used

/-- A cut may also contain sites with no remaining consumption.
Such points only increase its left-hand side. -/
def Cuts (b s t : V → ℕ) (m : Multiset (Action V)) : Prop :=
  ∀ Y : Set V, active Y m →
    2 ≤ entered Y m + flag (stock Y s) + flag (space Y b t)

def load (Y : Set V) (b t : V → ℕ) (m : Multiset (Action V)) : ℕ :=
  entered Y m + flag (space Y b t)

lemma entered_add :
    entered X (a ::ₘ m) = flag (a.src ∉ X ∧ hit X a) + entered X m := by
  simp [entered,flag]

lemma load_add :
    load X b t (a ::ₘ m) = flag (a.src ∉ X ∧ hit X a) + load X b t m := by
  rw [load,entered_add,load,add_assoc]

lemma cuts_iff :
    Cuts b s t m ↔ ∀ Y : Set V, active Y m → 2 ≤ flag (stock Y s) + load Y b t m := by
  simp only [Cuts, load, add_comm, add_left_comm, add_assoc]

lemma at_most_one (P : Prop) : flag P ≤ 1 := by
  unfold flag
  split <;> decide

lemma becomes_pos (f : Fire b a s u) (h : hit X a) : stock X u := by
  obtain ⟨v,hv,hout⟩ := h
  have ne : a.src ≠ v := by
    rintro rfl
    simp [a.own] at hout
  have he := f.2.2.2 v
  rw [if_neg ne] at he
  exact ⟨v,hv,by omega⟩

/-- Exact test for preserving all cuts after one legal action. The tested cuts
only need one consumption site among the actions still to come. -/
theorem preserve (f : Fire b a s u) (h : Cuts b s t (a ::ₘ m)) :
    Cuts b u t m ↔ ∀ Y : Set V, active Y m → load Y b t (a ::ₘ m) = 1 →
      stock Y u ∧ ¬(a.src ∉ Y ∧ hit Y a) := by
  rw [cuts_iff] at h ⊢
  constructor
  · intro k Y hy h1
    have h2 := k Y hy
    rw [load_add] at h1
    have h3 := at_most_one (stock Y u)
    constructor
    · by_contra hn
      simp only [flag,if_neg hn] at h2
      omega
    · intro hin
      simp only [flag,if_pos hin] at h1
      omega
  · intro k Y hy
    have h0 : active Y (a ::ₘ m) := by
      obtain ⟨c,hc,he⟩ := hy
      exact ⟨c,Multiset.mem_cons_of_mem hc,he⟩
    have h2 := h Y h0
    have h3 := at_most_one (stock Y s)
    by_cases hv : load Y b t (a ::ₘ m) = 1
    · obtain ⟨hu,no⟩ := k Y hy hv
      rw [load_add] at hv
      simp only [flag,if_neg no,if_pos hu] at hv ⊢
      omega
    · rw [load_add] at hv h2
      by_cases he : a.src ∉ Y ∧ hit Y a
      · have hp := becomes_pos Y f he.2
        simp only [flag,if_pos hp]
        have one : flag (a.src ∉ Y ∧ hit Y a) = 1 := if_pos he
        omega
      · have zero : flag (a.src ∉ Y ∧ hit Y a) = 0 := if_neg he
        omega

variable (Y : Set V)

/-- Indicator that some site of the set has the specified property. -/
def touched (X : Set V) (p : V → Prop) := ∃ v ∈ X, p v

lemma touched_submodular (p : V → Prop) :
    flag (touched (X ∩ Y) p) + flag (touched (X ∪ Y) p) ≤
      flag (touched X p) + flag (touched Y p) := by
  have h : touched (X ∩ Y) p → touched X p ∧ touched Y p := by
    rintro ⟨v,⟨hx,hy⟩,hp⟩
    exact ⟨⟨v,hx,hp⟩,⟨v,hy,hp⟩⟩
  have k : touched (X ∪ Y) p ↔ touched X p ∨ touched Y p := by
    simp [touched, or_and_right, exists_or]
  unfold flag
  grind

lemma boundary (a : Action V) :
    flag (a.src ∉ X ∧ hit X a) + flag (a.src ∈ X) =
      flag (touched X (fun v => v = a.src ∨ 0 < a.out v)) := by
  have e : touched X (fun v => v = a.src ∨ 0 < a.out v) ↔ a.src ∈ X ∨ hit X a := by
    simp [touched, hit, and_or_left, exists_or]
  unfold flag
  grind

lemma action_submodular (a : Action V) :
    flag (a.src ∉ X ∩ Y ∧ hit (X ∩ Y) a) + flag (a.src ∉ X ∪ Y ∧ hit (X ∪ Y) a) ≤
      flag (a.src ∉ X ∧ hit X a) + flag (a.src ∉ Y ∧ hit Y a) := by
  have h := touched_submodular X Y (fun v => v = a.src ∨ 0 < a.out v)
  rw [← boundary, ← boundary, ← boundary, ← boundary] at h
  have e : flag (a.src ∈ X ∩ Y) + flag (a.src ∈ X ∪ Y) =
      flag (a.src ∈ X) + flag (a.src ∈ Y) := by
    simp only [Set.mem_inter_iff, Set.mem_union, flag]
    grind
  omega

theorem submodular :
    load (X ∩ Y) b t m + load (X ∪ Y) b t m ≤ load X b t m + load Y b t m := by
  induction m using Multiset.induction_on with
  | empty =>
    simpa [load, entered, space, touched] using touched_submodular X Y (fun v => t v < b v)
  | cons a m ih =>
    rw [load_add,load_add,load_add,load_add]
    have e := action_submodular X Y a
    omega

theorem intersect (k : Cuts b s t m) (u : active (X ∩ Y) m)
    (hx : load X b t m = 1) (hy : load Y b t m = 1) :
    load (X ∩ Y) b t m = 1 ∧ load (X ∪ Y) b t m = 1 := by
  have v : active (X ∪ Y) m := by
    obtain ⟨a,ha,h⟩ := u
    exact ⟨a,ha,Or.inl h.1⟩
  have l := (cuts_iff.mp k) (X ∩ Y) u
  have r := (cuts_iff.mp k) (X ∪ Y) v
  have f := at_most_one (stock (X ∩ Y) s)
  have g := at_most_one (stock (X ∪ Y) s)
  have w := submodular (b:=b) (t:=t) (m:=m) X Y
  omega

/-- Sites that occur as an input at least once. -/
def sites (m : Multiset (Action V)) : Set V :=
  {v | ∃ a ∈ m, a.src = v}

lemma flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  unfold flag
  grind

lemma load_restrict {Z : Set V} (sub : Z ⊆ X) (incl : X ∩ sites m ⊆ Z) :
    load Z b t m ≤ load X b t m := by
  induction m using Multiset.induction_on with
  | empty =>
    simp only [load, entered, Multiset.map_zero, Multiset.sum_zero, zero_add]
    apply flag_mono
    rintro ⟨v,hv,h⟩
    exact ⟨v,sub hv,h⟩
  | cons a m ih =>
    rw [load_add,load_add]
    apply Nat.add_le_add
    · apply flag_mono
      rintro ⟨hn,v,hv,h⟩
      exact ⟨fun hs => hn (incl ⟨hs,a,Multiset.mem_cons_self _ _,rfl⟩),v,sub hv,h⟩
    · apply ih
      rintro v ⟨hv,c,hc,rfl⟩
      exact incl ⟨hv,c,Multiset.mem_cons_of_mem hc,rfl⟩

def Access (s : V → ℕ) (m : Multiset (Action V)) : Prop :=
  ∀ Z : Set V, active Z m → 1 ≤ load Z s 0 m

def Obstacle (b s t : V → ℕ) (m : Multiset (Action V)) (Z : Set V) : Prop :=
  active Z m ∧ ¬space Z b t ∧ load Z s 0 m = 1

lemma minimal_sites (r : Access s m) (h : Minimal (Obstacle b s t m) X) :
    X ⊆ sites m := by
  have ac : active (X ∩ sites m) m := by
    obtain ⟨a,ha,hs⟩ := h.1.1
    exact ⟨a,ha,hs,a,ha,rfl⟩
  have u : Obstacle b s t m (X ∩ sites m) := by
    refine ⟨ac, ?_, Nat.le_antisymm ?_ (r _ ac)⟩
    · rintro ⟨v,hv,hh⟩
      exact h.1.2.1 ⟨v,hv.1,hh⟩
    · exact (load_restrict X (m:=m) Set.inter_subset_left (Set.Subset.rfl)).trans
        h.1.2.2.le
  exact Set.Subset.trans (h.2 u Set.inter_subset_left) Set.inter_subset_right

theorem separated (r : Access s m) (h : Minimal (Obstacle b s t m) X)
    (k : Minimal (Obstacle b s t m) Y) (ne : X ≠ Y) : Disjoint X Y := by
  by_contra hn
  obtain ⟨v,hx,hy⟩ := Set.not_disjoint_iff.mp hn
  obtain ⟨a,ha,rfl⟩ := minimal_sites X r h hx
  have ac : active (X ∩ Y) m := ⟨a,ha,hx,hy⟩
  have aa : active (X ∪ Y) m := ⟨a,ha,Or.inl hx⟩
  have u : Obstacle b s t m (X ∩ Y) := by
    refine ⟨ac, ?_, ?_⟩
    · rintro ⟨v,hv,hh⟩
      exact h.1.2.1 ⟨v,hv.1,hh⟩
    · have lo := r _ ac
      have hi := r _ aa
      have sub := submodular (b:=s) (t:=0) (m:=m) X Y
      rw [h.1.2.2,k.1.2.2] at sub
      omega
  exact ne ((h.eq_of_le u Set.inter_subset_left).symm.trans
            (k.eq_of_le u Set.inter_subset_right))

def enlarge (b : V → ℕ) (J : Set V) : V → ℕ := fun v => b v + flag (v ∈ J)

lemma enlarged_space (J : Set V) (f : ∀ v, t v ≤ b v) :
    space X (enlarge b J) t ↔ space X b t ∨ (X ∩ J).Nonempty := by
  constructor
  · rintro ⟨v,hv,h⟩
    by_cases hc : v ∈ J
    · exact Or.inr ⟨v,hv,hc⟩
    · exact Or.inl ⟨v,hv,by simpa [enlarge,flag,hc] using h⟩
  · rintro (⟨v,hv,h⟩|⟨v,hv,h⟩)
    · exact ⟨v,hv,lt_of_lt_of_le h (Nat.le_add_right _ _)⟩
    · exact ⟨v,hv,by simpa [enlarge,flag,h] using f v⟩

lemma left_iff :
    Cuts b s t m ↔ ∀ Z : Set V, active Z m → 2 ≤ load Z s 0 m + flag (space Z b t) := by
  rfl

theorem permitted [Finite V] (J : Set V) (f : ∀ v, t v ≤ b v) (r : Access s m) :
    Cuts (enlarge b J) s t m ↔
    ∀ Z, Minimal (Obstacle b s t m) Z → (Z ∩ J).Nonempty := by
  rw [left_iff]
  constructor
  · intro k Z h
    have l := k Z h.1.1
    rw [h.1.2.2, enlarged_space Z J f] at l
    by_contra hn
    simp [flag,h.1.2.1,hn] at l
  · intro k Z a
    have lo := r _ a
    by_cases h : Obstacle b s t m Z
    · obtain ⟨W,sub,hw⟩ := Finite.exists_le_minimal h
      obtain ⟨v,hv,hj⟩ := k W hw
      have op := (enlarged_space Z J f).mpr (Or.inr ⟨v,sub hv,hj⟩)
      rw [show flag (space Z (enlarge b J) t) = 1 from if_pos op]
      omega
    · by_cases hi : space Z b t
      · have op := (enlarged_space Z J f).mpr (Or.inl hi)
        rw [show flag (space Z (enlarge b J) t) = 1 from if_pos op]
        omega
      · have he : load Z s 0 m ≠ 1 := fun e => h ⟨a,hi,e⟩
        omega

/-- Choosing one arbitrary point per minimal obstruction gives an optimum
number of sites for the cut conditions. -/
theorem positions [Finite V] (f : ∀ v, t v ≤ b v) (r : Access s m) :
    ∃ J : Set V, Cuts (enlarge b J) s t m ∧
      ∀ K : Set V, Cuts (enlarge b K) s t m → Nonempty (J ↪ K) := by
  let D := {Y : Set V // Minimal (Obstacle b s t m) Y}
  have ne (Y : D) : Y.val.Nonempty := by
    obtain ⟨a,_,ha⟩ := Y.property.1.1
    exact ⟨a.src,ha⟩
  choose pick hp using ne
  refine ⟨Set.range pick, (permitted _ f r).mpr ?_, ?_⟩
  · intro Y hY
    have w := hp ⟨Y,hY⟩
    exact ⟨pick ⟨Y,hY⟩,w,⟨⟨Y,hY⟩,rfl⟩⟩
  · intro K hK
    have hi (Y : D) : ∃ v : K, v.val ∈ Y.val := by
      obtain ⟨v,hy,hv⟩ := (permitted _ f r).mp hK Y.val Y.property
      exact ⟨⟨v,hv⟩,hy⟩
    choose dest hd using hi
    have inj : Function.Injective dest := by
      intro x y he
      apply Subtype.ext
      by_contra hn
      have dq := separated x.val y.val r x.property y.property hn
      exact Set.disjoint_left.mp dq (hd x) (he.symm ▸ hd y)
    let idx (x : Set.range pick) : D := Classical.choose x.property
    have proj (x : Set.range pick) : pick (idx x) = x.val := Classical.choose_spec x.property
    refine ⟨⟨fun x => dest (idx x),?_⟩⟩
    intro x y h
    apply Subtype.ext
    exact (proj x).symm.trans ((congrArg pick (inj h)).trans (proj y))

/-- The remaining combinatorial obligation in sufficiency. The invariant I
may include the condition that at most one extra place is used at a time. -/
def ChoiceStep (b t : V → ℕ) (I : (V → ℕ) → Prop) (z : Multiset (Action V)) : Prop :=
  ∀ (n : Multiset (Action V)) (q : V → ℕ), n ≤ z → n ≠ 0 → I q → Cuts b q t n →
    (∀ v, t v + consumes n v = q v + produces n v) →
    ∃ (a : Action V) (l : Multiset (Action V)) (w : V → ℕ),
      n = a ::ₘ l ∧ Fire b a q w ∧ I w ∧
      ∀ Y, active Y l → load Y b t n = 1 → stock Y w ∧ ¬(a.src ∉ Y ∧ hit Y a)

theorem reduce {I : (V → ℕ) → Prop} (select : ChoiceStep b t I m) (init : I s)
    (c : Cuts b s t m) (eq : ∀ v, t v + consumes m v = s v + produces m v) :
    Chain (Fire b) s m t := by
  induction m using Multiset.strongInductionOn generalizing s with
  | _ n ih =>
    by_cases hn : n = 0
    · subst n
      have e : t = s := by
        funext v
        simpa [consumes,produces] using eq v
      rw [e]
      exact Chain.nil _
    obtain ⟨a,l,w,rfl,hf,inv,h⟩ := select n s le_rfl hn init c eq
    have lt := Multiset.lt_cons_self l a
    have sel : ChoiceStep b t I l := fun k p hk => select k p (le_trans hk lt.le)
    apply Chain.cons hf
    refine ih l lt sel inv ((preserve hf c).mpr h) ?_
    intro v
    have e := eq v
    have st := hf.2.2.2 v
    simp only [consumes,produces, Multiset.map_cons,Multiset.sum_cons] at e ⊢
    omega

end EdgeLoss.Entries

#print axioms EdgeLoss.Entries.balance
#print axioms EdgeLoss.Entries.necessary
#print axioms EdgeLoss.Entries.preserve
#print axioms EdgeLoss.Entries.submodular
#print axioms EdgeLoss.Entries.intersect
#print axioms EdgeLoss.Entries.separated
#print axioms EdgeLoss.Entries.permitted
#print axioms EdgeLoss.Entries.positions
#print axioms EdgeLoss.Entries.reduce
