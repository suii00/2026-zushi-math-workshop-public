import SolitaireGain.RemovalSwap

/-! A legal one-output run tolerates arbitrary extra pegs outside its two disjoint
endpoints. With overlapping endpoints each common peg has at most one controlling
hole. The proof colors intervals by induction backwards, moving each event to the
front or the back without changing its label. -/

noncomputable section
open scoped Classical
open Finset

namespace EdgeLoss.Batch.Transfer

variable {V : Type} {J : Type*}

/-- A color is read off one vertex. A missing vertex selects red. -/
def readColor (c : V → Prop) : Option V → Prop
  | none => True
  | some i => c i

/-- Replace references to the new holes of one step by its own color. -/
def wire (a : Finset V) (e : Option V) : Option V → Option V
  | none => none
  | some i => if i ∈ a then e else some i

/-- If the output depends on its own color, choose red. -/
lemma feedback (a : Finset V) (k : Option V) : wire a (wire a none k) k = wire a none k := by
  cases k with
  | none => rfl
  | some i => by_cases h : i ∈ a <;> simp [wire, h]

variable [Fintype V] {g : Board V J} {s p t : Finset V} {j : J} {m n : Multiset J}

def track (t s : Finset V) (c : V → Prop) : Finset V :=
  univ.filter (fun i => if i ∈ t then i ∈ s ∧ c i else i ∈ s ∨ ¬c i)

lemma mem_track (t s : Finset V) (c : V → Prop) (i : V) :
    i ∈ track t s c ↔ if i ∈ t then i ∈ s ∧ c i else i ∈ s ∨ ¬c i := by
  simp [track]

lemma reflect_fire (f : Fire g j s p) : Fire g j (univ \ p) (univ \ s) := by
  obtain ⟨u, v, rfl⟩ := f
  have sep := g.sep j
  simp only [Fire, Finset.subset_iff, Finset.ext_iff, mem_sdiff, mem_univ, mem_insert] at *
  grind

def Fits (g : Board V J) (j : J) (t : Finset V) (a d : V → Prop) (k : Prop) : Prop :=
  (∀ i ∈ g.take j, i ∈ t → (a i ↔ k)) ∧
  (∀ i ∈ g.take j, i ∉ t → (d i ↔ k)) ∧
  (g.put j ∈ t → (d (g.put j) ↔ k)) ∧
  (g.put j ∉ t → (a (g.put j) ↔ k)) ∧
  (∀ i ∉ g.take j, i ≠ g.put j → (a i ↔ d i))

variable {a d : V → Prop} {k : Prop}

omit [Fintype V] in
lemma Fits.flip (h : Fits g j t a d k) :
    Fits g j t (fun i => ¬a i) (fun i => ¬d i) (¬k) := by
  unfold Fits at *
  grind

lemma move (f : Fire g j s p) (h : Fits g j t a d k) (hk : k) :
    Fire g j (track t s a) (track t p d) := by
  obtain ⟨u, v, rfl⟩ := f
  have sep := g.sep j
  simp only [Fits, Fire, Finset.subset_iff, Finset.ext_iff, mem_track, mem_sdiff, mem_insert] at *
  grind

lemma stay (f : Fire g j s p) (h : Fits g j t a d k) (hk : ¬k) :
    track t s a = track t p d := by
  obtain ⟨u, v, rfl⟩ := f
  have sep := g.sep j
  simp only [Fits, Finset.subset_iff, Finset.ext_iff, mem_track, mem_sdiff, mem_insert] at *
  grind

/-- The blue track is run backwards and complemented, after the red track. -/
def Routed (g : Board V J) (s : Finset V) (m : Multiset J) (t : Finset V) : Prop :=
  ∃ σ : V → Option V, (∀ i ∉ t, σ i = some i) ∧
    ∀ c : V → Prop, Run g (track t s (fun i => readColor c (σ i))) m
      (univ \ track t s (fun i => ¬readColor c (σ i)))

lemma idle (g : Board V J) (t : Finset V) : Routed g t 0 t := by
  refine ⟨some, by simp, fun c => ?_⟩
  have eq : (univ \ track t t (fun i => ¬readColor c (some i))) =
      track t t (fun i => readColor c (some i)) := by
    ext i
    by_cases h : i ∈ t <;> simp [mem_track, h]
  rw [eq]
  exact .nil _

lemma prepend (f : Fire g j s p) (h : Routed g p n t) : Routed g s (j ::ₘ n) t := by
  obtain ⟨σ, outside, run⟩ := h
  let e := if g.put j ∈ t then wire (g.take j) none (σ (g.put j)) else some (g.put j)
  let z := wire (g.take j) e
  let ρ := fun i => if i ∈ t then (if i ∈ g.take j then e else z (σ i)) else some i
  refine ⟨ρ, fun i hi => by simp [ρ, hi], fun c => ?_⟩
  let a := fun i => readColor c (ρ i)
  let d := fun i => readColor c (z (σ i))
  let k := readColor c e
  have fit : Fits g j t a d k := by
    refine ⟨fun i hi ht => ?_, fun i hi ht => ?_, fun ht => ?_, fun ht => ?_,
      fun i hi _ => ?_⟩
    · simp [a, ρ, hi, ht, k]
    · simp [d, z, outside i ht, wire, hi, k]
    · simp [d, z, k, e, ht, feedback]
    · simp [a, ρ, ht, k, e]
    · by_cases ht : i ∈ t
      · simp [a, ρ, d, ht, hi]
      · simp [a, ρ, d, ht, outside i ht, z, wire, hi]
  have compat : ∀ l, readColor (fun i => readColor c (z (some i))) l = readColor c (z l) := by
    rintro (_ | i) <;> rfl
  have mid := run (fun i => readColor c (z (some i)))
  simp only [compat] at mid
  change Run g (track t p d) n (univ \ track t p (fun i => ¬d i)) at mid
  change Run g (track t s a) (j ::ₘ n) (univ \ track t s (fun i => ¬a i))
  by_cases hk : k
  · rw [stay f fit.flip (not_not.mpr hk)]
    exact Run.cons (move f fit hk) mid
  · rw [stay f fit hk]
    exact mid.snoc (reflect_fire (move f fit.flip hk))

lemma extend (r : Run g s m p) (h : Routed g p n t) : Routed g s (m + n) t := by
  induction r generalizing n with
  | nil => simpa
  | snoc _ f ih =>
    rw [Multiset.cons_add, ← Multiset.add_cons]
    exact ih (prepend f h)

lemma route (r : Run g s m t) : Routed g s m t := by
  simpa using extend r (idle g t)

def drop (s t f : Finset V) (σ : V → Option V) : Finset V :=
  (s ∩ t).filter (fun i => ∃ y ∈ f, σ i = some y)

omit [Fintype V] in
lemma mem_drop (s t f : Finset V) (σ : V → Option V) (i : V) :
    i ∈ drop s t f σ ↔ i ∈ s ∧ i ∈ t ∧ ¬readColor (fun y => y ∉ f) (σ i) := by
  cases h : σ i <;> simp [drop, h, readColor, and_assoc]

/-- Choose a controlling vertex once per common peg. For every selection of
common holes, flip their occupancies at both ends and drop just the common pegs
controlled by them. The labels and multiplicities stay fixed. -/
theorem controlled (r : Run g s m t) :
    ∃ σ : V → Option V, ∀ f : Finset V, Disjoint f (s ∪ t) →
      Run g ((s \ drop s t f σ) ∪ f) m ((t \ drop s t f σ) ∪ f) := by
  obtain ⟨σ, outside, h⟩ := route r
  refine ⟨σ, fun f hf => ?_⟩
  have hs : track t s (fun i => readColor (fun y => y ∉ f) (σ i)) =
      (s \ drop s t f σ) ∪ f := by
    ext i
    by_cases ht : i ∈ t
    · have hi := Finset.disjoint_left.mp hf
      simp only [mem_track, mem_drop, mem_sdiff, mem_union] at *
      grind
    · simp [mem_track, mem_drop, ht, outside i ht, readColor]
  have ht : (univ \ track t s (fun i => ¬readColor (fun y => y ∉ f) (σ i))) =
      (t \ drop s t f σ) ∪ f := by
    ext i
    have hi := Finset.disjoint_left.mp hf
    by_cases hx : i ∈ t
    · simp only [mem_univ, mem_track, mem_drop, mem_sdiff, mem_union] at *
      grind
    · simp only [mem_univ, mem_track, mem_drop, mem_sdiff, mem_union,
        outside i hx, readColor] at *
      grind
  rw [← hs, ← ht]
  exact h _

/-- Any collection of common holes can be filled if there are no common pegs. -/
theorem transfer (r : Run g s m t) (hd : Disjoint s t) (f : Finset V)
    (hf : Disjoint f (s ∪ t)) : Run g (s ∪ f) m (t ∪ f) := by
  obtain ⟨σ, h⟩ := controlled r
  simpa [drop, Finset.disjoint_iff_inter_eq_empty.mp hd] using h f hf

variable {b : Finset V} {y r : V}

/-- For a singleton target, at most one added peg can cost us that target. -/
theorem singleton_control (h : Run g s m {y}) :
    ∃ x : Option V, ∀ r : V, r ∉ s → r ≠ y →
      (x ≠ some r ∧ Run g (s ∪ {r}) m {y, r}) ∨
      (x = some r ∧ y ∈ s ∧ Run g (s.erase y ∪ {r}) m {r}) := by
  obtain ⟨σ, run⟩ := controlled h
  let x := if y ∈ s then σ y else none
  refine ⟨x, fun r hr hne => ?_⟩
  have hr' := run {r} (by simp [hr, hne])
  by_cases hx : x = some r
  · right
    have hy : y ∈ s := by
      by_contra hny
      simp [x, hny] at hx
    have hd : drop s {y} {r} σ = {y} := by
      have hey : σ y = some r := by simpa [x, hy] using hx
      ext i
      simp [drop]
      grind
    refine ⟨hx, hy, ?_⟩
    simpa [hd, Finset.sdiff_singleton_eq_erase] using hr'
  · left
    have hd : drop s {y} {r} σ = ∅ := by
      ext i
      simp [drop]
      unfold x at hx
      grind
    refine ⟨hx, ?_⟩
    simpa [hd] using hr'

/-- Two disjoint sources, both avoiding the root and each producing it alone,
can jointly produce the root and its neighbor with one extra root move. -/
theorem merge_two (h : Run g s m {y}) (k : Run g b n {y}) (hs : y ∉ s) (hb : y ∉ b)
    (hab : Disjoint s b) (hr : r ∉ b) (ht : g.take j = {y}) (hp : g.put j = r) :
    Run g (s ∪ b) ((j ::ₘ m) + n) {y, r} := by
  have hne : r ≠ y := by
    have hsep := g.sep j
    simpa [ht, hp] using hsep
  have left := transfer h (by simp [hs]) b (by simp [hab.symm, hb])
  have right := transfer k (by simp [hb]) {r} (by simp [hr, hne])
  have move : Fire g j ({y} ∪ b) (b ∪ {r}) := by
    simp only [Fire, ht, hp, Finset.subset_iff, Finset.ext_iff, mem_sdiff, mem_insert,
      mem_singleton, mem_union]
    grind
  simpa using (left.snoc move).trans right

#print axioms controlled
#print axioms transfer
#print axioms singleton_control
#print axioms merge_two

end EdgeLoss.Batch.Transfer
