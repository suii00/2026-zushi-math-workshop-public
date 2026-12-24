import Std

/-!
# Problem 07. Distinct abelian squares across a non-alternating interval

The alphabet is `Bool`, with `true` for a and `false` for b.  Positions are
cuts between letters.  All factors are actual lists of letters.  In particular
`theta` counts strings, not occurrences, half-lengths or Parikh vectors.

The principal theorem `mountain_squares` constructs a list without duplicates.
`theta_add_crossing` adds that list to any collection whose internal a-runs
have uniform length. The decomposition of an arbitrary unimodal word into
regions, and the estimates for its other square families, are separate tasks.
-/

namespace Workshop17.Abelian

abbrev Word := List Bool

/-- Two nonempty halves of equal length and with equal letter counts. -/
def AbelianSquare (u : Word) : Prop :=
  ∃ p q : Word, u = p ++ q ∧ 0 < p.length ∧ p.length = q.length ∧
    p.count true = q.count true ∧ p.count false = q.count false

theorem letter_total (u : Word) : u.count true + u.count false = u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases a <;> simp <;> omega

private theorem balanced_halves {p q : Word} (hp : 0 < p.length)
    (hl : p.length = q.length) (ha : p.count true = q.count true) :
    AbelianSquare (p ++ q) := by
  refine ⟨p, q, rfl, hp, hl, ha, ?_⟩
  have := letter_total p
  have := letter_total q
  omega

/-- The executable test cuts a factor at its actual midpoint. -/
def squareTest (u : Word) : Bool :=
  let p := u.take (u.length / 2)
  let q := u.drop (u.length / 2)
  decide (0 < p.length ∧ p.length = q.length ∧ p.count true = q.count true)

theorem squareTest_spec (u : Word) : squareTest u = true ↔ AbelianSquare u := by
  unfold squareTest
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hp, hl, ha⟩
    simpa using balanced_halves hp hl ha
  · rintro ⟨p, q, rfl, hp, hl, ha, _⟩
    have e : (p ++ q).length / 2 = p.length := by rw [List.length_append]; omega
    rw [e, List.take_left, List.drop_left]
    exact ⟨hp, hl, ha⟩

/-- Deduplication with membership and distinctness proved directly. -/
private def uniqueWords : List Word → List Word
  | [] => []
  | x :: xs => if x ∈ xs then uniqueWords xs else x :: uniqueWords xs

private theorem mem_unique (x : Word) (xs : List Word) :
    x ∈ uniqueWords xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [uniqueWords]
  | cons y ys ih =>
    rw [uniqueWords]
    split
    · rename_i h
      simp only [ih, List.mem_cons]
      exact ⟨Or.inr, fun e => e.elim (fun he => he.symm ▸ h) id⟩
    · simp [ih]

private theorem nodup_unique (xs : List Word) : (uniqueWords xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [uniqueWords]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun hm => h ((mem_unique x xs).mp hm), ih⟩

def factors (W : Word) : List Word :=
  (List.range (W.length + 1)).flatMap fun i =>
    (List.range (W.length + 1)).map fun j => (W.drop i).take j

theorem mem_factors {W u : Word} : u ∈ factors W ↔ u <:+: W := by
  simp only [factors, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, _, j, _, rfl⟩
    exact ⟨W.take i, (W.drop i).drop j, by rw [List.append_assoc, List.take_append_drop, List.take_append_drop]⟩
  · rintro ⟨p, q, rfl⟩
    refine ⟨p.length, by simp; omega, u.length, by simp; omega, ?_⟩
    rw [List.append_assoc, List.drop_left, List.take_left]

def squares (W : Word) : List Word := uniqueWords ((factors W).filter squareTest)

def theta (W : Word) : Nat := (squares W).length

theorem squares_nodup (W : Word) : (squares W).Nodup := nodup_unique _

theorem mem_squares {W u : Word} :
    u ∈ squares W ↔ u <:+: W ∧ AbelianSquare u := by
  rw [squares, mem_unique, List.mem_filter, mem_factors, squareTest_spec]

theorem count_witnesses {W : Word} {xs : List Word} (hn : xs.Nodup)
    (hs : ∀ u ∈ xs, u <:+: W ∧ AbelianSquare u) : xs.length ≤ theta W :=
  hn.length_le_of_subset fun u hu => mem_squares.mpr (hs u hu)

/-! ## Alternating collars and the core -/

/-- The length-`n` prefix of bababa... -/
def alt : Nat → Word
  | 0 => []
  | 1 => [false]
  | n+2 => false :: true :: alt n

@[simp] theorem alt_length (n : Nat) : (alt n).length = n := by
  induction n using alt.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 n ih => simp [alt, ih]

@[simp] theorem alt_count (n : Nat) : (alt n).count true = n/2 := by
  induction n using alt.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 n ih => simp [alt, ih]; omega

theorem alt_prefix {i j : Nat} (h : i ≤ j) : alt i <+: alt j := by
  induction i using alt.induct generalizing j with
  | case1 => exact List.nil_prefix
  | case2 =>
    cases j with
    | zero => omega
    | succ j =>
      cases j <;> simp [alt]
  | case3 i ih =>
    match j with
    | 0 | 1 => omega
    | j+2 =>
      rw [alt, alt, List.cons_prefix_cons, List.cons_prefix_cons]
      exact ⟨rfl, rfl, ih (by omega)⟩

/-- A factor extending `x` letters to the left and `y` to the right. -/
def around (C : Word) (x y : Nat) : Word :=
  (alt x).reverse ++ C ++ alt y

@[simp] theorem around_length (C : Word) (x y : Nat) :
    (around C x y).length = x + C.length + y := by simp [around, Nat.add_assoc]

theorem around_infix {C : Word} {x y w : Nat} (hx : x ≤ w) (hy : y ≤ w) :
    around C x y <:+: around C w w := by
  obtain ⟨l, hl⟩ := (alt_prefix hx).reverse
  obtain ⟨r, hr⟩ := alt_prefix hy
  refine ⟨l, r, ?_⟩
  unfold around
  rw [← hl, ← hr]
  simp [List.append_assoc]

/-- Entries encode the run lengths minus two.  This representation makes all
    parameters unrestricted, including a one-run core (`ds = []`). -/
def tailRuns (ds : List Nat) : Word :=
  ds.flatMap fun d => false :: List.replicate (d+2) true

def core (d : Nat) (ds : List Nat) : Word :=
  List.replicate (d+2) true ++ tailRuns ds

private theorem tail_counts (ds : List Nat) :
    (tailRuns ds).count false = ds.length ∧
      2 * ds.length ≤ (tailRuns ds).count true := by
  induction ds with
  | nil => exact ⟨rfl, Nat.le_refl 0⟩
  | cons n ns ih =>
    rw [show tailRuns (n::ns) = (false :: List.replicate (n+2) true) ++ tailRuns ns
      from rfl]
    simp [List.count_replicate]
    omega

theorem core_counts (d : Nat) (ds : List Nat) :
    (core d ds).count false = ds.length ∧
      2 * (ds.length + 1) ≤ (core d ds).count true := by
  have := tail_counts ds
  simp [core, List.count_replicate]
  omega

/-! ## A cut with almost equal discrepancies -/

/-- The integer walk with steps +1 for a and -1 for b attains every
    intermediate nonnegative height. -/
theorem cut_at (C : Word) (t : Nat) (ht : C.count false + t ≤ C.count true) :
    ∃ p q : Word, C = p ++ q ∧ p.count true = p.count false + t := by
  induction C generalizing t with
  | nil =>
    simp only [List.count_nil] at ht
    exact ⟨[], [], rfl, by simp; omega⟩
  | cons a s ih =>
    cases t with
    | zero => exact ⟨[], a :: s, rfl, rfl⟩
    | succ t =>
      cases a with
      | false =>
        simp at ht
        obtain ⟨p,q,he,hp⟩ := ih (t+2) (by omega)
        exact ⟨false :: p, q, by simp [he], by simp; omega⟩
      | true =>
        simp at ht
        obtain ⟨p,q,he,hp⟩ := ih t (by omega)
        exact ⟨true :: p, q, by simp [he], by simp; omega⟩

/-- The discrepancy of the right part equals that of the left or exceeds
    it by one.  Both inequalities are expressed over natural numbers. -/
def NearCut (p q : Word) : Prop :=
  p.count true + q.count false ≤ q.count true + p.count false ∧
  q.count true + p.count false ≤ p.count true + q.count false + 1

theorem near_cut_exists (C : Word) (h : C.count false ≤ C.count true) :
    ∃ p q, C = p ++ q ∧ NearCut p q := by
  obtain ⟨p,q,he,hp⟩ := cut_at C ((C.count true - C.count false)/2) (by omega)
  refine ⟨p,q,he,?_⟩
  rw [he, List.count_append, List.count_append] at hp h
  unfold NearCut
  omega

theorem near_cut_lengths {p q : Word} {h : Nat} (hc : NearCut p q)
    (hb : (p ++ q).count false + 1 = h) :
    p.length < q.length + 2*h ∧ q.length < p.length + 2*h := by
  have := letter_total p
  have := letter_total q
  rw [List.count_append] at hb
  unfold NearCut at hc
  omega

/-- It suffices to choose the *left* overhang even.  The parity of the
    right overhang is then forced by the core. -/
theorem even_left_square {p q : Word} (hc : NearCut p q) {x y : Nat}
    (hx : 0 < x) (he : x % 2 = 0) (hl : x + p.length = q.length + y) :
    AbelianSquare (around (p ++ q) x y) := by
  have hp := letter_total p
  have hq := letter_total q
  unfold NearCut at hc
  rw [around, ← List.append_assoc, List.append_assoc ((alt x).reverse ++ p)]
  apply balanced_halves
  · simp only [List.length_append, List.length_reverse, alt_length]
    omega
  · simpa only [List.length_append, List.length_reverse, alt_length] using hl
  · simp only [List.count_append, List.count_reverse, alt_count]
    omega

/-! ## Two complete internal runs of different sizes -/

def InternalA (z : Word) (n : Nat) : Prop :=
  0 < n ∧ ([false] ++ List.replicate n true ++ [false]) <:+: z

def UniformA (z : Word) : Prop :=
  ∀ m n : Nat, InternalA z m → InternalA z n → m = n

private theorem core_prefix (d : Nat) (ds : List Nat) {y : Nat}
    (hy : 3 ≤ y) :
    (List.replicate (d+2) true ++ [false]) <+: (core d ds ++ alt y) := by
  have hb : [false] <+: (tailRuns ds ++ alt y) := by
    cases ds with
    | nil => exact alt_prefix (i := 1) (j := y) (by omega)
    | cons => simp [tailRuns]
  obtain ⟨s,hs⟩ := hb
  exact ⟨s, by simp only [core, List.append_assoc, hs]⟩

/-- An actual run of length `d+2` occurs between two b's, including when
    the core has a single run and the closing b comes from the collar. -/
theorem first_run (d : Nat) (ds : List Nat) {x y : Nat}
    (hx : 2 ≤ x) (hy : 3 ≤ y) : InternalA (around (core d ds) x y) (d+2) := by
  obtain ⟨l, hl⟩ := (alt_prefix (i := 1) (j := x) (by omega)).reverse
  change l ++ [false] = (alt x).reverse at hl
  obtain ⟨r, hr⟩ := core_prefix d ds hy
  refine ⟨by omega, l, r, ?_⟩
  rw [around, ← hl, List.append_assoc (l ++ [false]), ← hr]
  simp only [List.append_assoc]

theorem singleton_run (C : Word) (x : Nat) {y : Nat} (hy : 3 ≤ y) :
    InternalA (around C x y) 1 := by
  exact ⟨by decide, List.infix_append_of_infix_right (alt_prefix hy).isInfix⟩

theorem nonuniform (d : Nat) (ds : List Nat) {x y : Nat}
    (hx : 2 ≤ x) (hy : 3 ≤ y) : ¬UniformA (around (core d ds) x y) := by
  intro h
  have := h 1 (d+2) (singleton_run _ _ hy) (first_run d ds hx hy)
  omega

/-! ## The family of crossing squares -/

/-- Both overhangs grow by 2 per index.  If the left half of the core is
    shorter, allow a larger first overhang on the left to make up the deficit. -/
def startLeft (p q : Word) (h : Nat) : Nat :=
  if p.length ≤ q.length then 2*(h+1) else 2

def startRight (p q : Word) (h : Nat) : Nat :=
  startLeft p q h + p.length - q.length

def crossing (p q : Word) (h k : Nat) : Word :=
  around (p ++ q) (startLeft p q h + 2*k) (startRight p q h + 2*k)

theorem crossing_length_lt (p q : Word) (h : Nat) {i j : Nat} (hij : i < j) :
    (crossing p q h i).length < (crossing p q h j).length := by
  simp only [crossing, around_length]
  omega

theorem overhangs {p q : Word} {w h k : Nat} (hc : NearCut p q)
    (hb : (p ++ q).count false + 1 = h) (hk : k < w / 2 - h) :
    let x := startLeft p q h + 2*k
    let y := startRight p q h + 2*k
    2 ≤ x ∧ x ≤ w ∧ 3 ≤ y ∧ y ≤ w ∧ x % 2 = 0 ∧ x + p.length = q.length + y := by
  have := near_cut_lengths hc hb
  simp only [startRight, startLeft]
  split <;> omega

theorem crossing_spec {p q : Word} {w h k : Nat} (hc : NearCut p q)
    (hb : (p ++ q).count false + 1 = h) (hk : k < w / 2 - h) :
    crossing p q h k <:+: around (p ++ q) w w ∧ AbelianSquare (crossing p q h k) := by
  obtain ⟨hx,hw,_,hy,he,hl⟩ := overhangs hc hb hk
  exact ⟨around_infix hw hy, even_left_square hc (by omega) he hl⟩

theorem crossing_nodup (p q : Word) (h n : Nat) :
    ((List.range n).map (crossing p q h)).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  refine List.pairwise_lt_range.imp ?_
  intro i j hij he
  have := crossing_length_lt p q h hij
  rw [he] at this
  exact (Nat.lt_irrefl _ this)

/-- A literal crossing family. Each entry has an internal a-run of length 1
    and another of length at least 2, hence cannot be a basic periodic type. -/
theorem mountain_squares (d : Nat) (ds : List Nat) (w : Nat) :
    ∃ xs : List Word, xs.Nodup ∧ xs.length = w / 2 - (ds.length + 1) ∧
      ∀ u ∈ xs, u <:+: around (core d ds) w w ∧ AbelianSquare u ∧ ¬UniformA u := by
  have ⟨hf,ht⟩ := core_counts d ds
  obtain ⟨p,q,hc,hs⟩ := near_cut_exists (core d ds) (by omega)
  let h := ds.length + 1
  have hb : (p ++ q).count false + 1 = h := by rw [← hc, hf]
  refine ⟨(List.range (w / 2 - h)).map (crossing p q h), crossing_nodup _ _ _ _,
    by simp [h], ?_⟩
  intro u hu
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hu
  have hk' := List.mem_range.mp hk
  obtain ⟨hi,ha⟩ := crossing_spec hs hb hk'
  obtain ⟨hx,_,hy,_⟩ := overhangs hs hb hk'
  refine ⟨by rw [hc]; exact hi, ha, ?_⟩
  unfold crossing
  rw [← hc]
  exact nonuniform d ds hx hy

/-- Add the crossing family to *any* previously counted list of distinct
    square factors with equal lengths among all their complete internal a-runs. -/
theorem theta_add_crossing {W : Word} {d w : Nat} {ds : List Nat}
    (hC : around (core d ds) w w <:+: W) {base : List Word}
    (hn : base.Nodup)
    (hs : ∀ u ∈ base, u <:+: W ∧ AbelianSquare u ∧ UniformA u) :
    base.length + (w / 2 - (ds.length + 1)) ≤ theta W := by
  obtain ⟨xs,hx,hl,hq⟩ := mountain_squares d ds w
  rw [← hl, ← List.length_append]
  apply count_witnesses
  · refine List.nodup_append.mpr ⟨hn,hx,?_⟩
    intro u hu v hv he
    subst v
    exact (hq u hv).2.2 (hs u hu).2.2
  · intro u hu
    rcases List.mem_append.mp hu with ha | hb
    · exact ⟨(hs u ha).1,(hs u ha).2.1⟩
    · exact ⟨(hq u hb).1.trans hC,(hq u hb).2.1⟩

/-- Final arithmetic for the H=(1,1) case. The hypothesis on the base
    collection is the inequality obtained before counting crossing factors,
    with the two peak contributions and the possible three-way overlap. -/
theorem alternating_case {W : Word} {d w h₂ : Nat} {ds : List Nat}
    (hC : around (core d ds) w w <:+: W) (hm : ds.length + 1 ≤ h₂)
    {base : List Word} (hn : base.Nodup)
    (hs : ∀ u ∈ base, u <:+: W ∧ AbelianSquare u ∧ UniformA u)
    (credit : W.length + (ds.length + 1) + h₂ ≤ 4 * base.length + 2 + w) :
    W.length / 4 ≤ theta W := by
  have := theta_add_crossing hC hn hs
  omega

/-! ## The two mountains give *disjoint* additional families

In every crossing of an a-mountain all b's are isolated, whereas crossing
a b-mountain gives a run of at least two b's. Thus one may add both
contributions, even if the two alternating collars in W overlap.
-/

private def IsolatedB (z : Word) : Prop := ¬ [false,false] <:+: z

private theorem prefixA {z : Word} (hz : IsolatedB z) : IsolatedB (true::z) := by
  unfold IsolatedB at *
  rw [List.infix_cons_iff]
  simp [hz]

private theorem prefixBA {z : Word} (hz : IsolatedB (true::z)) :
    IsolatedB (false::true::z) := by
  unfold IsolatedB at *
  rw [List.infix_cons_iff]
  simp [hz]

private theorem isolated_alt (n : Nat) : IsolatedB (alt n) := by
  induction n using alt.induct with
  | case1 => intro h; have := h.length_le; simp [alt] at this
  | case2 => intro h; have := h.length_le; simp [alt] at this
  | case3 n ih => exact prefixBA (prefixA ih)

private theorem isolated_left (n : Nat) {z : Word} (hz : IsolatedB (true::z)) :
    IsolatedB ((alt n).reverse ++ (true::z)) := by
  induction n using alt.induct generalizing z with
  | case1 => exact hz
  | case2 => exact prefixBA hz
  | case3 n ih =>
    simp only [alt, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    exact ih (prefixA (prefixBA hz))

private theorem isolated_manyA (n : Nat) {z : Word} (hz : IsolatedB z) :
    IsolatedB (List.replicate n true ++ z) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    exact prefixA ih

private theorem isolated_tail (ds : List Nat) (y : Nat) :
    IsolatedB (tailRuns ds ++ alt y) := by
  induction ds with
  | nil => exact isolated_alt y
  | cons n ns ih =>
    rw [show tailRuns (n::ns) = (false :: List.replicate (n+2) true) ++ tailRuns ns
      from rfl, List.append_assoc, List.cons_append, List.replicate_succ,
      List.cons_append]
    exact prefixBA (prefixA (isolated_manyA _ ih))

theorem isolated_b_mountain (d : Nat) (ds : List Nat) (x y : Nat) :
    ¬[false,false] <:+: around (core d ds) x y := by
  rw [around, List.append_assoc, core, List.append_assoc, List.replicate_succ, List.cons_append]
  exact isolated_left _ (prefixA (isolated_manyA _ (isolated_tail ds y)))

def swap (z : Word) : Word := z.map Bool.not

@[simp] theorem swap_swap (z : Word) : swap (swap z) = z := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    change (!(!a)) :: swap (swap z) = a :: z
    simp [ih]

theorem swap_injective {u v : Word} (h : swap u = swap v) : u = v := by
  simpa only [swap_swap] using congrArg swap h

theorem swap_count (b : Bool) (z : Word) : (swap z).count b = z.count (!b) := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    change ((!a)::swap z).count b = (a::z).count (!b)
    cases a <;> cases b <;> simp at ih ⊢ <;> omega

theorem swap_square {u : Word} (hu : AbelianSquare u) : AbelianSquare (swap u) := by
  obtain ⟨p,q,rfl,hp,hl,ha,hb⟩ := hu
  rw [show swap (p ++ q) = swap p ++ swap q from List.map_append]
  apply balanced_halves
  · simpa [swap] using hp
  · simpa [swap] using hl
  · rw [swap_count, swap_count]; exact hb

private theorem nonuniform_has_aa {u : Word} (h : ¬ UniformA u) : [true,true] <:+: u := by
  by_cases noAA : [true,true] <:+: u
  · exact noAA
  have unique : ∀ n, InternalA u n → n = 1 := by
    intro n hn
    match n with
    | 0 => exact False.elim (Nat.lt_irrefl _ hn.1)
    | 1 => rfl
    | n+2 =>
      have ht : [true,true] <+: List.replicate (n+2) true := by
        simp [List.replicate_succ]
      exact False.elim (noAA ((ht.isInfix.trans (List.infix_append [false] _ [false])).trans hn.2))
  exact False.elim (h (fun m n hm hn => (unique m hm).trans (unique n hn).symm))

/-- Simultaneously add both disjoint families. The widths need not be equal.
    The base can include every square whose internal runs are uniform in each
    letter, including the three-run and pure squares. -/
theorem theta_add_both {W : Word} {d e w v : Nat} {ds es : List Nat}
    (ha : around (core d ds) w w <:+: W)
    (hb : swap (around (core e es) v v) <:+: W)
    {base : List Word} (hn : base.Nodup)
    (hs : ∀ u ∈ base, u <:+: W ∧ AbelianSquare u ∧ UniformA u ∧ UniformA (swap u)) :
    base.length + (w / 2 - (ds.length + 1)) + (v / 2 - (es.length + 1)) ≤ theta W := by
  obtain ⟨xs,hx,lx,sx⟩ := mountain_squares d ds w
  obtain ⟨ys,hy,ly,sy⟩ := mountain_squares e es v
  have ny : (ys.map swap).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact hy.imp (fun he h => he (swap_injective h))
  have ny' : ∀ u ∈ ys.map swap, u <:+: W ∧ AbelianSquare u ∧
      ¬ UniformA (swap u) ∧ [false,false] <:+: u := by
    intro u hu
    obtain ⟨y,hmem,rfl⟩ := List.mem_map.mp hu
    obtain ⟨hi,hq,hnq⟩ := sy y hmem
    refine ⟨(hi.map Bool.not).trans hb, swap_square hq, by rw [swap_swap]; exact hnq, ?_⟩
    exact (nonuniform_has_aa hnq).map Bool.not
  rw [← lx, ← ly, ← List.length_map (f := swap) (as := ys), ← List.length_append,
    ← List.length_append]
  apply count_witnesses
  · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hn,hx,?_⟩, ny, ?_⟩
    · intro u hu x hx' he
      subst x
      exact (sx u hx').2.2 (hs u hu).2.2.1
    · intro u hu y hy' he
      subst y
      rcases List.mem_append.mp hu with hu | hu
      · exact (ny' u hy').2.2.1 (hs u hu).2.2.2
      · exact isolated_b_mountain d ds w w ((ny' u hy').2.2.2.trans (sx u hu).1)
  · intro u hu
    rcases List.mem_append.mp hu with hx' | hy'
    · rcases List.mem_append.mp hx' with h | h
      · exact ⟨(hs u h).1,(hs u h).2.1⟩
      · exact ⟨(sx u h).1.trans ha,(sx u h).2.1⟩
    · exact ⟨(ny' u hy').1,(ny' u hy').2.1⟩

/-- In the alternating overlap case, each crossing gives additional slack.
    This improves the numerical conclusion of the one-mountain argument. -/
theorem alternating_case_stronger {W : Word} {d e w : Nat} {ds es : List Nat}
    (ha : around (core d ds) w w <:+: W)
    (hb : swap (around (core e es) w w) <:+: W)
    {base : List Word} (hn : base.Nodup)
    (hs : ∀ u ∈ base, u <:+: W ∧ AbelianSquare u ∧ UniformA u ∧ UniformA (swap u))
    (credit : W.length + (ds.length + 1) + (es.length + 1) ≤
      4 * base.length + 2 + w) :
    (W.length + 3 * ((w / 2 - (ds.length + 1)) +
      (w / 2 - (es.length + 1)))) / 4 ≤ theta W := by
  have := theta_add_both ha hb hn hs
  omega

/-! ## An unconditional application with two long runs

We build the base from ordinary squares in the longest alternating segment
and from both monochromatic runs. No lower bound on the base is assumed.
-/

private def Basic (W u : Word) : Prop :=
  u <:+: W ∧ AbelianSquare u ∧ UniformA u ∧ UniformA (swap u)

private theorem pure_uniform (a : Bool) (n : Nat) : UniformA (List.replicate n a) := by
  intro i j hi _
  have hf := hi.2.mem (a := false) (by simp)
  have ht := hi.2.mem (a := true) (by simp [List.mem_replicate, Nat.ne_of_gt hi.1])
  rw [List.mem_replicate] at hf ht
  exact False.elim (by cases a <;> simp_all)

private theorem replicate_infix {m n : Nat} (a : Bool) (h : m ≤ n) :
    List.replicate m a <:+: List.replicate n a := by
  refine ⟨[], List.replicate (n-m) a, ?_⟩
  rw [List.nil_append, List.replicate_append_replicate, Nat.add_sub_of_le h]

private theorem doubled (z : Word) (hz : 0 < z.length) : AbelianSquare (z ++ z) :=
  balanced_halves hz rfl rfl

private def pureSquare (a : Bool) (k : Nat) : Word := List.replicate (2*(k+1)) a

private theorem pure_basic {W : Word} {a : Bool} {n k : Nat}
    (hi : List.replicate n a <:+: W) (hk : k < n / 2) : Basic W (pureSquare a k) := by
  unfold pureSquare
  refine ⟨(replicate_infix a (by omega : 2*(k+1) ≤ n)).trans hi,
    ?_, pure_uniform _ _, by rw [swap, List.map_replicate]; exact pure_uniform _ _⟩
  rw [show 2*(k+1) = (k+1)+(k+1) by omega, ← List.replicate_append_replicate]
  exact doubled _ (by simp)

private def pureList (a : Bool) (n : Nat) := (List.range (n/2)).map (pureSquare a)

private theorem pure_nodup (a : Bool) (n : Nat) : (pureList a n).Nodup := by
  unfold pureList List.Nodup
  rw [List.pairwise_map]
  refine List.pairwise_lt_range.imp ?_
  intro i j hij he
  have hl := congrArg List.length he
  simp only [pureSquare, List.length_replicate] at hl
  omega

private theorem pure_base {W : Word} {m n : Nat}
    (ha : List.replicate m true <:+: W) (hb : List.replicate n false <:+: W) :
    ∃ xs : List Word, xs.Nodup ∧ xs.length = m/2+n/2 ∧
      (∀ u ∈ xs, Basic W u) ∧ (∀ u ∈ xs, ¬(true ∈ u ∧ false ∈ u)) := by
  refine ⟨pureList true m ++ pureList false n, ?_, by simp [pureList], ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨pure_nodup _ _, pure_nodup _ _, ?_⟩
    intro u hu v hv he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    have hm : true ∈ pureSquare true i := by simp [pureSquare, List.mem_replicate]
    rw [he] at hm
    simp [pureSquare] at hm
  · intro u hu
    rcases List.mem_append.mp hu with hu|hu
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
      exact pure_basic ha (List.mem_range.mp hk)
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
      exact pure_basic hb (List.mem_range.mp hk)
  · intro u hu h
    rcases List.mem_append.mp hu with hu|hu <;>
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hu <;>
      simp [pureSquare] at h

private theorem alt_append (i j : Nat) :
    alt (2*i+j) = alt (2*i) ++ alt j := by
  induction i with
  | zero => simp [alt]
  | succ i ih =>
    rw [show 2*(i+1)+j = 2*i+j+2 by omega, show 2*(i+1) = 2*i+2 by omega]
    simp [alt, ih]

private theorem alt_swap_shift (n : Nat) : alt (n+1) = false :: swap (alt n) := by
  induction n using alt.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 n ih =>
    rw [show n+2+1 = (n+1)+2 by omega, alt, alt.eq_3 n, ih]
    rfl

private theorem alt_uniform (n : Nat) : UniformA (alt n) ∧ UniformA (swap (alt n)) := by
  constructor
  · by_cases h : UniformA (alt n)
    · exact h
    have hbb := (nonuniform_has_aa h).map Bool.not
    have hi : swap (alt n) <:+: alt (n+1) := by rw [alt_swap_shift]; exact ⟨[false],[],by simp⟩
    exact False.elim (isolated_alt _ (hbb.trans hi))
  · by_cases h : UniformA (swap (alt n))
    · exact h
    have hbb : [false,false] <:+: swap (swap (alt n)) := (nonuniform_has_aa h).map Bool.not
    rw [swap_swap] at hbb
    exact False.elim (isolated_alt _ hbb)

private def AlternatingFactor (W : Word) (m : Nat) : Prop :=
  alt m <:+: W ∨ swap (alt m) <:+: W

private theorem alternating_phases {W : Word} {N n : Nat}
    (hf : AlternatingFactor W N) (hn : n < N) :
    alt n <:+: W ∧ swap (alt n) <:+: W := by
  have hl := (alt_prefix (Nat.le_of_lt hn)).isInfix
  have hr : swap (alt n) <:+: alt N := by
    apply List.IsInfix.trans _ (alt_prefix hn).isInfix
    rw [alt_swap_shift]
    exact ⟨[false],[],by simp⟩
  rcases hf with h|h
  · exact ⟨hl.trans h, hr.trans h⟩
  · have h' : swap (swap (alt n)) <:+: swap (alt N) := hr.map Bool.not
    rw [swap_swap] at h'
    exact ⟨h'.trans h, (hl.map Bool.not).trans h⟩

private def phase (b : Bool) (k : Nat) :=
  let z := alt (4*(k+1))
  if b then swap z else z

private theorem phase_head (b : Bool) (k : Nat) :
    ∃ t, phase b k = b :: (!b) :: t := by
  rw [phase, show 4*(k+1) = 4*k+2+2 by omega, alt]
  cases b <;> exact ⟨_,rfl⟩

private theorem phase_basic {W : Word} {n k : Nat} (hf : AlternatingFactor W n)
    (hk : k < (n-1)/4) (b : Bool) : Basic W (phase b k) := by
  obtain ⟨hl,hr⟩ := alternating_phases hf (by omega : 4*(k+1) < n)
  obtain ⟨h₁,h₂⟩ := alt_uniform (4*(k+1))
  have hq : AbelianSquare (alt (4*(k+1))) := by
    rw [show 4*(k+1) = 2*(k+1)+2*(k+1) by omega, alt_append]
    exact doubled _ (by simp)
  cases b
  · exact ⟨hl,hq,h₁,h₂⟩
  · exact ⟨hr,swap_square hq,h₂,by simp [phase, h₁]⟩

private def phaseList (b : Bool) (n : Nat) :=
  (List.range ((n-1)/4)).map (phase b)

private theorem phase_nodup (b : Bool) (n : Nat) : (phaseList b n).Nodup := by
  unfold phaseList List.Nodup
  rw [List.pairwise_map]
  refine List.pairwise_lt_range.imp ?_
  intro i j hij he
  have hl := congrArg List.length he
  cases b <;> simp [phase, swap] at hl <;> omega

private theorem alternating_base {W : Word} {n : Nat} (hf : AlternatingFactor W n) :
    ∃ xs : List Word, xs.Nodup ∧ xs.length = 2*((n-1)/4) ∧
      (∀ u ∈ xs, Basic W u) ∧ (∀ u ∈ xs, true ∈ u ∧ false ∈ u) := by
  refine ⟨phaseList false n ++ phaseList true n, ?_, by simp [phaseList, Nat.two_mul], ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨phase_nodup _ _, phase_nodup _ _, ?_⟩
    intro u hu v hv he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨s,hs⟩ := phase_head false i
    obtain ⟨t,ht⟩ := phase_head true j
    rw [hs,ht] at he
    simp at he
  · intro u hu
    rcases List.mem_append.mp hu with hu|hu <;>
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu <;>
      exact phase_basic hf (List.mem_range.mp hk) _
  · intro u hu
    rcases List.mem_append.mp hu with hu|hu
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨t,ht⟩ := phase_head false k
      simp [ht]
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨t,ht⟩ := phase_head true k
      simp [ht]

/-- An unconditional lower bound from run lengths, an alternating segment,
    and two collared mountains contained anywhere in a word. -/
theorem two_mountains_bound {W : Word} {d e w v m n r : Nat} {ds es : List Nat}
    (ha : around (core d ds) w w <:+: W)
    (hb : swap (around (core e es) v v) <:+: W)
    (h₁ : List.replicate m true <:+: W) (h₂ : List.replicate n false <:+: W)
    (hf : alt r <:+: W ∨ swap (alt r) <:+: W) :
    m/2+n/2+2*((r-1)/4)+(w/2-(ds.length+1))+(v/2-(es.length+1)) ≤ theta W := by
  obtain ⟨xs,hx,lx,bx,cx⟩ := pure_base h₁ h₂
  obtain ⟨ys,hy,ly,by',cy⟩ := alternating_base hf
  rw [← lx, ← ly, ← List.length_append]
  apply theta_add_both ha hb
  · refine List.nodup_append.mpr ⟨hx,hy,?_⟩
    intro u hu v hv he
    subst v
    exact cx u hu (cy u hv)
  · intro u hu
    rcases List.mem_append.mp hu with h|h
    · exact bx u h
    · exact by' u h

end Workshop17.Abelian
