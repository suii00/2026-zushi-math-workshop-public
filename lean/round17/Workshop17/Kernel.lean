import Std

/-!
# Problem 09. Finite Ramanujan kernels and independent permutations

A list of distinct primes represents a squarefree modulus. The finite
identities below only require positive local moduli. We use the local kernel
p * 1[x=y] - 1. Its integer Gram representation replaces complex characters.
All sums retain repetitions. No size bound from the analytic large sieve
is assumed or established here.
-/

namespace Workshop17.Kernel

def total {α : Type} (xs : List α) (f : α → Int) : Int := (xs.map f).sum

private theorem congr_total {α : Type} {xs : List α} {f g : α → Int}
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  rw [total, total, List.map_eq_map_iff.mpr h]

private theorem total_add {α : Type} (xs : List α) (f g : α → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem total_sub {α : Type} (xs : List α) (f g : α → Int) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem total_left {α : Type} (xs : List α) (r : Int) (f : α → Int) :
    total xs (fun x => r * f x) = r * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Int.mul_add] at ih ⊢
    rw [ih]

private theorem total_right {α : Type} (xs : List α) (r : Int) (f : α → Int) :
    total xs (fun x => f x * r) = total xs f * r := by
  rw [Int.mul_comm _ r, ← total_left]
  exact congr_total fun x _ => Int.mul_comm _ _

private theorem total_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [total, List.map_nil, List.map_cons, List.sum_cons, List.sum_nil] at ih ⊢
      omega
  | cons x xs ih =>
    change total ys (f x) + total xs (fun z => total ys (f z)) =
      total ys (fun y => f x y + total xs (fun z => f z y))
    rw [total_add, ih]

private theorem total_nonneg {α : Type} (xs : List α) (f : α → Int)
    (h : ∀ x, 0 ≤ f x) : 0 ≤ total xs f := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => exact Int.add_nonneg (h x) ih

private theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_nonneg h' h'

/-- Integer Cauchy-Schwarz by summing the squares of all two-row minors. -/
theorem cauchy {α : Type} (xs : List α) (f g : α → Int) :
    total xs (fun x => f x*g x) * total xs (fun x => f x*g x) ≤
    total xs (fun x => f x*f x) * total xs (fun x => g x*g x) := by
  have h : 0 ≤ total xs (fun x => total xs (fun y =>
      (f x*f x) * (g y*g y) + (g x*g x) * (f y*f y)
        - (2 * (f x*g x)) * (f y*g y))) := by
    refine total_nonneg _ _ (fun x => total_nonneg _ _ (fun y => ?_))
    have he : (f x*f x) * (g y*g y) + (g x*g x) * (f y*f y)
        - (2 * (f x*g x)) * (f y*g y) =
        (f x*g y-g x*f y) * (f x*g y-g x*f y) := by grind only
    rw [he]
    exact square_nonneg _
  simp only [total_sub, total_add] at h
  simp only [total_left] at h
  rw [total_right, total_right, total_right, total_left] at h
  grind only

private theorem total_indicator (x : Nat) (a : Int) (n : Nat) :
    total (List.range n) (fun i => if x = i then a else 0) = if x < n then a else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [List.range_succ]
    simp only [total, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_nil, List.sum_nil] at ih ⊢
    rw [ih]
    split <;> split <;> split <;> omega

private theorem total_const (a : Int) (n : Nat) :
    total (List.range n) (fun _ => a) = n * a := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [List.range_succ]
    simp only [total, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_nil, List.sum_nil] at ih ⊢
    rw [ih]
    grind only

def localK (p x y : Nat) : Int := (if x = y then (p : Int) else 0) - 1

private theorem centred {p y : Nat} (hy : y < p) :
    total (List.range p) (localK p y) = 0 := by
  unfold localK
  rw [total_sub, total_indicator, ite_eq_left hy, total_const]
  simp

theorem local_gram {p x y : Nat} (hx : x < p) (hy : y < p) :
    total (List.range p) (fun r => localK p x r * localK p y r) =
      (p : Int) * localK p x y := by
  calc
    _ = total (List.range p) (fun r =>
        (if x = r then (p : Int)*localK p x y else 0) - localK p y r) := by
      apply congr_total
      intro r _
      by_cases h : x = r
      · subst r
        have he : localK p x y = localK p y x := by simp [localK, eq_comm]
        rw [he, ite_eq_left rfl, show localK p x x = (p:Int)-1 by simp [localK]]
        grind only
      · simp [localK,h]
    _ = _ := by rw [total_sub, total_indicator, ite_eq_left hx, centred hy, Int.sub_zero]

/-- An index is evaluated separately at each local modulus. -/
abbrev Row := Nat → Nat
abbrev Relabel := Nat → Nat → Nat

def row (i : Nat) : Row := fun _ => i
def moved (π : Relabel) (x : Row) : Row := fun p => π p (x p % p)

/-- Only equality of residue classes matters. Local permutations are enough. -/
def Preserves (ps : List Nat) (π : Relabel) : Prop :=
  ∀ p ∈ ps, ∀ s t : Nat, s < p → t < p → (π p s % p = π p t % p ↔ s = t)

def kernel : List Nat → Row → Row → Int
  | [], _, _ => 1
  | p::ps, x, y => localK p (x p % p) (y p % p) * kernel ps x y

def Valid (ps : List Nat) : Prop := ∀ p ∈ ps, 0 < p

theorem kernel_invariant {ps : List Nat} {π : Relabel}
    (hp : Valid ps) (hπ : Preserves ps π) (x y : Row) :
    kernel ps (moved π x) (moved π y) = kernel ps x y := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h := hp p (by simp)
    have he := hπ p (by simp) _ _ (Nat.mod_lt (x p) h) (Nat.mod_lt (y p) h)
    have hi := ih (fun q hq => hp q (by simp [hq])) (fun q hq => hπ q (by simp [hq]))
    simp only [kernel, hi, localK, moved, he]

private theorem total_flat {α β : Type} (xs : List α) (F : α → List β) (g : β → Int) :
    total (xs.flatMap F) g = total xs (fun x => total (F x) g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]

private theorem total_map {α β : Type} (xs : List α) (F : α → β) (g : β → Int) :
    total (xs.map F) g = total xs (fun x => g (F x)) := by
  simp [total, Function.comp_def]

/-- Tensor products of centred local indicators. -/
def features : List Nat → List (Row → Int)
  | [] => [fun _ => 1]
  | p::ps => (List.range p).flatMap fun r =>
      (features ps).map fun φ x => localK p (x p % p) r * φ x

theorem gram {ps : List Nat} (hp : Valid ps) (x y : Row) :
    total (features ps) (fun φ => φ x * φ y) = (ps.prod : Int) * kernel ps x y := by
  induction ps with
  | nil => simp [total, features, kernel]
  | cons p ps ih =>
    have h := hp p (by simp)
    have hi := ih (fun q hq => hp q (by simp [hq]))
    rw [features, total_flat]
    calc
      _ = total (List.range p) (fun r =>
          (localK p (x p % p) r * localK p (y p % p) r) *
            ((ps.prod : Int) * kernel ps x y)) := by
        apply congr_total
        intro r _
        rw [total_map, ← hi, ← total_left]
        exact congr_total fun φ _ => by grind only
      _ = _ := by
        rw [total_right, local_gram (Nat.mod_lt _ h) (Nat.mod_lt _ h), kernel, List.prod_cons,
          Int.natCast_mul]
        grind only

def pairs (ps : List Nat) (A B : List Row) : Int :=
  total A fun x => total B fun y => kernel ps x y

def energy (ps : List Nat) (A : List Row) := pairs ps A A

theorem energy_invariant {ps : List Nat} {π : Relabel}
    (hp : Valid ps) (hπ : Preserves ps π) (A : List Row) :
    energy ps (A.map (moved π)) = energy ps A := by
  unfold energy pairs
  rw [total_map]
  apply congr_total
  intro x _
  rw [total_map]
  exact congr_total (fun y _ => kernel_invariant hp hπ x y)

theorem pairs_gram {ps : List Nat} (hp : Valid ps) (A B : List Row) :
    total (features ps) (fun φ => total A φ * total B φ) =
      (ps.prod : Int) * pairs ps A B := by
  calc
    _ = total (features ps) (fun φ => total A (fun x => total B (fun y => φ x * φ y))) := by
      apply congr_total
      intro φ _
      simp only [total_left, total_right]
    _ = total A (fun x => total B (fun y =>
          total (features ps) (fun φ => φ x * φ y))) := by
      rw [total_swap (features ps) A]
      exact congr_total fun x _ => total_swap (features ps) B (fun φ y => φ x * φ y)
    _ = _ := by simp only [gram hp, total_left, pairs]

private theorem prod_pos {ps : List Nat} (hp : Valid ps) : 0 < (ps.prod : Int) := by
  rw [Int.natCast_pos]
  induction ps with
  | nil => exact Nat.lt_succ_self 0
  | cons p ps ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hp p (by simp)) (ih (fun q hq => hp q (by simp [hq])))

theorem pairs_squared_le {ps : List Nat} (hp : Valid ps) (A B : List Row) :
    pairs ps A B * pairs ps A B ≤ energy ps A * energy ps B := by
  have h := cauchy (features ps) (total A) (total B)
  rw [pairs_gram hp, pairs_gram hp, pairs_gram hp] at h
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (prod_pos hp) (prod_pos hp))
  simpa only [energy, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using h

/-- T_q with the permutation applied to its first argument. -/
def T (ps : List Nat) (π : Relabel) (A B : List Nat) :=
  pairs ps ((A.map row).map (moved π)) (B.map row)

/-- The key bound uses two *unpermuted* energies. -/
theorem error_squared_le {ps : List Nat} {π : Relabel}
    (hp : Valid ps) (hπ : Preserves ps π) (A B : List Nat) :
    T ps π A B * T ps π A B ≤ energy ps (A.map row) * energy ps (B.map row) := by
  have h := pairs_squared_le hp ((A.map row).map (moved π)) (B.map row)
  rw [energy_invariant hp hπ] at h
  exact h

/-! ## Exact inclusion expansion

For a list of distinct primes, choosing a sublist is exactly choosing a
squarefree divisor. For arbitrary lists this identity counts choices by
position, including repetitions.
-/

def choices : List Nat → List (List Nat)
  | [] => [[]]
  | p::ps => choices ps ++ (choices ps).map (p :: ·)

/-- Integer indicator of simultaneous local agreement. -/
def agree : List Nat → Row → Row → Int
  | [], _, _ => 1
  | p::ps, x, y =>
    if x p % p = y p % p then agree ps x y else 0

theorem agree_spec (ps : List Nat) (x y : Row) :
    agree ps x y = 1 ↔ ∀ p ∈ ps, x p % p = y p % p := by
  induction ps with
  | nil => simp [agree]
  | cons p ps ih =>
    rw [agree]
    split <;> simp_all

theorem agree_binary (ps : List Nat) (x y : Row) :
    agree ps x y = 0 ∨ agree ps x y = 1 := by
  induction ps with
  | nil => exact Or.inr rfl
  | cons p ps ih =>
    rw [agree]
    split
    · exact ih
    · exact Or.inl rfl

private theorem total_append {α : Type} (xs ys : List α) (f : α → Int) :
    total (xs ++ ys) f = total xs f + total ys f := by
  simp only [total, List.map_append, List.sum_append]

theorem choices_expansion (ps : List Nat) (x y : Row) :
    total (choices ps) (fun qs => kernel qs x y) = (ps.prod : Int) * agree ps x y := by
  induction ps with
  | nil => simp [choices,total,kernel,agree]
  | cons p ps ih =>
    rw [choices, total_append, total_map]
    simp only [kernel, total_left, ih, List.prod_cons, Int.natCast_mul, agree, localK]
    split <;> grind only

/-- C_d, counting ordered input pairs that agree after local relabeling. -/
def C (ps : List Nat) (π : Relabel) (A B : List Nat) : Int :=
  total A fun i => total B fun j => agree ps (moved π (row i)) (row j)

theorem C_identity (ps : List Nat) (π : Relabel) (A B : List Nat) :
    (ps.prod : Int) * C ps π A B = total (choices ps) (fun qs => T qs π A B) := by
  unfold C T pairs
  simp only [total_map]
  rw [total_swap (choices ps) A, ← total_left]
  apply congr_total
  intro i _
  rw [total_swap (choices ps) B, ← total_left]
  exact congr_total fun j _ => (choices_expansion ps _ _).symm

private theorem total_constant_list {α : Type} (xs : List α) (a : Int) :
    total xs (fun _ => a) = (xs.length : Int) * a := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    grind only

theorem empty_term (π : Relabel) (A B : List Nat) :
    T [] π A B = (A.length : Int) * B.length := by
  simp [T, pairs, kernel, total_constant_list]


/-! ## The summed error inequality, before applying the large sieve -/

theorem energy_nonneg {ps : List Nat} (hp : Valid ps) (A : List Row) :
    0 ≤ energy ps A := by
  apply Int.le_of_mul_le_mul_left _ (prod_pos hp)
  rw [Int.mul_zero, energy, ← pairs_gram hp]
  exact total_nonneg _ _ (fun _ => square_nonneg _)

private theorem product_cross {a b c d x y : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : x*x ≤ a*b) (hy : y*y ≤ c*d) :
    2*x*y ≤ a*d+c*b := by
  have h := Int.mul_le_mul hx hy (square_nonneg y) (Int.mul_nonneg ha hb)
  have hs := square_nonneg (a*d-c*b)
  have hsq : (2*x*y)*(2*x*y) ≤ (a*d+c*b)*(a*d+c*b) := by
    have h' := Int.mul_le_mul_of_nonneg_left h (by decide : (0:Int) ≤ 4)
    grind only
  have hnn := Int.add_nonneg (Int.mul_nonneg ha hd) (Int.mul_nonneg hc hb)
  by_cases hl : 2*x*y ≤ a*d+c*b
  · exact hl
  · have hpos : 0 < 2*x*y - (a*d+c*b) := by omega
    have hpos' : 0 < 2*x*y + (a*d+c*b) := by omega
    have := Int.mul_pos hpos hpos'
    grind only

private theorem sum_errors {α : Type} (xs : List α) (a b t : α → Int)
    (h : ∀ x ∈ xs, 0 ≤ a x ∧ 0 ≤ b x ∧ t x * t x ≤ a x * b x) :
    0 ≤ total xs a ∧ 0 ≤ total xs b ∧
      total xs t * total xs t ≤ total xs a * total xs b := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨ha,hb,ht⟩ := h x (by simp)
    obtain ⟨hc,hd,hu⟩ := ih (fun y hy => h y (by simp [hy]))
    have hh := product_cross ha hb hc hd ht hu
    refine ⟨Int.add_nonneg ha hc, Int.add_nonneg hb hd, ?_⟩
    change (t x + total xs t)*(t x + total xs t) ≤
      (a x + total xs a)*(b x + total xs b)
    grind only

/-- The square of the sum of the absolute T terms is bounded by the product
    of the two sums of unpermuted energies. An arbitrary dyadic block of
    squarefree moduli can be used for `block`. -/
theorem block_error_squared_le {block : List (List Nat)} {π : Relabel}
    (hp : ∀ ps ∈ block, Valid ps) (hπ : ∀ ps ∈ block, Preserves ps π)
    (A B : List Nat) :
    let H := total block (fun ps => ((T ps π A B).natAbs : Int))
    H * H ≤ total block (fun ps => energy ps (A.map row)) *
      total block (fun ps => energy ps (B.map row)) := by
  refine (sum_errors block (fun ps => energy ps (A.map row))
    (fun ps => energy ps (B.map row)) (fun ps => ((T ps π A B).natAbs : Int)) ?_).2.2
  intro ps hm
  refine ⟨energy_nonneg (hp ps hm) _, energy_nonneg (hp ps hm) _, ?_⟩
  rw [← Int.natCast_mul, Int.natAbs_mul_self]
  exact error_squared_le (hp ps hm) (hπ ps hm) A B

end Workshop17.Kernel
