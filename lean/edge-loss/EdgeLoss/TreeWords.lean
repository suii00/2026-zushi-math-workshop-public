module

public import Mathlib

@[expose] public section

/-!
# Passing requests up a rooted tree

Each letter records one jump through the boundary of a subtree. This
file proves the inductive bounds and the initial-hole condition in
TreeWords.md. The small-tree search and the interpretation of a word
as a play on a graph are separate.
-/

namespace EdgeLoss.TreeWords

inductive Letter
  | F | S | E | R
  deriving DecidableEq

open Letter

abbrev Word := List Letter

/-- Number of requests using two vertices outside. -/
def pairs : Word → ℕ
  | [] => 0
  | F :: w | E :: w => pairs w + 1
  | _ :: w => pairs w

/-- Number of requests using one vertex outside. -/
def singles : Word → ℕ
  | [] => 0
  | S :: w | R :: w => singles w + 1
  | _ :: w => singles w

/-- Requests directed out of the subtree. -/
def outgoing : Word → ℕ
  | [] => 0
  | E :: w | R :: w => outgoing w + 1
  | _ :: w => outgoing w

/-- The children are served in order. Set the root to its target after
the last child. An inward jump over a child consumes the root and is
internal to the enlarged tree. An outward one fills the root. -/
def lift (z : Bool) : Bool → Word → Word
  | o, [] => if o = z then [] else [if z then F else E]
  | o, F :: w => (if o then [] else [F]) ++ S :: lift z false w
  | o, S :: w => (if o then [] else [F]) ++ lift z false w
  | o, E :: w => (if o then [] else [F]) ++ R :: lift z false w
  | o, R :: w => (if o then [E] else []) ++ lift z true w

theorem count_length (w : Word) : pairs w + singles w = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [pairs, singles] <;> omega

/-- The unconditional bounds also apply when the root is the initial hole. -/
theorem lift_bounds (z o : Bool) (w : Word) :
    singles (lift z o w) = pairs w ∧
    outgoing (lift z o w) ≤ outgoing w + o.toNat ∧
    pairs (lift z o w) ≤ w.length + z.toNat + o.toNat := by
  induction w generalizing o with
  | nil => cases o <;> cases z <;> decide
  | cons a w ih =>
    have h₀ := ih false
    have h₁ := ih true
    simp at h₀ h₁
    cases a <;> cases o <;>
      simp [lift, pairs, singles, outgoing] <;> omega

/-- If a child request consumes the root, its initial peg saves a pair. -/
theorem save_pair (z o : Bool) (w : Word) (h : ∃ a ∈ w, a ≠ R) :
    pairs (lift z o w) + o.toNat ≤ w.length + z.toNat := by
  induction w generalizing o with
  | nil => simp at h
  | cons a w ih =>
    have h₀ := (lift_bounds z false w).2.2
    simp at h₀
    cases a with
    | R =>
      have h₁ := ih true (by simpa using h)
      simp at h₁
      cases o <;> simp [lift, pairs] <;> omega
    | _ => cases o <;> simp [lift, pairs] <;> omega

/-- When all child requests fill the root, the output consists only of E. -/
theorem only_R (z : Bool) (w : Word) (h : ∀ a ∈ w, a = R) :
    pairs (lift z true w) ≤ outgoing w + 1 := by
  induction w with
  | nil => cases z <;> decide
  | cons a w ih =>
    obtain ⟨rfl, h'⟩ := List.forall_mem_cons.mp h
    specialize ih h'
    simp [lift, pairs, outgoing]
    omega

/-- A prefix sufficient to start with a full exterior, even after
putting the subtree first at any number of subsequent lifts. -/
inductive Ready : Word → Prop
  | fs (u : Word) : Ready (F :: S :: u)
  | sf (u : Word) : Ready (S :: F :: u)
  | ff (u : Word) : Ready (F :: F :: u)
  | fe (u : Word) : Ready (F :: E :: u)

theorem Ready.append {w : Word} (h : Ready w) (u : Word) : Ready (w ++ u) := by
  cases h <;> simp only [List.cons_append] <;> constructor

theorem Ready.lift {w : Word} (h : Ready w) (z : Bool) : Ready (lift z true w) := by
  cases h <;> simp [TreeWords.lift] <;> constructor

theorem Ready.first {w : Word} (h : Ready w) : ∃ u, w = F :: u ∨ w = S :: u := by
  cases h <;> simp

theorem counts_append (u v : Word) :
    pairs (u ++ v) = pairs u + pairs v ∧
    singles (u ++ v) = singles u + singles v ∧
    outgoing (u ++ v) = outgoing u + outgoing v := by
  induction u with
  | nil => simp [pairs, singles, outgoing]
  | cons a u ih =>
    cases a <;> simp [pairs, singles, outgoing] <;> omega

open Nat (fib)

/-- An ordinary child forest with no initial hole. -/
structure Full (n : ℕ) (w : Word) : Prop where
  pair : pairs w ≤ fib n
  single : singles w ≤ fib (n - 1)
  back : outgoing w ≤ n
  tiny : n ≤ 1 → w = []

/-- The numerical bounds with one choice of initial hole. The
prefix requirement for an internal hole is expressed by Ready. -/
structure Sharp (n : ℕ) (z : Bool) (w : Word) : Prop where
  pair : pairs w ≤ fib (n - 6) + z.toNat
  single : singles w ≤ fib (n - 7) + (!z).toNat
  back : outgoing w ≤ n

/-- Both prices for the same word. The reverse requests are charged too. -/
theorem Sharp.prices {n : ℕ} {z : Bool} {w : Word} (h : Sharp n z w) (hn : 7 ≤ n) :
    2 * pairs w + singles w ≤ fib (n - 4) + 1 + z.toNat ∧
    3 * pairs w + 2 * singles w ≤ fib (n - 3) + 2 + z.toNat ∧
    outgoing w ≤ n := by
  have a : fib (n - 5) = fib (n - 7) + fib (n - 6) := by
    convert Nat.fib_add_two (n := n - 7) using 2 <;> congr 1 <;> omega
  have b : fib (n - 4) = fib (n - 6) + fib (n - 5) := by
    convert Nat.fib_add_two (n := n - 6) using 2 <;> congr 1 <;> omega
  have c : fib (n - 3) = fib (n - 5) + fib (n - 4) := by
    convert Nat.fib_add_two (n := n - 5) using 2 <;> congr 1 <;> omega
  obtain ⟨p, s, e⟩ := h
  cases z <;> simp at p s ⊢ <;> omega

/-- Extra room for the sum of lengths after adding at least one sibling. -/
theorem fib_shift {m a : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a) :
    fib m + fib (a + 1) ≤ fib (m + a) := by
  induction a, ha using Nat.le_induction with
  | base =>
    have h := Nat.fib_lt_fib_succ hm
    rw [Nat.fib_two]
    omega
  | succ a _ ih =>
    rw [← Nat.add_assoc, Nat.fib_add_one (n := m + a) (by omega), Nat.fib_add_two]
    have h : fib a ≤ fib (m + a - 1) := Nat.fib_mono (by omega)
    omega

private theorem fib_linear (k : ℕ) (hk : 6 ≤ k) : k + 7 ≤ fib (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    have h := Nat.fib_lt_fib_succ (n := k + 1) (by omega)
    omega

private theorem fib_linear_large (k : ℕ) (hk : 9 ≤ k) :
    2 * (k + 6) ≤ fib k ∧ 7 * (k + 6) ≤ 2 * fib (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    have h : 5 ≤ fib (k - 1) :=
      le_trans (show 5 ≤ fib 5 by decide) (Nat.fib_mono (by omega))
    have h₁ := Nat.fib_add_one (n := k) (by omega)
    have h₂ := Nat.fib_add_two (n := k)
    rw [show k + 1 + 1 = k + 2 by omega]
    omega

theorem Full.mono {m n : ℕ} {w : Word} (h : Full m w) (hmn : m ≤ n) : Full n w :=
  ⟨h.pair.trans (Nat.fib_mono hmn), h.single.trans (Nat.fib_mono (by omega)),
    h.back.trans hmn, fun hn => h.tiny (by omega)⟩

theorem Full.append {m a : ℕ} {w v : Word} (h : Full m w) (k : Full a v) :
    Full (m + a) (w ++ v) := by
  by_cases hm : m ≤ 1
  · rw [h.tiny hm, List.nil_append]
    exact k.mono (by omega)
  by_cases ha : a ≤ 1
  · rw [k.tiny ha, List.append_nil]
    exact h.mono (by omega)
  obtain ⟨p, s, e⟩ := counts_append w v
  refine ⟨?_, ?_, ?_, by omega⟩
  · rw [p]
    exact (Nat.add_le_add h.pair (k.pair.trans Nat.fib_le_fib_succ)).trans
      (fib_shift (by omega) (by omega))
  · rw [s, show m + a - 1 = m + (a - 1) by omega]
    exact (Nat.add_le_add (h.single.trans (Nat.fib_mono (show m - 1 ≤ m by omega)))
      (k.single.trans Nat.fib_le_fib_succ)).trans (fib_shift (by omega) (by omega))
  · rw [e]
    exact Nat.add_le_add h.back k.back

theorem Full.length {n : ℕ} {w : Word} (h : Full n w) :
    w.length ≤ fib (n + 1) := by
  by_cases hn : n = 0
  · rw [h.tiny (by omega)]
    simp
  rw [Nat.fib_add_one hn, ← count_length, Nat.add_comm]
  exact Nat.add_le_add h.single h.pair

theorem Full.parent {a : ℕ} {w : Word} (h : Full a w) (z : Bool) (ha : 12 ≤ a) :
    Full (a + 1) (lift z true w) := by
  obtain ⟨s, e, _⟩ := lift_bounds z true w
  have b := h.back
  simp at e
  refine ⟨?_, by simpa [s] using h.pair, by omega, by omega⟩
  by_cases hw : ∃ c ∈ w, c ≠ R
  · have k := save_pair z true w hw
    have l := h.length
    cases z <;> simp at k <;> omega
  · push Not at hw
    have k := only_R z w hw
    have l := fib_linear a (by omega)
    omega

/-- Sufficient bounds before adjoining the root, where n counts that root. -/
structure ForLift (n : ℕ) (z : Bool) (w : Word) : Prop where
  pair : pairs w ≤ fib (n - 7) + (!z).toNat
  length : w.length ≤ fib (n - 6) + 1
  back : outgoing w + 1 ≤ n

theorem ForLift.parent {n : ℕ} {z : Bool} {w : Word} (h : ForLift n z w)
    (hn : 13 ≤ n) : Sharp n z (lift z true w) := by
  obtain ⟨s, e, _⟩ := lift_bounds z true w
  have back := h.back
  simp at e
  refine ⟨?_, s.symm ▸ h.pair, by omega⟩
  by_cases hw : ∃ c ∈ w, c ≠ R
  · have k := save_pair z true w hw
    have l := h.length
    simp at k
    omega
  · push Not at hw
    have k := only_R z w hw
    have l := fib_linear (n - 7) (by omega)
    rw [show n - 7 + 1 = n - 6 by omega] at l
    omega

theorem Sharp.length {n : ℕ} {w : Word} {z : Bool} (h : Sharp n z w) (hn : 7 ≤ n) :
    w.length ≤ fib (n - 5) + 1 := by
  have a : fib (n - 5) = fib (n - 7) + fib (n - 6) := by
    convert Nat.fib_add_two (n := n - 7) using 2 <;> congr 1 <;> omega
  have t := count_length w
  obtain ⟨p, s, _⟩ := h
  cases z <;> simp at p s <;> omega

/-- A large first child may carry the unique initial hole. The remaining
forest is served from full occupancy. Independence only enters via hu. -/
theorem Sharp.with_siblings {m a : ℕ} {u z : Bool} {w v : Word}
    (h : Sharp m u w) (k : Full a v) (hm : 12 ≤ m) (hu : u.toNat ≤ (!z).toNat) :
    ForLift (m + a + 1) z (w ++ v) := by
  have p := h.pair
  have l := h.length (by omega)
  have b := h.back
  by_cases ha : a = 0
  · subst a
    rw [k.tiny (by omega), List.append_nil, show m + 0 + 1 = m + 1 by omega]
    refine ⟨?_, ?_, by omega⟩
    · rw [show m + 1 - 7 = m - 6 by omega]
      omega
    · rw [show m + 1 - 6 = m - 5 by omega]
      exact l
  have pp := k.pair
  have ll := k.length
  have bb := k.back
  obtain ⟨eqp, _, eqb⟩ := counts_append w v
  refine ⟨?_, ?_, by omega⟩
  · rw [show m + a + 1 - 7 = m - 6 + a by omega, eqp]
    have t := fib_shift (m := m - 6) (a := a) (by omega) (by omega)
    have t' : fib a ≤ fib (a + 1) := Nat.fib_le_fib_succ
    omega
  · rw [show m + a + 1 - 6 = m - 5 + a by omega, List.length_append]
    have t := fib_shift (m := m - 5) (a := a) (by omega) (by omega)
    omega

/-- Linear bounds on groups of children. The constants are doubled
or multiplied by five so that all checks are integral. -/
structure Linear (d p l n : ℕ) (w : Word) : Prop where
  pair : d * pairs w ≤ p * n
  length : d * w.length ≤ l * n
  back : outgoing w ≤ n

theorem Linear.append {d p l m a : ℕ} {w v : Word}
    (h : Linear d p l m w) (k : Linear d p l a v) :
    Linear d p l (m + a) (w ++ v) := by
  obtain ⟨eqp, _, eqb⟩ := counts_append w v
  constructor
  · rw [eqp, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add h.pair k.pair
  · rw [List.length_append, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add h.length k.length
  · rw [eqb]
    exact Nat.add_le_add h.back k.back

theorem Linear.small {n : ℕ} {w : Word} (h : Linear 5 3 5 n w) (z : Bool)
    (hn : 12 ≤ n) (hn' : n ≤ 14) : ForLift (n + 1) z w := by
  have t : 3 * n ≤ 5 * fib (n + 1 - 7) ∧ n ≤ fib (n + 1 - 6) := by
    interval_cases n <;> decide
  obtain ⟨p, l, b⟩ := h
  constructor <;> omega

theorem Linear.large {n : ℕ} {w : Word} (h : Linear 2 4 7 n w) (z : Bool)
    (hn : 15 ≤ n) : ForLift (n + 1) z w := by
  have t := fib_linear_large (n - 6) (by omega)
  rw [show n - 6 + 6 = n by omega, show n - 6 + 1 = n + 1 - 6 by omega] at t
  obtain ⟨p, l, b⟩ := h
  rw [show n - 6 = n + 1 - 7 by omega] at t
  constructor <;> omega

/-- Concatenated full-start words of a forest of total size n.
The parameter m is an upper bound on the size of each component. -/
structure Forest (n m : ℕ) (w : Word) : Prop where
  full : Full n w
  medium : m ≤ 11 ∨ n ≤ 11 → Linear 2 4 7 n w
  small : m ≤ 7 ∨ n ≤ 7 → Linear 5 3 5 n w

theorem Forest.empty (m : ℕ) : Forest 0 m [] := by
  constructor
  · constructor <;> simp [pairs, singles, outgoing]
  · intro _
    constructor <;> simp [pairs, outgoing]
  · intro _
    constructor <;> simp [pairs, outgoing]

theorem Forest.weaken {m k n : ℕ} {w : Word} (h : Forest n m w) (hm : m ≤ k) :
    Forest n k w :=
  ⟨h.full, fun _ => h.medium (by omega), fun _ => h.small (by omega)⟩

theorem Forest.append {n a m : ℕ} {w v : Word}
    (h : Forest n m w) (k : Forest a m v) : Forest (n + a) m (w ++ v) := by
  refine ⟨h.full.append k.full, ?_, ?_⟩
  · intro _
    exact (h.medium (by omega)).append (k.medium (by omega))
  · intro _
    exact (h.small (by omega)).append (k.small (by omega))

/-- Two choices for each subtree. The first word starts full. The
second may use the hole. For a tree with at most seven vertices the
first word can also be used as the second. -/
structure Bounds (m : ℕ) (u : Bool) (w t : Word) : Prop where
  full : Forest m m w
  small : m ≤ 11 → Linear 5 3 5 m t
  large : 12 ≤ m → Sharp m u t

/-- Use the full-start words for all children if the largest has
at most eleven vertices and their total size is at least fifteen. -/
def useFull (m a : ℕ) : Prop := m ≤ 11 ∧ 15 ≤ m + a

instance (m a : ℕ) : Decidable (useFull m a) := by
  unfold useFull
  infer_instance

def parentWord (m a : ℕ) (z : Bool) (w t v : Word) : Word :=
  lift z true ((if useFull m a then w else t) ++ v)

/-- The complete numerical induction step. The first child is largest,
with size m and target u. Its siblings have total size a. -/
theorem Bounds.parent {m a : ℕ} {z u : Bool} {w t v : Word}
    (h : Bounds m u w t) (k : Forest a m v)
    (hu : u.toNat ≤ (!z).toNat) (hn : 12 ≤ m + a) :
    Bounds (m + a + 1) z (lift z true (w ++ v)) (parentWord m a z w t v) := by
  have all := h.full.append k
  refine ⟨⟨all.full.parent z hn, by omega, by omega⟩, by omega, ?_⟩
  intro _
  unfold parentWord
  apply ForLift.parent _ (by omega)
  split
  · rename_i hf
    unfold useFull at hf
    exact (all.medium (by omega)).large z hf.2
  · rename_i hf
    unfold useFull at hf
    by_cases hm : 12 ≤ m
    · exact (h.large hm).with_siblings k.full hm hu
    · have l := (h.small (by omega)).append (k.small (by omega))
      exact l.small z hn (by omega)

/-- If the alternative word was selected and starts with the prescribed
prefix, adjoining the siblings and the parent preserves that property. -/
theorem parentWord_ready {m a : ℕ} {z : Bool} {w t v : Word}
    (hf : ¬useFull m a) (h : Ready t) : Ready (parentWord m a z w t v) := by
  rw [parentWord, ite_eq_right hf]
  exact (h.append v).lift z

end EdgeLoss.TreeWords
