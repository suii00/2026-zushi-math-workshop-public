module

public import Mathlib
public import EdgeLoss.Branch

@[expose] public section

/-!
# Section 4. The potential after deleting the edge between the hubs

There are `l = R - 1` internal vertices. Index `i : Fin l` represents `t_(i+1)`.
The spine includes the two hubs, d, the internal vertices and **all** of Q.
The two leaves at each root are indistinguishable in the branch state.
-/

noncomputable section
namespace EdgeLoss.Path
open scoped goldenRatio
open Finset

variable {l m : ℕ} {Q : Type}

abbrev V (l : ℕ) (Q : Type) := Option Bool ⊕ (Fin l ⊕ Q)
abbrev hub (h : Bool) : V l Q := .inl (some h)
abbrev d : V l Q := .inl none
abbrev path (i : Fin l) : V l Q := .inr (.inl i)
abbrev core (q : Q) : V l Q := .inr (.inr q)

/-- The edges on the spine, listed in the direction from the hubs to the core.
The construction uses at least one internal vertex. -/
inductive Link (G : SimpleGraph Q) (c : Q) : V l Q → V l Q → Prop
  | trunk (h) : Link G c (hub h) d
  | first (i : Fin l) (hi : i.val = 0) : Link G c d (path i)
  | along (i j : Fin l) (h : i.val + 1 = j.val) : Link G c (path i) (path j)
  | last (i : Fin l) (hi : i.val + 1 = l) : Link G c (path i) (core c)
  | inside {x y} (h : G.Adj x y) : Link G c (core x) (core y)

def Adj (G : SimpleGraph Q) (c : Q) (x y : V l Q) : Prop :=
  Link G c x y ∨ Link G c y x

variable {G : SimpleGraph Q} {c : Q} {x y z : V l Q}

theorem Adj.symm (h : Adj G c x y) : Adj G c y x := Or.symm h

def depth : V l Q → ℕ
  | .inl _ => 0
  | .inr (.inl i) => i.val
  | .inr (.inr _) => l

def weight (v : V l Q) : ℝ :=
  (φ⁻¹) ^ depth v + match v with
    | .inl (some _) => 1
    | _ => 0

@[simp] theorem weight_hub (h : Bool) : weight (hub h : V l Q) = 2 := by
  norm_num [weight, hub, depth]

@[simp] theorem weight_d : weight (d : V l Q) = 1 := by
  simp [weight, depth]

@[simp] theorem weight_path (i : Fin l) : weight (path i : V l Q) = (φ⁻¹) ^ i.val := by
  simp [weight, depth]

@[simp] theorem weight_core (q : Q) : weight (core q : V l Q) = (φ⁻¹) ^ l := by
  simp [weight, depth]

private theorem depth_step (h : Adj G c x y) : depth y ≤ depth x + 1 := by
  rcases h with h | h <;> cases h <;> simp [depth] <;> omega

private theorem depth_weight (x : V l Q) : (φ⁻¹) ^ depth x ≤ weight x := by
  rcases x with (_ | _) | (_ | _) <;> simp [weight]

private theorem near_d (h : Adj G c d x) : depth x = 0 := by
  rcases h with h | h <;> cases h <;> simp [depth, *]

private theorem near_hub (h : Bool) (a : Adj G c (hub h) x) : x = d := by
  rcases a with a | a <;> cases a
  rfl

private theorem inv_pos_phi : 0 < φ⁻¹ := inv_pos.mpr Real.goldenRatio_pos

private theorem partition : φ⁻¹ + (φ⁻¹) ^ 2 = 1 := by
  rw [Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq]
  ring

/-- A two-edge walk pays for its last peg. This covers the first triple
`d,t₁,t₂` and the last one `t_(R-1),c,q` even though their weights repeat.
Landing on a hub uses the exceptional triple of weights 1,1,2 (or 2,1,2). -/
theorem triangle (a : Adj G c x y) (b : Adj G c y z) :
    weight z ≤ weight x + weight y := by
  by_cases h : ∃ u, z = hub u
  · obtain ⟨u, rfl⟩ := h
    have hy := near_hub u b.symm
    subst y
    have hx := depth_weight x
    rw [near_d a.symm, pow_zero] at hx
    rw [weight_hub, weight_d]
    linarith
  have hz : weight z = (φ⁻¹) ^ depth z := by
    rcases z with (_ | u) | (_ | _)
    · simp [weight]
    · exact (h ⟨u, rfl⟩).elim
    · simp [weight]
    · simp [weight]
  have hle := (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le
  have hy := depth_step b.symm
  have hx := depth_step a.symm
  calc
    weight z = (φ⁻¹) ^ (depth z + 2) + (φ⁻¹) ^ (depth z + 1) := by
      rw [hz, pow_add, pow_add, pow_one, ← mul_add, add_comm (_ ^ 2), partition, mul_one]
    _ ≤ (φ⁻¹) ^ depth x + (φ⁻¹) ^ depth y := by
      exact add_le_add (pow_le_pow_of_le_one inv_pos_phi.le hle (by omega))
        (pow_le_pow_of_le_one inv_pos_phi.le hle hy)
    _ ≤ _ := add_le_add (depth_weight _) (depth_weight _)


/-- The geometric tail left after the internal vertices is kept explicitly. -/
theorem path_sum (l : ℕ) :
    (∑ i : Fin l, (φ⁻¹) ^ i.val) = (1 - (φ⁻¹) ^ l) * φ ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (φ⁻¹) ^ i)]
  have h : 1 - φ⁻¹ = (φ⁻¹) ^ 2 := by linarith [partition]
  rw [← geom_sum_mul_neg, h, inv_pow, mul_assoc, inv_mul_cancel₀, mul_one]
  exact pow_ne_zero _ Real.goldenRatio_ne_zero

theorem path_bound (l : ℕ) : (∑ i : Fin l, (φ⁻¹) ^ i.val) ≤ φ ^ 2 := by
  rw [path_sum]
  exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (pow_nonneg inv_pos_phi.le _))

theorem core_bound {n : ℕ} (hn : 0 < n)
    (hl : Real.logb φ n + 4 ≤ (l : ℝ) + 1) :
    (n : ℝ) * (φ⁻¹) ^ l ≤ (φ⁻¹) ^ 3 := by
  have lg : Real.logb φ n ≤ (l : ℝ) - 3 := by linarith
  have hp := Real.goldenRatio_pos
  have h := (Real.logb_le_iff_le_rpow Real.one_lt_goldenRatio (by exact_mod_cast hn)).mp lg
  rw [Real.rpow_sub hp, Real.rpow_natCast, Real.rpow_ofNat] at h
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul]
  exact (le_div_iff₀ (by positivity)).mp h

theorem strict_budget : 8 + φ ^ 2 + (φ⁻¹) ^ 3 < 11 := by
  have a : φ < 5 / 3 := by nlinarith [Real.goldenRatio_sq]
  have b : φ⁻¹ = φ - 1 := by
    rw [Real.inv_goldenRatio]
    linarith [Real.goldenRatio_add_goldenConj]
  have t : (φ⁻¹) ^ 3 = 2 * φ⁻¹ - 1 := by
    rw [pow_succ, show (φ⁻¹) ^ 2 = 1 - φ⁻¹ by linarith [partition]]
    nlinarith [partition]
  linarith [Real.goldenRatio_sq]


/-! ## Moves and potential -/

abbrev Index (m : ℕ) := Bool × Fin m
abbrev Branch := Bool × Fin 3
abbrev Branches (m : ℕ) := Index m → Branch
abbrev Board (l m : ℕ) (Q : Type) := Finset (V l Q) × Branches m

def score (B : Branches m) : ℤ := ∑ i, w (B i).1 (B i).2.val

def potential (S : Board l m Q) : ℝ :=
  2 + (score S.2 : ℝ) + ∑ v ∈ S.1, weight v

open Function (update)

private theorem update_score (B : Branches m) (i : Index m) (p : Bool) (j : Fin 3) :
    score (update B i (p, j)) = score B + w p j.val - w (B i).1 (B i).2.val := by
  have h : score (update B i (p, j)) - score B = w p j.val - w (B i).1 (B i).2.val := by
    unfold score
    rw [← sum_sub_distrib, sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Function.update_of_ne hk]
    · simp
  omega

variable [DecidableEq Q]

/-- A spine jump is given by its two edges. For a jump touching a branch
we list its possible forms, in the order of the table in the manuscript.
The same base set `s` and branch assignment `B` on both sides leave every
unmentioned peg unchanged. -/
inductive Move (G : SimpleGraph Q) (c : Q) :
    Board l m Q → Board l m Q → Prop
  | spine (s : Finset (V l Q)) (B : Branches m) (x y z : V l Q)
      (a : Adj G c x y) (b : Adj G c y z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
      (hx : x ∉ s) (hy : y ∉ s) (hz : z ∉ s) :
      Move G c (insert x (insert y s), B) (insert z s, B)
  | leafRootLeaf (s : Finset (V l Q)) (B : Branches m) (i : Index m) :
      Move G c (s, update B i (true, 1)) (s, update B i (false, 1))
  | leafRootHub (s : Finset (V l Q)) (B : Branches m) (i : Index m) (j k : Fin 3)
      (e : k.val = j.val + 1) (hs : hub i.1 ∉ s) :
      Move G c (s, update B i (true, j)) (insert (hub i.1) s, update B i (false, k))
  | hubRootLeaf (s : Finset (V l Q)) (B : Branches m) (i : Index m) (j k : Fin 3)
      (e : j.val = k.val + 1) (hs : hub i.1 ∉ s) :
      Move G c (insert (hub i.1) s, update B i (true, j)) (s, update B i (false, k))
  | rootHubRoot (s : Finset (V l Q)) (B : Branches m) (i u : Index m) (j k : Fin 3)
      (ne : u ≠ i) (side : u.1 = i.1) (hs : hub i.1 ∉ s) :
      Move G c (insert (hub i.1) s, update (update B i (true, j)) u (false, k))
        (s, update (update B i (false, j)) u (true, k))
  | rootHubD (s : Finset (V l Q)) (B : Branches m) (i : Index m) (j : Fin 3)
      (hs : hub i.1 ∉ s) (hd : d ∉ s) :
      Move G c (insert (hub i.1) s, update B i (true, j)) (insert d s, update B i (false, j))
  | dHubRoot (s : Finset (V l Q)) (B : Branches m) (i : Index m) (j : Fin 3)
      (hs : hub i.1 ∉ s) (hd : d ∉ s) :
      Move G c (insert d (insert (hub i.1) s), update B i (false, j)) (s, update B i (true, j))

variable {S T : Board l m Q}

theorem move_nonincrease (h : Move G c S T) : potential T ≤ potential S := by
  cases h with
  | spine s B x y z a b xy _ _ hx hy hz =>
    have hxy : x ∉ insert y s := by simp [xy, hx]
    simp only [potential, sum_insert hxy, sum_insert hy, sum_insert hz]
    linarith [triangle a b]
  | leafRootLeaf s B i =>
    have h := (local_jumps 1 0).1 (by decide)
    simp only [potential, update_score, Fin.val_one, h]
    push_cast
    linarith
  | leafRootHub s B i j k e hs =>
    have h := (local_jumps j.val 0).2.1
    simp only [potential, update_score, sum_insert hs, weight_hub, e]
    rify at h
    push_cast
    linarith
  | hubRootLeaf s B i j k e hs =>
    have h := (local_jumps j.val 0).2.2.1 (by omega)
    rw [show j.val - 1 = k.val by omega] at h
    simp only [potential, update_score, sum_insert hs, weight_hub]
    rify at h
    push_cast
    linarith
  | rootHubRoot s B i u j k ne _ hs =>
    have h := (local_jumps j.val k.val).2.2.2.1
    simp only [potential, update_score, Function.update_of_ne ne, sum_insert hs, weight_hub]
    rify at h
    push_cast
    linarith
  | rootHubD s B i j hs hd =>
    have h := (local_jumps j.val 0).2.2.2.2.1
    simp only [potential, update_score, sum_insert hs, sum_insert hd, weight_hub, weight_d]
    rify at h
    push_cast
    linarith
  | dHubRoot s B i j hs hd =>
    have h := (local_jumps j.val 0).2.2.2.2.2.1
    have hd' : d ∉ insert (hub i.1) s := by simp [d, hub, show Sum.inl none ∉ s from hd]
    simp only [potential, update_score, sum_insert hs, sum_insert hd', weight_hub, weight_d]
    rify at h
    push_cast
    linarith

theorem play_nonincrease (h : Relation.ReflTransGen (Move G c) S T) :
    potential T ≤ potential S := by
  induction h with
  | refl => exact le_rfl
  | tail _ step ih => exact (move_nonincrease step).trans ih


/-! ## A single initial hole -/

variable [Fintype Q]

def holes (B : Branches m) : ℕ := ∑ i, (1 - (B i).1.toNat + (B i).2.val)

def OneHole (S : Board l m Q) : Prop := (univ \ S.1).card + holes S.2 = 1

private theorem score_le_holes (B : Branches m) : score B ≤ (holes B : ℤ) := by
  unfold score holes
  rw [Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [w]
  have hb : (B i).1.toNat ≤ 1 := by cases (B i).1 <;> decide
  split <;> omega

theorem potential_lt_eleven {n : ℕ} (h : OneHole S) (hn : 0 < n)
    (hc : Fintype.card Q ≤ n) (hl : Real.logb φ n + 4 ≤ (l : ℝ) + 1) :
    potential S < 11 := by
  have hs : score S.2 ≤ 1 := by
    have := score_le_holes S.2
    unfold OneHole at h
    omega
  have hu : ∑ v ∈ S.1, weight v ≤ ∑ v : V l Q, weight v := by
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => ?_
    exact (pow_nonneg inv_pos_phi.le _).trans (depth_weight i)
  have hcore : (∑ q : Q, weight (core q : V l Q)) ≤ (φ⁻¹) ^ 3 := by
    simp only [weight_core, sum_const, card_univ, nsmul_eq_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (Fintype.card Q : ℝ) ≤ n)
      (pow_nonneg inv_pos_phi.le _)) (core_bound hn hl)
  have hall : (∑ v : V l Q, weight v) ≤ 5 + φ ^ 2 + (φ⁻¹) ^ 3 := by
    rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool, Fintype.sum_sum_type]
    change weight (d : V l Q) + (weight (hub true : V l Q) + weight (hub false : V l Q)) +
      ((∑ i : Fin l, weight (path i : V l Q)) + (∑ q : Q, weight (core q : V l Q))) ≤ _
    simp only [weight_d, weight_hub, weight_path]
    linarith [path_bound l]
  rify at hs
  unfold potential
  linarith [strict_budget]

/-! ## Independent terminal boards -/

def internal (s : Finset (V l Q)) : Finset (Fin l) := univ.filter (fun i => path i ∈ s)
def remote (s : Finset (V l Q)) : Finset Q := univ.filter (fun q => core q ∈ s)

def bit (s : Finset (V l Q)) (v : V l Q) : ℕ := if v ∈ s then 1 else 0

private theorem split_sum {A : Type} [AddCommMonoid A]
    (s : Finset (V l Q)) (f : V l Q → A) :
    (∑ v ∈ s, f v) =
      (if d ∈ s then f d else 0) +
        ((if hub true ∈ s then f (hub true) else 0) +
          (if hub false ∈ s then f (hub false) else 0)) +
      ((∑ i ∈ internal s, f (path i)) + (∑ q ∈ remote s, f (core q))) := by
  rw [← show univ.filter (fun v => v ∈ s) = s by ext; simp, sum_filter]
  simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool]
  simp [internal, remote, sum_filter, hub, d, path, core]


def branchPegs (b : Branch) : ℕ := b.1.toNat + (2 - b.2.val)

def gadgetPegs (S : Board l m Q) : ℕ :=
  bit S.1 (hub true) + bit S.1 (hub false) + bit S.1 d +
    ∑ i, branchPegs (S.2 i)

def pegs (S : Board l m Q) : ℕ := S.1.card + ∑ i, branchPegs (S.2 i)

theorem pegs_parts (S : Board l m Q) :
    pegs S = gadgetPegs S + (internal S.1).card + (remote S.1).card := by
  have h := split_sum S.1 (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at h
  unfold pegs gadgetPegs bit
  omega

structure Independent (G : SimpleGraph Q) (c : Q) (S : Board l m Q) : Prop where
  spine : ∀ x ∈ S.1, ∀ y ∈ S.1, ¬Adj G c x y
  roots : ∀ i, (S.2 i).1 = true → (S.2 i).2.val = 2 ∧ hub i.1 ∉ S.1

private theorem branch_lower (b : Branch) (h : b.1 = true → b.2.val = 2) :
    1 + 3 * ((branchPegs b : ℤ) - 2) ≤ w b.1 b.2.val := by
  have ht := branch_terminal b.1 b.2.val (fun u => (h u).ge)
  unfold branchPegs
  omega

omit [DecidableEq Q] [Fintype Q] in
private theorem branches_lower (h : Independent G c S) :
    (2 : ℤ) * m + 3 * ((∑ i, (branchPegs (S.2 i) : ℤ)) - 4 * m) ≤ score S.2 := by
  have hb := sum_le_sum (s := univ) (fun i _ =>
    branch_lower (S.2 i) (fun u => (h.roots i u).1))
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib] at hb
  simp only [sum_const, card_univ, Index, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hb
  unfold score
  linarith

omit [Fintype Q] in
private theorem hub_d (h : Independent G c S) (u : Bool) :
    bit S.1 (hub u) + bit S.1 d ≤ 1 := by
  unfold bit
  split_ifs with ha hb
  · exact (h.spine _ ha _ hb (Or.inl (.trunk u))).elim
  all_goals decide

private theorem trunk_lower (h : Independent G c S) :
    3 * ((bit S.1 (hub true) : ℝ) + bit S.1 (hub false) + bit S.1 d) ≤
      2 + ∑ v ∈ S.1, weight v := by
  have ht := trunk_terminal _ _ _ (hub_d h true) (hub_d h false)
  rify at ht
  rw [split_sum]
  have ho : 0 ≤ (∑ i ∈ internal S.1, weight (path i : V l Q)) +
      ∑ q ∈ remote S.1, weight (core q : V l Q) := by
    apply add_nonneg <;> apply sum_nonneg <;> intro v _ <;>
      exact (pow_nonneg inv_pos_phi.le _).trans (depth_weight _)
  simp only [weight_hub, weight_d, bit] at *
  split_ifs at * <;> norm_num at * <;> linarith

/-- For an independent position, the surviving gadget pegs force a lower
bound for the actual potential of the entire board. -/
theorem terminal_lower (h : Independent G c S) :
    (2 : ℝ) * m + 3 * ((gadgetPegs S : ℝ) - 4 * m) ≤ potential S := by
  have hb := branches_lower h
  rify at hb
  unfold potential gadgetPegs
  push_cast
  linarith [trunk_lower h]

omit [Fintype Q] in
theorem internal_bound (h : Independent G c S) :
    (internal S.1).card ≤ (l + 1) / 2 := by
  rw [← card_range ((l + 1) / 2)]
  refine card_le_card_of_injOn (fun i : Fin l => i.val / 2) ?_ ?_
  · intro i _
    change i.val / 2 ∈ range _
    rw [mem_range]
    omega
  · intro i hi j hj he
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    have hij : i.val + 1 ≠ j.val :=
      fun e => h.spine _ hi' _ hj' (Or.inl (.along i j e))
    have hji : j.val + 1 ≠ i.val :=
      fun e => h.spine _ hj' _ hi' (Or.inl (.along j i e))
    change i.val / 2 = j.val / 2 at he
    exact Fin.ext (by omega)

theorem remote_bound (h : Independent G c S) :
    (remote S.1).card ≤ G.indepNum := by
  apply SimpleGraph.IsIndepSet.card_le_indepNum
  intro x hx y hy _ a
  exact h.spine _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (Or.inl (.inside a))


/-- Any independent outcome of a one-hole play after deletion loses at
least `k` pegs compared with the count in the pre-deletion construction.
The hypotheses need no parity restriction, since the lower bound before
deletion is used separately. -/
theorem terminal_loss {k n : ℕ} (hm : 3 * k + 8 ≤ 2 * m) (hn : 0 < n)
    (hc : Fintype.card Q ≤ n) (hl : Real.logb φ n + 4 ≤ (l : ℝ) + 1)
    (start : OneHole S) (play : Relation.ReflTransGen (Move G c) S T)
    (finish : Independent G c T) :
    pegs T + k ≤ 4 * m + (l + 1) / 2 + G.indepNum := by
  have hw := lt_of_le_of_lt ((terminal_lower finish).trans (play_nonincrease play))
    (potential_lt_eleven start hn hc hl)
  have hi : (2 : ℤ) * m + 3 * ((gadgetPegs T : ℤ) - 4 * m) < 11 := by exact_mod_cast hw
  have hq := loss (gadgetPegs T) (4 * m) k m (by omega) hi
  rw [pegs_parts]
  have := internal_bound finish
  have := remote_bound finish
  omega

/-- If a play with the edge kept attains `before` pegs and the indicated
lower bound, its score exceeds every such outcome by at least `k`.
Here the order `n` includes the `6m+3` gadget vertices. -/
theorem loss_from_witness {k before : ℕ}
    (hm : 3 * k + 8 ≤ 2 * m)
    (hl : Real.logb φ (↑(6 * m + 3 + l + Fintype.card Q : ℕ)) + 4 ≤ (l : ℝ) + 1)
    (witness : 4 * m + (l + 1) / 2 + G.indepNum ≤ before)
    (start : OneHole S) (play : Relation.ReflTransGen (Move G c) S T)
    (finish : Independent G c T) : pegs T + k ≤ before :=
  (terminal_loss hm (by omega) (by omega) hl start play finish).trans witness

#print axioms triangle
#print axioms path_sum
#print axioms move_nonincrease
#print axioms potential_lt_eleven
#print axioms terminal_lower
#print axioms terminal_loss
#print axioms loss_from_witness

end EdgeLoss.Path
