import Mathlib

/-!
# Representation-independent global lifting for banana-tree moves

An arm has an arbitrary type `α`; the quantities attached to it are functions
into `Nat`. A global configuration consists of a root contribution and a finite
family of arms. The results do not depend on the encoding of an arm.

The root is deliberately *not* included in `trunkSum`/`trunkParity`: the
invariant concerns trunks and midpoints only.
-/

open scoped BigOperators

namespace BananaTree

universe u v w

variable {ι : Type u} {α : Type v}

/-- Package an arm with its leaf capacity, so unindexed weights can vary `k_i`. -/
structure WithCapacity (α : Type v) where
  k : Nat
  value : α

namespace WithCapacity

/-- Turn a capacity-dependent local measure into a measure on packaged arms. -/
def measure (weight : Nat → α → Nat) (x : WithCapacity α) : Nat :=
  weight x.k x.value

@[simp] theorem measure_apply (weight : Nat → α → Nat) (k : Nat) (x : α) :
    measure weight ⟨k, x⟩ = weight k x := rfl

end WithCapacity

/-- A root contribution together with a compressed state for every arm. -/
structure Config (ι : Type u) (α : Type v) where
  root : Nat
  arm : ι → α

namespace Config

variable [Fintype ι] [DecidableEq ι]

/-- A root contribution plus a sum of per-arm contributions. -/
def total (root : Nat) (weight : α → Nat) (arm : ι → α) : Nat :=
  root + ∑ i, weight (arm i)

/-- The global `S` associated to a local weight function. -/
def S (localS : α → Nat) (c : Config ι α) : Nat :=
  total c.root localS c.arm

/-- The global `H` associated to a local height function. -/
def H (localH : α → Nat) (c : Config ι α) : Nat :=
  total c.root localH c.arm

/-- The number of pegs on trunks and midpoints (root excluded). -/
def trunkSum (localTrunk : α → Nat) (c : Config ι α) : Nat :=
  ∑ i, localTrunk (c.arm i)

/-- Parity of `trunkSum`, as an element of `ZMod 2`. -/
def trunkParity (localTrunk : α → Nat) (c : Config ι α) : ZMod 2 :=
  (trunkSum localTrunk c : ZMod 2)

/-- Parity of `trunkSum`, stated with the usual remainder on `Nat`. -/
def trunkParityNat (localTrunk : α → Nat) (c : Config ι α) : Nat :=
  trunkSum localTrunk c % 2

/-- Replace one arm, leaving the root unchanged. -/
def setArm (c : Config ι α) (i : ι) (x : α) : Config ι α where
  root := c.root
  arm := Function.update c.arm i x

/-- Replace the root and one arm simultaneously. -/
def setRootArm (c : Config ι α) (newRoot : Nat) (i : ι) (x : α) : Config ι α where
  root := newRoot
  arm := Function.update c.arm i x

/-- Replace two arms. Theorems about two-arm moves require distinct indices. -/
def setTwoArms (c : Config ι α) (i j : ι) (x y : α) : Config ι α where
  root := c.root
  arm := Function.update (Function.update c.arm i x) j y

/-- Replace the root and two arms simultaneously. The `a_i-r-a_j` jump uses
this operation with `newRoot = 0`. -/
def setRootTwoArms (c : Config ι α) (newRoot : Nat) (i j : ι) (x y : α) : Config ι α where
  root := newRoot
  arm := Function.update (Function.update c.arm i x) j y

/-- Sum after replacing one entry, with unaffected entries kept separately. -/
theorem sum_update {M : Type w} [AddCommMonoid M]
    (weight : α → M) (arm : ι → α) (i : ι) (x : α) :
    (∑ j, weight (Function.update arm i x j)) =
      weight x + ∑ j ∈ Finset.univ.erase i, weight (arm j) := by
  have h := Finset.sum_update_of_mem (s := Finset.univ) (i := i)
    (Finset.mem_univ i) (fun j => weight (arm j)) (weight x)
  rw [Finset.sdiff_singleton_eq_erase] at h
  simpa only [Function.update_apply, apply_ite] using h

/-- The same decomposition for the original sum. -/
theorem sum_original {M : Type w} [AddCommMonoid M]
    (weight : α → M) (arm : ι → α) (i : ι) :
    weight (arm i) + ∑ j ∈ Finset.univ.erase i, weight (arm j) =
      ∑ j, weight (arm j) := by
  exact Finset.add_sum_erase Finset.univ (fun j => weight (arm j))
    (Finset.mem_univ i)

/-- Sum after two distinct updates. The common remainder contains precisely
the arms unaffected by both updates. -/
theorem sum_update_two {M : Type w} [AddCommMonoid M]
    (weight : α → M) (arm : ι → α) (i j : ι) (x y : α) (hij : i ≠ j) :
    (∑ t, weight (Function.update (Function.update arm i x) j y t)) =
      weight x + (weight y +
        ∑ t ∈ (Finset.univ.erase i).erase j, weight (arm t)) := by
  rw [Function.update_comm hij]
  rw [sum_update]
  have hjmem : j ∈ Finset.univ.erase i :=
    Finset.mem_erase_of_ne_of_mem (Ne.symm hij) (Finset.mem_univ j)
  rw [← Finset.add_sum_erase (Finset.univ.erase i)
    (fun t => weight (Function.update arm j y t)) hjmem]
  rw [Function.update_self]
  have hrest :
      (∑ t ∈ (Finset.univ.erase i).erase j, weight (Function.update arm j y t)) =
        ∑ t ∈ (Finset.univ.erase i).erase j, weight (arm t) := by
    apply Finset.sum_congr rfl
    intro t ht
    have htj : t ≠ j := (Finset.mem_erase.mp ht).1
    rw [Function.update_of_ne htj]
  rw [hrest]

/-- Decomposition of the original sum at two distinct arms. -/
theorem sum_original_two {M : Type w} [AddCommMonoid M]
    (weight : α → M) (arm : ι → α) (i j : ι) (hij : i ≠ j) :
    weight (arm i) + (weight (arm j) +
      ∑ t ∈ (Finset.univ.erase i).erase j, weight (arm t)) =
        ∑ t, weight (arm t) := by
  rw [← sum_original weight arm i]
  have hjmem : j ∈ Finset.univ.erase i :=
    Finset.mem_erase_of_ne_of_mem (Ne.symm hij) (Finset.mem_univ j)
  rw [← Finset.add_sum_erase (Finset.univ.erase i) (fun t => weight (arm t)) hjmem]

/-- A simultaneous root/one-arm change is nonincreasing whenever its changed
summands are nonincreasing. -/
theorem total_setRootArm_le (c : Config ι α) (newRoot : Nat) (i : ι) (x : α)
    (weight : α → Nat)
    (h : newRoot + weight x ≤ c.root + weight (c.arm i)) :
    total newRoot weight (setRootArm c newRoot i x).arm ≤ total c.root weight c.arm := by
  unfold total
  change newRoot + (∑ j, weight (Function.update c.arm i x j)) ≤ _
  rw [sum_update]
  have old := sum_original weight c.arm i
  omega

/-- Strict version of `total_setRootArm_le`. -/
theorem total_setRootArm_lt (c : Config ι α) (newRoot : Nat) (i : ι) (x : α)
    (weight : α → Nat)
    (h : newRoot + weight x < c.root + weight (c.arm i)) :
    total newRoot weight (setRootArm c newRoot i x).arm < total c.root weight c.arm := by
  unfold total
  change newRoot + (∑ j, weight (Function.update c.arm i x j)) < _
  rw [sum_update]
  have old := sum_original weight c.arm i
  omega

theorem S_setRootArm_le (c : Config ι α) (newRoot : Nat) (i : ι) (x : α)
    (localS : α → Nat)
    (h : newRoot + localS x ≤ c.root + localS (c.arm i)) :
    S localS (setRootArm c newRoot i x) ≤ S localS c :=
  total_setRootArm_le c newRoot i x localS h

/-- Global strict `S` decrease for a forced root-to-midpoint move, once its
strict local inequality has been established. -/
theorem S_setRootArm_lt (c : Config ι α) (newRoot : Nat) (i : ι) (x : α)
    (localS : α → Nat)
    (h : newRoot + localS x < c.root + localS (c.arm i)) :
    S localS (setRootArm c newRoot i x) < S localS c :=
  total_setRootArm_lt c newRoot i x localS h

theorem H_setRootArm_le (c : Config ι α) (newRoot : Nat) (i : ι) (x : α)
    (localH : α → Nat)
    (h : newRoot + localH x ≤ c.root + localH (c.arm i)) :
    H localH (setRootArm c newRoot i x) ≤ H localH c :=
  total_setRootArm_le c newRoot i x localH h

/-- One-arm nonincrease, with no root change. -/
theorem total_setArm_le (c : Config ι α) (i : ι) (x : α) (weight : α → Nat)
    (h : weight x ≤ weight (c.arm i)) :
    total c.root weight (setArm c i x).arm ≤ total c.root weight c.arm := by
  apply total_setRootArm_le c c.root i x weight
  simpa [setRootArm, setArm] using Nat.add_le_add_left h c.root

/-- Strict one-arm decrease, with no root change. -/
theorem total_setArm_lt (c : Config ι α) (i : ι) (x : α) (weight : α → Nat)
    (h : weight x < weight (c.arm i)) :
    total c.root weight (setArm c i x).arm < total c.root weight c.arm := by
  apply total_setRootArm_lt c c.root i x weight
  simpa [setRootArm, setArm] using Nat.add_lt_add_left h c.root

/-- Two distinct arms can be updated by checking the two local inequalities
separately. Unaffected arms and the root need not be inspected. -/
theorem total_setTwoArms_le (c : Config ι α) (i j : ι) (x y : α)
    (weight : α → Nat) (hij : i ≠ j)
    (hi : weight x ≤ weight (c.arm i)) (hj : weight y ≤ weight (c.arm j)) :
    total c.root weight (setTwoArms c i j x y).arm ≤ total c.root weight c.arm := by
  let middle := setArm c i x
  calc
    total c.root weight (setTwoArms c i j x y).arm
        ≤ total c.root weight middle.arm := by
          apply total_setRootArm_le middle c.root j y weight
          have heval : middle.arm j = c.arm j := by
            dsimp [middle, setArm]
            exact Function.update_of_ne (Ne.symm hij) x c.arm
          rw [heval]
          exact Nat.add_le_add_left hj c.root
    _ ≤ total c.root weight c.arm := total_setArm_le c i x weight hi

/-- Strict two-arm decrease if the first changed arm strictly decreases and the
second does not increase. -/
theorem total_setTwoArms_lt (c : Config ι α) (i j : ι) (x y : α)
    (weight : α → Nat) (hij : i ≠ j)
    (hi : weight x < weight (c.arm i)) (hj : weight y ≤ weight (c.arm j)) :
    total c.root weight (setTwoArms c i j x y).arm < total c.root weight c.arm := by
  let middle := setArm c i x
  apply lt_of_le_of_lt ?_ (total_setArm_lt c i x weight hi)
  apply total_setRootArm_le middle c.root j y weight
  have heval : middle.arm j = c.arm j := by
    dsimp [middle, setArm]
    exact Function.update_of_ne (Ne.symm hij) x c.arm
  rw [heval]
  exact Nat.add_le_add_left hj c.root

/-- Global `S` nonincrease for a two-arm move. -/
theorem S_setTwoArms_le (c : Config ι α) (i j : ι) (x y : α)
    (localS : α → Nat) (hij : i ≠ j)
    (hi : localS x ≤ localS (c.arm i)) (hj : localS y ≤ localS (c.arm j)) :
    S localS (setTwoArms c i j x y) ≤ S localS c :=
  total_setTwoArms_le c i j x y localS hij hi hj

/-- Global `H` nonincrease for a two-arm move. -/
theorem H_setTwoArms_le (c : Config ι α) (i j : ι) (x y : α)
    (localH : α → Nat) (hij : i ≠ j)
    (hi : localH x ≤ localH (c.arm i)) (hj : localH y ≤ localH (c.arm j)) :
    H localH (setTwoArms c i j x y) ≤ H localH c :=
  total_setTwoArms_le c i j x y localH hij hi hj

/-- Simultaneous root-and-two-arm change, checked on the three changed global
summands together. This is the lifting form for `a_i-r-a_j`: its root changes
from one to zero, and one affected arm's local score is allowed to increase. -/
theorem total_setRootTwoArms_le_of_sum (c : Config ι α) (newRoot : Nat)
    (i j : ι) (x y : α) (weight : α → Nat) (hij : i ≠ j)
    (h : newRoot + weight x + weight y ≤
      c.root + weight (c.arm i) + weight (c.arm j)) :
    total newRoot weight (setRootTwoArms c newRoot i j x y).arm ≤
      total c.root weight c.arm := by
  unfold total
  change newRoot + (∑ t, weight (Function.update (Function.update c.arm i x) j y t)) ≤ _
  rw [sum_update_two weight c.arm i j x y hij]
  have old := sum_original_two weight c.arm i j hij
  omega

/-- Strict form of the simultaneous root-and-two-arm comparison. -/
theorem total_setRootTwoArms_lt_of_sum (c : Config ι α) (newRoot : Nat)
    (i j : ι) (x y : α) (weight : α → Nat) (hij : i ≠ j)
    (h : newRoot + weight x + weight y <
      c.root + weight (c.arm i) + weight (c.arm j)) :
    total newRoot weight (setRootTwoArms c newRoot i j x y).arm <
      total c.root weight c.arm := by
  unfold total
  change newRoot + (∑ t, weight (Function.update (Function.update c.arm i x) j y t)) < _
  rw [sum_update_two weight c.arm i j x y hij]
  have old := sum_original_two weight c.arm i j hij
  omega

theorem S_setRootTwoArms_le_of_sum (c : Config ι α) (newRoot : Nat)
    (i j : ι) (x y : α) (localS : α → Nat) (hij : i ≠ j)
    (h : newRoot + localS x + localS y ≤
      c.root + localS (c.arm i) + localS (c.arm j)) :
    S localS (setRootTwoArms c newRoot i j x y) ≤ S localS c :=
  total_setRootTwoArms_le_of_sum c newRoot i j x y localS hij h

theorem H_setRootTwoArms_le_of_sum (c : Config ι α) (newRoot : Nat)
    (i j : ι) (x y : α) (localH : α → Nat) (hij : i ≠ j)
    (h : newRoot + localH x + localH y ≤
      c.root + localH (c.arm i) + localH (c.arm j)) :
    H localH (setRootTwoArms c newRoot i j x y) ≤ H localH c :=
  total_setRootTwoArms_le_of_sum c newRoot i j x y localH hij h

/-- Combined local check for a root-fixed two-arm move. Unlike
`total_setTwoArms_le`, this permits one affected arm to increase when the other
arm decreases by at least as much. -/
theorem total_setTwoArms_le_of_sum (c : Config ι α) (i j : ι) (x y : α)
    (weight : α → Nat) (hij : i ≠ j)
    (h : weight x + weight y ≤ weight (c.arm i) + weight (c.arm j)) :
    total c.root weight (setTwoArms c i j x y).arm ≤ total c.root weight c.arm := by
  unfold total
  change c.root + (∑ t, weight (Function.update (Function.update c.arm i x) j y t)) ≤ _
  rw [sum_update_two weight c.arm i j x y hij]
  have old := sum_original_two weight c.arm i j hij
  omega

/-- Strict form of the combined two-arm local check. -/
theorem total_setTwoArms_lt_of_sum (c : Config ι α) (i j : ι) (x y : α)
    (weight : α → Nat) (hij : i ≠ j)
    (h : weight x + weight y < weight (c.arm i) + weight (c.arm j)) :
    total c.root weight (setTwoArms c i j x y).arm < total c.root weight c.arm := by
  unfold total
  change c.root + (∑ t, weight (Function.update (Function.update c.arm i x) j y t)) < _
  rw [sum_update_two weight c.arm i j x y hij]
  have old := sum_original_two weight c.arm i j hij
  omega

theorem S_setTwoArms_le_of_sum (c : Config ι α) (i j : ι) (x y : α)
    (localS : α → Nat) (hij : i ≠ j)
    (h : localS x + localS y ≤ localS (c.arm i) + localS (c.arm j)) :
    S localS (setTwoArms c i j x y) ≤ S localS c :=
  total_setTwoArms_le_of_sum c i j x y localS hij h

theorem H_setTwoArms_le_of_sum (c : Config ι α) (i j : ι) (x y : α)
    (localH : α → Nat) (hij : i ≠ j)
    (h : localH x + localH y ≤ localH (c.arm i) + localH (c.arm j)) :
    H localH (setTwoArms c i j x y) ≤ H localH c :=
  total_setTwoArms_le_of_sum c i j x y localH hij h

/-- Parity after a one-arm update. Only equality modulo two is needed locally. -/
theorem trunkParityNat_setArm (c : Config ι α) (i : ι) (x : α)
    (localTrunk : α → Nat)
    (h : localTrunk x % 2 = localTrunk (c.arm i) % 2) :
    trunkParityNat localTrunk (setArm c i x) = trunkParityNat localTrunk c := by
  unfold trunkParityNat trunkSum
  change (∑ j, localTrunk (Function.update c.arm i x j)) % 2 = _
  rw [sum_update]
  have old := sum_original localTrunk c.arm i
  let rest := ∑ j ∈ Finset.univ.erase i, localTrunk (c.arm j)
  change (localTrunk x + rest) % 2 = (∑ j, localTrunk (c.arm j)) % 2
  rw [← old]
  omega

/-- ZMod-2 version of one-arm parity preservation. -/
theorem trunkParity_setArm (c : Config ι α) (i : ι) (x : α)
    (localTrunk : α → Nat)
    (h : (localTrunk x : ZMod 2) = (localTrunk (c.arm i) : ZMod 2)) :
    trunkParity localTrunk (setArm c i x) = trunkParity localTrunk c := by
  unfold trunkParity trunkSum
  push_cast
  change (∑ j, (localTrunk (Function.update c.arm i x j) : ZMod 2)) = _
  rw [sum_update (fun a => (localTrunk a : ZMod 2)) c.arm i x]
  have old := congrArg (fun n : Nat => (n : ZMod 2)) (sum_original localTrunk c.arm i)
  push_cast at old
  rw [h]
  exact old

/-- Two-arm parity preservation in Nat-remainder form. -/
theorem trunkParityNat_setTwoArms (c : Config ι α) (i j : ι) (x y : α)
    (localTrunk : α → Nat) (hij : i ≠ j)
    (hi : localTrunk x % 2 = localTrunk (c.arm i) % 2)
    (hj : localTrunk y % 2 = localTrunk (c.arm j) % 2) :
    trunkParityNat localTrunk (setTwoArms c i j x y) = trunkParityNat localTrunk c := by
  let middle := setArm c i x
  have heval : middle.arm j = c.arm j := by
    dsimp [middle, setArm]
    exact Function.update_of_ne (Ne.symm hij) x c.arm
  calc
    trunkParityNat localTrunk (setTwoArms c i j x y) =
        trunkParityNat localTrunk middle := by
      apply trunkParityNat_setArm middle j y localTrunk
      rw [heval]
      exact hj
    _ = trunkParityNat localTrunk c := trunkParityNat_setArm c i x localTrunk hi

/-- Two-arm parity preservation in `ZMod 2` form. -/
theorem trunkParity_setTwoArms (c : Config ι α) (i j : ι) (x y : α)
    (localTrunk : α → Nat) (hij : i ≠ j)
    (hi : (localTrunk x : ZMod 2) = (localTrunk (c.arm i) : ZMod 2))
    (hj : (localTrunk y : ZMod 2) = (localTrunk (c.arm j) : ZMod 2)) :
    trunkParity localTrunk (setTwoArms c i j x y) = trunkParity localTrunk c := by
  let middle := setArm c i x
  have heval : middle.arm j = c.arm j := by
    dsimp [middle, setArm]
    exact Function.update_of_ne (Ne.symm hij) x c.arm
  calc
    trunkParity localTrunk (setTwoArms c i j x y) = trunkParity localTrunk middle := by
      apply trunkParity_setArm middle j y localTrunk
      rw [heval]
      exact hj
    _ = trunkParity localTrunk c := trunkParity_setArm c i x localTrunk hi

/-- Combined two-arm parity check. The two individual parities may change; for
example, the source and destination trunks of `a_i-r-a_j` both flip. -/
theorem trunkParityNat_setTwoArms_of_sum (c : Config ι α) (i j : ι) (x y : α)
    (localTrunk : α → Nat) (hij : i ≠ j)
    (h : (localTrunk x + localTrunk y) % 2 =
      (localTrunk (c.arm i) + localTrunk (c.arm j)) % 2) :
    trunkParityNat localTrunk (setTwoArms c i j x y) = trunkParityNat localTrunk c := by
  unfold trunkParityNat trunkSum
  change (∑ t, localTrunk (Function.update (Function.update c.arm i x) j y t)) % 2 = _
  rw [sum_update_two localTrunk c.arm i j x y hij]
  have old := sum_original_two localTrunk c.arm i j hij
  omega

/-- `ZMod 2` form of the combined two-arm parity check. -/
theorem trunkParity_setTwoArms_of_sum (c : Config ι α) (i j : ι) (x y : α)
    (localTrunk : α → Nat) (hij : i ≠ j)
    (h : (localTrunk x : ZMod 2) + (localTrunk y : ZMod 2) =
      (localTrunk (c.arm i) : ZMod 2) + (localTrunk (c.arm j) : ZMod 2)) :
    trunkParity localTrunk (setTwoArms c i j x y) = trunkParity localTrunk c := by
  unfold trunkParity trunkSum
  push_cast
  change (∑ t, (localTrunk (Function.update (Function.update c.arm i x) j y t) : ZMod 2)) = _
  rw [sum_update_two (fun a => (localTrunk a : ZMod 2)) c.arm i j x y hij]
  have old := sum_original_two (fun a => (localTrunk a : ZMod 2)) c.arm i j hij
  rw [← add_assoc, h]
  simpa [add_assoc] using old

/-- Simultaneous root and two-arm updates have the same combined parity check;
the root does not occur in this invariant. -/
theorem trunkParityNat_setRootTwoArms_of_sum (c : Config ι α) (newRoot : Nat)
    (i j : ι) (x y : α) (localTrunk : α → Nat) (hij : i ≠ j)
    (h : (localTrunk x + localTrunk y) % 2 =
      (localTrunk (c.arm i) + localTrunk (c.arm j)) % 2) :
    trunkParityNat localTrunk (setRootTwoArms c newRoot i j x y) =
      trunkParityNat localTrunk c :=
  trunkParityNat_setTwoArms_of_sum c i j x y localTrunk hij h

/-- `ZMod 2` form of parity preservation for a root-and-two-arm update. -/
theorem trunkParity_setRootTwoArms_of_sum (c : Config ι α) (newRoot : Nat)
    (i j : ι) (x y : α) (localTrunk : α → Nat) (hij : i ≠ j)
    (h : (localTrunk x : ZMod 2) + (localTrunk y : ZMod 2) =
      (localTrunk (c.arm i) : ZMod 2) + (localTrunk (c.arm j) : ZMod 2)) :
    trunkParity localTrunk (setRootTwoArms c newRoot i j x y) =
      trunkParity localTrunk c :=
  trunkParity_setTwoArms_of_sum c i j x y localTrunk hij h

/-- Root changes do not enter the trunk-and-midpoint parity invariant. -/
theorem trunkParityNat_setRootArm (c : Config ι α) (newRoot : Nat) (i : ι) (x : α)
    (localTrunk : α → Nat)
    (h : localTrunk x % 2 = localTrunk (c.arm i) % 2) :
    trunkParityNat localTrunk (setRootArm c newRoot i x) = trunkParityNat localTrunk c :=
  trunkParityNat_setArm c i x localTrunk h

/-- `ZMod 2` version of parity preservation for a root-and-arm update. -/
theorem trunkParity_setRootArm (c : Config ι α) (newRoot : Nat) (i : ι) (x : α)
    (localTrunk : α → Nat)
    (h : (localTrunk x : ZMod 2) = (localTrunk (c.arm i) : ZMod 2)) :
    trunkParity localTrunk (setRootArm c newRoot i x) = trunkParity localTrunk c :=
  trunkParity_setArm c i x localTrunk h

/-- Global strict decrease for the root-to-midpoint (`r-a-b`) shape. The local
hypothesis is exactly the strict changed-summand inequality after using
`newRoot = 0` and `c.root = 1`; all unaffected arm summands cancel. -/
theorem forced_rab_S_lt (c : Config ι α) (i : ι) (x : α) (localS : α → Nat)
    (hr : c.root = 1) (hlocal : localS x < 1 + localS (c.arm i)) :
    S localS (setRootArm c 0 i x) < S localS c := by
  apply S_setRootArm_lt c 0 i x localS
  omega

end Config

/-- The two score inequalities, separately from parity. This is useful for the
full move relation because the requested parity statement has an exception for
same-arm `leaf-b-leaf`. -/
structure ScoreInvariant {β : Type u}
    (scoreS scoreH : β → Nat) (step : β → β → Prop) : Prop where
  s_noninc : ∀ {a b}, step a b → scoreS b ≤ scoreS a
  h_noninc : ∀ {a b}, step a b → scoreH b ≤ scoreH a

/-- Both score inequalities extend to every finite sequence of moves. -/
theorem ScoreInvariant.reflTransGen {β : Type u}
    {scoreS scoreH : β → Nat} {step : β → β → Prop}
    (law : ScoreInvariant scoreS scoreH step) {a b : β}
    (hab : Relation.ReflTransGen step a b) :
    scoreS b ≤ scoreS a ∧ scoreH b ≤ scoreH a := by
  induction hab with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | tail hab hstep ih =>
      exact ⟨(law.s_noninc hstep).trans ih.1, (law.h_noninc hstep).trans ih.2⟩

/-- A legal-step relation has the three invariants if every individual step
has them. `P` may be either the Nat remainder or the ZMod-2 parity function. -/
structure StepInvariant {β : Type u} {γ : Type v}
    (scoreS scoreH : β → Nat) (P : β → γ) (step : β → β → Prop) : Prop where
  s_noninc : ∀ {a b}, step a b → scoreS b ≤ scoreS a
  h_noninc : ∀ {a b}, step a b → scoreH b ≤ scoreH a
  parity : ∀ {a b}, step a b → P b = P a

/-- Forget the parity field, retaining the unconditional score principle. -/
theorem StepInvariant.toScoreInvariant {β : Type u} {γ : Type v}
    {scoreS scoreH : β → Nat} {P : β → γ} {step : β → β → Prop}
    (law : StepInvariant scoreS scoreH P step) : ScoreInvariant scoreS scoreH step where
  s_noninc := law.s_noninc
  h_noninc := law.h_noninc

/-- The three local invariants extend to every finite sequence of legal moves.
The relation `ReflTransGen` also includes the empty sequence. -/
theorem StepInvariant.reflTransGen {β : Type u} {γ : Type v}
    {scoreS scoreH : β → Nat} {P : β → γ} {step : β → β → Prop}
    (law : StepInvariant scoreS scoreH P step) {a b : β}
    (hab : Relation.ReflTransGen step a b) :
    scoreS b ≤ scoreS a ∧ scoreH b ≤ scoreH a ∧ P b = P a := by
  induction hab with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩
  | tail hab hstep ih =>
      exact ⟨(law.s_noninc hstep).trans ih.1,
        (law.h_noninc hstep).trans ih.2.1,
        (law.parity hstep).trans ih.2.2⟩

namespace Config

variable [Fintype ι] [DecidableEq ι]

/-- Specialization of `StepInvariant` to the global banana-tree quantities. -/
abbrev Invariant (localS localH localTrunk : α → Nat)
    (step : Config ι α → Config ι α → Prop) : Prop :=
  StepInvariant (S localS) (H localH) (trunkParity localTrunk) step

/- Finite-sequence form with the banana-tree measures exposed. -/
omit [DecidableEq ι] in
theorem invariants_of_sequence (localS localH localTrunk : α → Nat)
    {step : Config ι α → Config ι α → Prop} (law : Invariant localS localH localTrunk step)
    {c d : Config ι α} (hcd : Relation.ReflTransGen step c d) :
    S localS d ≤ S localS c ∧ H localH d ≤ H localH c ∧
      trunkParity localTrunk d = trunkParity localTrunk c :=
  law.reflTransGen hcd

end Config

end BananaTree

#print axioms BananaTree.Config.S_setRootArm_lt
#print axioms BananaTree.Config.S_setRootTwoArms_le_of_sum
#print axioms BananaTree.Config.H_setRootTwoArms_le_of_sum
#print axioms BananaTree.Config.trunkParityNat_setRootTwoArms_of_sum
#print axioms BananaTree.Config.trunkParity_setRootTwoArms_of_sum
#print axioms BananaTree.Config.forced_rab_S_lt
#print axioms BananaTree.StepInvariant.reflTransGen
#print axioms BananaTree.ScoreInvariant.reflTransGen
