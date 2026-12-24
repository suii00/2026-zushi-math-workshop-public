import Mathlib

namespace PassNim.Counting

def appendBlocks (radix stride seed : Nat) : List Bool → Nat
  | [] => seed
  | b :: bs => appendBlocks radix stride (radix * seed + if b then stride else 0) bs

theorem scale_blocks (radix stride seed : Nat) (bs : List Bool) :
    appendBlocks radix stride (stride*seed) bs = stride * appendBlocks radix 1 seed bs := by
  induction bs generalizing seed with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [appendBlocks, Bool.false_eq_true, reduceIte, add_zero]
    · rw [mul_left_comm radix stride seed, ih]
    · rw [show radix * (stride * seed) + stride = stride * (radix * seed + 1) by ring, ih]

theorem blocks_mod (radix m seed : Nat) (bs : List Bool)
    (h : radix % m = 1) :
    appendBlocks radix 1 seed bs % m = (seed + bs.count true) % m := by
  induction bs generalizing seed with
  | nil => simp [appendBlocks]
  | cons b bs ih =>
    cases b
    · simp only [appendBlocks, Bool.false_eq_true, reduceIte, add_zero, ih, List.count_cons,
        beq_false_of_ne Bool.false_ne_true]
      simp [Nat.add_mod, Nat.mul_mod, h]
    · simp only [appendBlocks, reduceIte, ih, List.count_cons]
      simp [Nat.add_mod, Nat.mul_mod, h, Nat.add_comm, Nat.add_left_comm]

theorem seed_le_blocks {radix : Nat} (hr : 0 < radix) (seed : Nat) (bs : List Bool) :
    seed ≤ appendBlocks radix 1 seed bs := by
  induction bs generalizing seed with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    apply Nat.le_trans _ (ih _)
    have h := Nat.mul_le_mul_right seed hr
    simp only [Nat.one_mul] at h
    exact Nat.le_trans h (Nat.le_add_right _ _)

/-- This translation directly appends width-four binary blocks of value 0 or 4. -/
def high15 (inputs : List Bool) := appendBlocks 16 4 200 inputs

theorem projection15 (P : Nat → Nat → Nat → Prop)
    (fixed : ∀ y, 50 ≤ y → (P 27 (128*y+5) (128*y+18) ↔ y%15=5)) (inputs : List Bool) :
    P 27 (32*high15 inputs+5) (32*high15 inputs+18) ↔ inputs.count true % 15 = 0 := by
  let y := appendBlocks 16 1 50 inputs
  have hy : 50 ≤ y := seed_le_blocks (by decide : 0<16) 50 inputs
  have hz : high15 inputs = 4*y := scale_blocks 16 4 50 inputs
  rw [hz, show 32*(4*y)=128*y by omega, fixed y hy]
  have h := blocks_mod 16 15 50 inputs (by decide)
  change y % 15 = _ at h
  omega

def high5 (inputs : List Bool) := appendBlocks 16 2 10 inputs

theorem projection5 (P : Nat → Nat → Nat → Prop)
    (fixed : ∀ y, 5 ≤ y → (P 10 (32*y) (32*y+5) ↔ y%5=0)) (inputs : List Bool) :
    P 10 (16*high5 inputs) (16*high5 inputs+5) ↔ inputs.count true % 5 = 0 := by
  let y := appendBlocks 16 1 5 inputs
  have hy : 5 ≤ y := seed_le_blocks (by decide : 0<16) 5 inputs
  have hz : high5 inputs = 2*y := scale_blocks 16 2 5 inputs
  rw [hz, show 16*(2*y)=32*y by omega, fixed y hy]
  have h := blocks_mod 16 5 5 inputs (by decide)
  change y % 5 = _ at h
  omega

def high225 (inputs : List Bool) := appendBlocks (2^60) 16 7296 inputs

theorem projection225 (P : Nat → Nat → Nat → Prop)
    (fixed : ∀ y, 456 ≤ y → (P 37 (1024*y+11) (1024*y+29) ↔ y%225=6)) (inputs : List Bool) :
    P 37 (64*high225 inputs+11) (64*high225 inputs+29) ↔ inputs.count true % 225 = 0 := by
  let y := appendBlocks (2^60) 1 456 inputs
  have hy : 456 ≤ y := seed_le_blocks (by decide : 0<2^60) 456 inputs
  have hz : high225 inputs = 16*y := scale_blocks (2^60) 16 456 inputs
  rw [hz, show 64*(16*y)=1024*y by omega, fixed y hy]
  have h := blocks_mod (2^60) 225 456 inputs (by decide)
  change y % 225 = _ at h
  omega

#print axioms projection5
#print axioms projection15
#print axioms projection225

end PassNim.Counting
