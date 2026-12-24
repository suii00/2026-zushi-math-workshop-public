import ChunkedProfile
import Four10Check

namespace PassNim.Large
open PassNim

private theorem fold_bit (f : Nat → Nat) (xs : List Nat) (seed bit : Nat) :
    (xs.foldr (fun i rest => f i ||| rest) seed).testBit bit = true ↔
      (∃ i ∈ xs, (f i).testBit bit = true) ∨ seed.testBit bit = true := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (hi | ⟨j, hm, hb⟩ | hs)
      · exact Or.inl ⟨i, Or.inl rfl, hi⟩
      · exact Or.inl ⟨j, Or.inr hm, hb⟩
      · exact Or.inr hs
    · rintro (⟨j, he | hm, hb⟩ | hs)
      · exact Or.inl (he ▸ hb)
      · exact Or.inr (Or.inl ⟨j, hm, hb⟩)
      · exact Or.inr (Or.inr hs)

private theorem nested_iff_fold_bit (f : Nat → Nat → Nat) (xs ys : List Nat) (bit : Nat) :
    (xs.foldr (fun i rest => ys.foldr (fun j rest => f i j ||| rest) rest) 0).testBit bit = true ↔
      (∃ i ∈ xs, ∃ j ∈ ys, (f i j).testBit bit = true) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.foldr_cons, fold_bit, ih, List.mem_cons]
    constructor
    · rintro (⟨j, hm, hb⟩ | ⟨k, hk, j, hm, hb⟩)
      · exact ⟨i, Or.inl rfl, j, hm, hb⟩
      · exact ⟨k, Or.inr hk, j, hm, hb⟩
    · rintro ⟨k, he | hk, j, hm, hb⟩
      · subst k
        exact Or.inl ⟨j, hm, hb⟩
      · exact Or.inr ⟨k, hk, j, hm, hb⟩

private theorem combine_suffix (f : Nat → Nat → Nat) :
    (List.range 16).foldr (fun i rest =>
      (List.range 16).foldr (fun j rest => f i j ||| rest) rest) 0 =
    (List.range 256).foldr (fun k rest => f (k/16) (k%16) ||| rest) 0 := by
  apply Nat.eq_of_testBit_eq
  intro bit
  apply Bool.eq_iff_iff.2
  rw [nested_iff_fold_bit, fold_bit]
  simp only [List.mem_range, Nat.zero_testBit, Bool.false_eq_true, or_false]
  constructor
  · rintro ⟨i, hi, j, hj, hb⟩
    refine ⟨16*i+j, by omega, ?_⟩
    rw [show (16*i+j)/16 = i by omega, show (16*i+j)%16 = j by omega]
    exact hb
  · rintro ⟨k, hk, hb⟩
    exact ⟨k/16, by omega, k%16, by omega, hb⟩

private def quadChunkBit (arm : TableArm) (h : Heaps) (i j v : Nat) :=
  if v/16 = h.c then 2^quadIndex (fromTable arm ⟨i, j, v%16⟩) else 0

/-- Fetch one packed window for each row of the 16×16 suffix block. -/
def chunkedQuadProfile (q : Nat) : Nat :=
  let h := head10 q
  let arm := tableArm h
  let h' := toTable arm h
  (List.range 16).foldr (fun i rest =>
    forceNat (field 208 (packedTrue (h'.a*16+i)) h'.b) fun pack =>
    (List.range 16).foldr (fun j rest =>
      (forceNat (field 13 pack j) fun v => quadChunkBit arm h' i j v) ||| rest) rest) 0

theorem chunkedQuadProfile_eq (q : Nat) :
    chunkedQuadProfile q = quadProfile projectedData q := by
  let h := head10 q
  let arm := tableArm h
  let h' := toTable arm h
  change (List.range 16).foldr (fun i rest =>
    forceNat (field 208 (packedTrue (h'.a*16+i)) h'.b) fun pack =>
    (List.range 16).foldr (fun j rest =>
      (forceNat (field 13 pack j) fun v => quadChunkBit arm h' i j v) ||| rest) rest) 0 =
    (List.range 256).foldr (fun k rest =>
      (forceNat (projectedData.value true (h'.a*16+k/16) (h'.b*16+k%16)) fun v =>
        quadChunkBit arm h' (k/16) (k%16) v) ||| rest) 0
  simp only [forceNat_eq]
  rw [← combine_suffix (fun i j => quadChunkBit arm h' i j
    (projectedData.value true (h'.a*16+i) (h'.b*16+j)))]
  apply Nat.eq_of_testBit_eq
  intro b
  apply Bool.eq_iff_iff.2
  simp only [nested_iff_fold_bit]
  have e : ∀ i j, j ∈ List.range 16 →
      field 13 (field 208 (packedTrue (h'.a*16+i)) h'.b) j =
        projectedData.value true (h'.a*16+i) (h'.b*16+j) := by
    intro i j hj
    rw [List.mem_range] at hj
    rw [show 208 = 13*16 by decide, packed_field _ _ _ _ hj, packedTrue_spec, Nat.mul_comm 16 h'.b]
  constructor
  · rintro ⟨i, hi, j, hj, hb⟩
    exact ⟨i, hi, j, hj, e i j hj ▸ hb⟩
  · rintro ⟨i, hi, j, hj, hb⟩
    exact ⟨i, hi, j, hj, (e i j hj).symm ▸ hb⟩

def fasterFour10Check (base : Nat → Nat) (baseCount : Nat)
    (three : Three10Family) (threeCount : Nat) (used : Nat → Bool)
    (w : Four10Family) (groups total i : Nat) : Bool :=
  forceNat (w.group i) fun g =>
  forceNat (w.parentIndex g) fun p =>
  forceNat (w.code i) fun q =>
  forceNat (parentOwner three baseCount p) fun k =>
  g < groups && p < baseCount+threeCount && quadFits q &&
    (chunkedShort10Key q == short10Rank (base k)) &&
    (if p < baseCount then !used p
      else archiveRank512 (chunkedProfile (head10 q) 3) == three.value (p-baseCount)) &&
    (chunkedQuadProfile q == w.value i) &&
    (i+1 >= total || p * 2^4096 + w.value i < w.rank (i+1))

theorem fasterFour10Check_eq (base : Nat → Nat) (baseCount : Nat)
    (three : Three10Family) (threeCount : Nat) (used : Nat → Bool)
    (w : Four10Family) (groups total : Nat) :
    fasterFour10Check base baseCount three threeCount used w groups total =
      four10Check projectedData base baseCount three threeCount used w groups total := by
  funext i
  simp only [fasterFour10Check, four10Check, forceNat_eq, chunkedShort10Key_eq, chunkedProfile_eq,
    chunkedQuadProfile_eq]

end PassNim.Large
