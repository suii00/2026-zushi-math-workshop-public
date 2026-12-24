import GaleLowerBound
import PrefixMask

namespace Gale.Encoding

/-- Bit columns run from least significant to most significant. The four
coordinates within each column stay in the same order as in the C++ table. -/
def encode (width : Nat) (x : Pos) : Word :=
  match width with
  | 0 => []
  | n+1 =>
    ⟨x.a % 2 == 1, x.b % 2 == 1, x.c % 2 == 1, x.d % 2 == 1⟩ ::
      encode n ⟨x.a / 2, x.b / 2, x.c / 2, x.d / 2⟩

def Fits (width : Nat) (x : Pos) : Prop :=
  x.a < 2^width ∧ x.b < 2^width ∧ x.c < 2^width ∧ x.d < 2^width

def Strict (x : Pos) : Prop := 0 < x.a ∧ x.a < x.b ∧ x.b < x.c ∧ x.c < x.d

@[simp] theorem encode_length (w : Nat) (x : Pos) : (encode w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [encode, ih]

private theorem halves_fit {w : Nat} {x : Pos} (h : Fits (w+1) x) :
    Fits w ⟨x.a/2,x.b/2,x.c/2,x.d/2⟩ := by
  simp only [Fits, Nat.pow_succ] at h ⊢
  omega

private theorem reconstruct_bit (n : Nat) : (if n % 2 = 1 then 1 else 0) + 2*(n/2) = n := by
  split <;> omega

theorem decode_encode {w : Nat} {x : Pos} (hx : Fits w x) : decode (encode w x) = x := by
  induction w generalizing x with
  | zero =>
    obtain ⟨a,b,c,d⟩ := x
    simp only [Fits, Nat.pow_zero] at hx
    obtain ⟨rfl,rfl,rfl,rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by omega
    rfl
  | succ w ih =>
    simp only [encode, decode, ih (halves_fit hx), columnValue]
    cases x
    congr 1 <;> simpa [Bool.cond_eq_ite] using reconstruct_bit _

/-- Local integer keys concatenate four base-2^w digits from a to d, with d
the least significant digit of the key. -/
def unpack (w i : Nat) : Pos :=
  let r := 2^w
  ⟨i/r/r/r, i/r/r % r, i/r % r, i % r⟩

def pack (w : Nat) (x : Pos) : Nat :=
  let r := 2^w
  x.d + r * (x.c + r * (x.b + r*x.a))

private theorem key_space (w : Nat) : 16^w = (2^w)^4 := by
  calc
    16^w = (2^4)^w := rfl
    _ = 2^(4*w) := (Nat.pow_mul ..).symm
    _ = 2^(w*4) := by rw [Nat.mul_comm]
    _ = (2^w)^4 := Nat.pow_mul ..

theorem unpack_fits {w i : Nat} (h : i < 16^w) : Fits w (unpack w i) := by
  let r := 2^w
  have hp : 0 < r := Nat.pow_pos (by decide)
  change i/r/r/r < r ∧ i/r/r % r < r ∧ i/r % r < r ∧ i % r < r
  refine ⟨?_, Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩
  rw [Nat.div_lt_iff_lt_mul hp, Nat.div_lt_iff_lt_mul hp, Nat.div_lt_iff_lt_mul hp]
  simpa only [key_space, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, r] using h

theorem pack_unpack (w i : Nat) : pack w (unpack w i) = i := by
  simp only [pack, unpack, Nat.mod_add_div]

def prefixWord (p : Nat × Nat) : Word := encode p.1 (unpack p.1 p.2)

theorem prefix_injective {p q : Nat × Nat} (hp : p.2 < 16^p.1) (hq : q.2 < 16^q.1)
    (he : prefixWord p = prefixWord q) : p = q := by
  obtain ⟨w,i⟩ := p
  obtain ⟨v,j⟩ := q
  have widthEq := congrArg List.length he
  simp only [prefixWord, encode_length] at widthEq
  subst v
  have heapsEq := congrArg decode he
  simp only [prefixWord, decode_encode (unpack_fits hp), decode_encode (unpack_fits hq)] at heapsEq
  have ids := congrArg (pack w) heapsEq
  simp only [pack_unpack] at ids
  exact Prod.ext rfl ids

private theorem old_in_range {n : Nat} {p : Nat × Nat} (h : p ∈ GaleWitness.oldPrefixes n) :
    p.2 < 16^p.1 := by
  induction n with
  | zero => simp [GaleWitness.oldPrefixes] at h
  | succ n ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      exact List.mem_range.mp hi
    · exact ih h

private theorem candidate_in_range {words : List Nat} (hw : words.length ≤ 4096)
    {p : Nat × Nat} (h : p ∈ GaleWitness.candidatePrefixes words) : p.2 < 16^p.1 := by
  rcases List.mem_append.mp h with old | new
  · exact old_in_range old
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp new
    have := (GaleWitness.selected_bounds hi).2
    change i < 16777216
    omega

theorem candidate_words_nodup (words : List Nat) (hw : words.length ≤ 4096) :
    ((GaleWitness.candidatePrefixes words).map prefixWord).Nodup := by
  apply List.pairwise_map.mpr
  exact (GaleWitness.candidates_nodup words).imp_of_mem fun hp hq hne =>
    fun he => hne (prefix_injective (candidate_in_range hw hp) (candidate_in_range hw hq) he)

private theorem top_append {s : Word} (p : Word) (hs : s ≠ []) :
    topNonzero (p ++ s) = topNonzero s := by
  cases s with
  | nil => contradiction
  | cons c cs => simp [topNonzero, List.getLast?_append, List.getLast?_cons]

/-- A width-(h+1) suffix with last heap in [2^h,2^(h+1)) has a nonzero top column. -/
theorem top_encode {h : Nat} {x : Pos} (fit : Fits (h+1) x) (top : 2^h ≤ x.d) :
    topNonzero (encode (h+1) x) = true := by
  induction h generalizing x with
  | zero =>
    have d := fit.2.2.2
    have hd : x.d = 1 := by simp at top d; omega
    simp [encode, topNonzero, hd]
  | succ h ih =>
    let half : Pos := ⟨x.a/2, x.b/2, x.c/2, x.d/2⟩
    have high : 2^h ≤ half.d := by
      change 2^h ≤ x.d / 2
      simp only [Nat.pow_succ] at top
      omega
    have smaller := ih (halves_fit fit) high
    have ne : encode (h+1) half ≠ [] := by
      intro he
      have hn := congrArg List.length he
      simp at hn
    change topNonzero ([_] ++ encode (h+1) half) = true
    exact (top_append _ ne).trans smaller

private theorem shifted_lt {lo lo' hi hi' r : Nat} (low : lo < r) (hh : hi < hi') :
    lo + r*hi < lo' + r*hi' := by
  have bound := Nat.mul_le_mul_left r (show hi+1 ≤ hi' by omega)
  rw [Nat.mul_succ] at bound
  omega

/-- With the suffix length chosen by its true highest bit, every C++ completion
is canonical, strictly increasing, and inside the given box. -/
theorem completion_normal {w h : Nat} {low high : Pos} (lf : Fits w low)
    (hf : Fits (h+1) high) (hs : Strict high) (ht : 2^h ≤ high.d)
    (budget : w+(h+1) ≤ 10) :
    let whole := encode w low ++ encode (h+1) high
    NormalWord whole ∧ Strict (decode whole) ∧ InBox 1023 (decode whole) := by
  intro whole
  have decoded : decode whole =
      ⟨low.a + 2^w*high.a, low.b + 2^w*high.b, low.c + 2^w*high.c, low.d + 2^w*high.d⟩ := by
    simp [whole, decode_append, decode_encode lf, decode_encode hf]
  obtain ⟨ha,hab,hbc,hcd⟩ := hs
  have positive : 0 < low.a + 2^w*high.a :=
    Nat.add_pos_right _ (Nat.mul_pos (Nat.pow_pos (by decide)) ha)
  have ab := shifted_lt (lo' := low.b) lf.1 hab
  have bc := shifted_lt (lo' := low.c) lf.2.1 hbc
  have cd := shifted_lt (lo' := low.d) lf.2.2.1 hcd
  have upper := Nat.mul_le_mul_left (2^w) hf.2.2.2
  rw [Nat.mul_succ] at upper
  have bound : 2^w * 2^(h+1) ≤ 1024 := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) budget
  have dlo := lf.2.2.2
  have sn : encode (h+1) high ≠ [] := by
    intro he
    have hn := congrArg List.length he
    simp at hn
  refine ⟨⟨by simp [whole, sn], ?_, (top_append _ sn).trans (top_encode hf ht)⟩, ?_, ?_⟩
  · rw [decoded]
    exact ⟨positive, Nat.le_of_lt ab, Nat.le_of_lt bc, Nat.le_of_lt cd⟩
  · rw [decoded]
    exact ⟨positive, ab, bc, cd⟩
  · rw [decoded]
    unfold InBox
    dsimp
    omega

theorem candidate_completion {words : List Nat} (hw : words.length ≤ 4096)
    {p : Nat × Nat} (member : p ∈ GaleWitness.candidatePrefixes words)
    {h : Nat} {high : Pos} (hf : Fits (h+1) high) (hs : Strict high)
    (ht : 2^h ≤ high.d) (budget : p.1+(h+1) ≤ 10) :
    let whole := prefixWord p ++ encode (h+1) high
    NormalWord whole ∧ Strict (decode whole) ∧ InBox 1023 (decode whole) :=
  completion_normal (unpack_fits (candidate_in_range hw member)) hf hs ht budget

#print axioms decode_encode
#print axioms candidate_words_nodup
#print axioms completion_normal
end Gale.Encoding
