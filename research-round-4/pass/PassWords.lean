import PassCertificate

namespace PassNim

structure Heaps where
  a : Nat
  b : Nat
  c : Nat
deriving DecidableEq, Repr

structure Column where
  a : Bool
  b : Bool
  c : Bool
deriving DecidableEq

def shift (x : Heaps) (d : Column) : Heaps :=
  ⟨2*x.a+d.a.toNat, 2*x.b+d.b.toNat, 2*x.c+d.c.toNat⟩

def encode : Nat → Heaps → List Column
  | 0, _ => []
  | w+1, h => encode w ⟨h.a/2,h.b/2,h.c/2⟩ ++
      [⟨h.a%2 == 1,h.b%2 == 1,h.c%2 == 1⟩]

def fits (w : Nat) (x : Heaps) := x.a < 2^w ∧ x.b < 2^w ∧ x.c < 2^w

def combine (x : Heaps) (w : Nat) (y : Heaps) : Heaps :=
  ⟨x.a*2^w+y.a,x.b*2^w+y.b,x.c*2^w+y.c⟩

theorem read_encode (w : Nat) (low before : Heaps) (h : fits w low) :
    (encode w low).foldl shift before = combine before w low := by
  induction w generalizing before low with
  | zero =>
    rcases low with ⟨a,b,c⟩
    simp [fits] at h
    simp [encode, combine, h]
  | succ w ih =>
    have fitsHalf : fits w ⟨low.a/2,low.b/2,low.c/2⟩ := by
      simp [fits,Nat.pow_succ] at h ⊢
      omega
    simp only [encode, List.foldl_append, List.foldl_cons, List.foldl_nil, ih _ _ fitsHalf]
    cases before with | mk A B C =>
     cases low with | mk a b c =>
      simp only [shift, combine, Heaps.mk.injEq, Nat.pow_succ, ← Nat.mul_assoc]
      have dbl (x : Nat) : 2*(x/2) + (x%2 == 1).toNat = x := by
        by_cases he : x%2=1 <;> simp_all [Bool.toNat] <;> omega
      constructor
      · have := dbl a; omega
      constructor
      · have := dbl b; omega
      · have := dbl c; omega

abbrev Word := List Column
def decode (word : Word) := word.foldl shift ⟨0,0,0⟩

structure Machine where
  State : Type
  start : State
  step : State → Column → State
  accept : State → Prop

def Machine.run (m : Machine) (w : Word) := w.foldl m.step m.start

/-- Words are read MSB first and extra zero columns are permitted. -/
def Correct (m : Machine) :=
  ∀ w : Word, w ≠ [] → (m.accept (m.run w) ↔
    Losing true (decode w).a (decode w).b (decode w).c)

def unpackPrefix (code : Nat) : Heaps :=
  ⟨code / 16384, (code/128)%128, code%128⟩

def suffixWidth (i : Nat) : Nat := if i=0 then 0 else if i<9 then 1 else 2

def suffix (i : Nat) : Heaps :=
  let w := 2 ^ suffixWidth i
  let v := if i=0 then 0 else if i<9 then i-1 else i-9
  ⟨(v/(w*w))%w,(v/w)%w,v%w⟩

def completed (code i : Nat) : Heaps := combine (unpackPrefix code) (suffixWidth i) (suffix i)

def answer (t : Certificate) (code i : Nat) : Bool :=
  let h := completed code i
  t.value true h.a h.b == h.c

def bits (test : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * bits test n + (test n).toNat

theorem bits_congr (f g : Nat → Bool) (n : Nat) (same : ∀ i<n, f i=g i) :
    bits f n = bits g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bits, ih (by intro i hi; exact same i (by omega)), same n (by omega)]

def signature (t : Certificate) (code : Nat) := bits (answer t code) 73

def prefixBound (code : Nat) : Bool :=
  let p := unpackPrefix code
  p.a<83 && p.b<83 && p.c<83

private theorem suffixBounds (i : Nat) :
    fits (suffixWidth i) (suffix i) ∧ 2^(suffixWidth i) ≤ 4 := by
  unfold suffixWidth suffix
  by_cases he : i=0 <;> by_cases h : i<9 <;> simp [fits,suffixWidth,he,h] <;> omega

private theorem prefixFit {code : Nat} (h : prefixBound code = true) :
    fits 7 (unpackPrefix code) := by
  simp [prefixBound] at h
  simp [fits]; omega

private theorem boxFit {code : Nat} (h : prefixBound code=true) (i : Nat) :
    (completed code i).a < 332 ∧ (completed code i).b < 332 := by
  have hs := suffixBounds i
  simp [prefixBound] at h
  have a := (hs.1).1
  have b := (hs.1).2.1
  have := hs.2
  have ha := Nat.mul_le_mul_left (unpackPrefix code).a this
  have hb := Nat.mul_le_mul_left (unpackPrefix code).b this
  simp [completed,combine]; omega

private theorem encode_ne_nil (x : Heaps) : encode 7 x ≠ [] := by simp [encode]

private theorem decode_join {code : Nat} (hb : prefixBound code=true) (i : Nat) :
    decode (encode 7 (unpackPrefix code) ++ encode (suffixWidth i) (suffix i)) = completed code i := by
  unfold decode completed
  rw [List.foldl_append,read_encode _ _ _ (prefixFit hb),read_encode _ _ _ (suffixBounds i).1]
  simp [combine]

theorem signature_eq_of_run_eq {t : Certificate} (valid : Valid t 332)
    (origin : t.value false 0 0 = 0) {m : Machine} (correct : Correct m)
    {x y : Nat} (hx : prefixBound x=true) (hy : prefixBound y=true)
    (same : m.run (encode 7 (unpackPrefix x)) = m.run (encode 7 (unpackPrefix y))) :
    signature t x = signature t y := by
  apply bits_congr
  intro i _
  let s := encode (suffixWidth i) (suffix i)
  have identify (z : Nat) (hz : prefixBound z=true) :
      m.accept (m.run (encode 7 (unpackPrefix z) ++ s)) ↔ answer t z i = true := by
    have h := correct (encode 7 (unpackPrefix z) ++ s) (by simp [encode_ne_nil])
    dsimp [s] at h
    rw [decode_join hz] at h
    rw [completion_correct valid origin true _ _ _ (boxFit hz i).1 (boxFit hz i).2] at h
    simpa [answer] using h
  have sameRun : m.run (encode 7 (unpackPrefix x) ++ s) = m.run (encode 7 (unpackPrefix y) ++ s) := by
    simpa only [Machine.run,List.foldl_append] using congrArg (fun st => s.foldl m.step st) same
  exact Bool.eq_iff_iff.2 ((identify x hx).symm.trans ((congrArg m.accept sameRun).to_iff.trans (identify y hy)))

#print axioms signature_eq_of_run_eq
end PassNim
