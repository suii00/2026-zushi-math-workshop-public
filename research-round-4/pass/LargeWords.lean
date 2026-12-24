import PassWords

namespace PassNim.Large

open PassNim

def wordHead (code : Nat) : Heaps := ⟨code/65536, (code/256)%256, code%256⟩

def prefixFits (side code : Nat) : Bool :=
  let h := wordHead code
  h.a<side && h.b<side && h.c<side

def digit (base r x : Nat) := if base ≤ x ∧ x < base+r then 2^(x-base) else 0

theorem digit_congr {r b c x y : Nat}
    (h : ∀ k<r, x=b+k ↔ y=c+k) : digit b r x = digit c r y := by
  by_cases hx : b ≤ x ∧ x < b+r
  · have hh := (h (x-b) (by omega)).1 (by omega)
    have hy : c ≤ y ∧ y < c+r := by omega
    have he : x-b=y-c := by omega
    simp [digit,hx,hy,he]
  · have hy : ¬ (c ≤ y ∧ y < c+r) := by
      intro hcy
      have hh := (h (y-c) (by omega)).2 (by omega)
      omega
    simp [digit,hx,hy]

/-- Within one pair of low coordinates there is at most one losing third height.
Store its bit in a radix-2^r digit. -/
def slab (t : Certificate) (code d index : Nat) : Nat :=
  let r := 2^d
  let p := wordHead code
  digit (p.c*r) r (t.value true (p.a*r+index/r) (p.b*r+index%r))

def digits (base : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => base * digits base f n + f n

def profile (t : Certificate) (code d : Nat) :=
  let r := 2^d
  digits (2^r) (slab t code d) (r*r)

def shortProfile (t : Certificate) (code : Nat) :=
  profile t code 0 + 2*profile t code 1 + 512*profile t code 2

theorem digits_congr {base n : Nat} {f g : Nat → Nat} (h : ∀ i<n, f i=g i) :
    digits base f n = digits base g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [digits, ih (by intro i hi; exact h i (by omega)), h n (by omega)]

private theorem suffix_answer {t : Certificate} (good : Valid t 1024)
    (origin : t.value false 0 0 = 0) {m : Machine} (correct : Correct m)
    {code d u v k : Nat} (pf : fits 8 (wordHead code))
    (su : u<2^d) (sv : v<2^d) (sk : k<2^d)
    (ba : (wordHead code).a*2^d+u < 1024) (bb : (wordHead code).b*2^d+v < 1024) :
    m.accept (m.run (encode 8 (wordHead code) ++ encode d ⟨u,v,k⟩)) ↔
      t.value true ((wordHead code).a*2^d+u) ((wordHead code).b*2^d+v) = (wordHead code).c*2^d+k := by
  have hp : encode 8 (wordHead code) ≠ [] := by simp [encode]
  have hs : fits d ⟨u,v,k⟩ := ⟨su,sv,sk⟩
  have hm := correct (encode 8 (wordHead code) ++ encode d ⟨u,v,k⟩) (by simp [hp])
  unfold decode at hm
  rw [List.foldl_append,read_encode _ _ _ pf,read_encode _ _ _ hs] at hm
  simp only [combine,Nat.zero_mul,Nat.zero_add] at hm
  exact hm.trans (completion_correct good origin true _ _ _ ba bb)

theorem profile_eq {t : Certificate} (good : Valid t 1024)
    (origin : t.value false 0 0=0) {m : Machine} (correct : Correct m)
    {side x y d : Nat} (hx : prefixFits side x=true) (hy : prefixFits side y=true)
    (width : side ≤ 256) (cap : side*2^d ≤ 1024)
    (same : m.run (encode 8 (wordHead x)) = m.run (encode 8 (wordHead y))) :
    profile t x d = profile t y d := by
  simp only [prefixFits,Bool.and_eq_true,decide_eq_true_eq] at hx hy
  apply digits_congr
  intro i hi
  let r := 2^d
  have hr : 0<r := Nat.two_pow_pos _
  have hu : i/r < r := (Nat.div_lt_iff_lt_mul hr).2 hi
  have hv : i%r < r := Nat.mod_lt _ hr
  apply digit_congr
  intro k hk
  let s := encode d ⟨i/r,i%r,k⟩
  have he : m.run (encode 8 (wordHead x) ++ s) = m.run (encode 8 (wordHead y) ++ s) := by
    simpa only [Machine.run,List.foldl_append] using congrArg (fun st => s.foldl m.step st) same
  have coord {q low : Nat} (hq : q<side) (hl : low<r) : q*r+low < 1024 := by
    have hh := Nat.mul_le_mul_right r (show q+1≤side by omega)
    rw [Nat.add_mul,Nat.one_mul] at hh
    change side*r ≤ 1024 at cap
    omega
  have fit (z : Nat) (ha : (wordHead z).a < side) (hb : (wordHead z).b < side)
      (hc : (wordHead z).c < side) : fits 8 (wordHead z) := by
    change (wordHead z).a<256 ∧ (wordHead z).b<256 ∧ (wordHead z).c<256
    omega
  have ax := suffix_answer good origin correct (fit x hx.1.1 hx.1.2 hx.2)
    hu hv hk (coord hx.1.1 hu) (coord hx.1.2 hv)
  have ay := suffix_answer good origin correct (fit y hy.1.1 hy.1.2 hy.2)
    hu hv hk (coord hy.1.1 hu) (coord hy.1.2 hv)
  exact ax.symm.trans ((congrArg m.accept he).to_iff.trans ay)

theorem short_eq {t : Certificate} (good : Valid t 1024)
    (origin : t.value false 0 0=0) {m : Machine} (correct : Correct m)
    {x y : Nat} (hx : prefixFits 256 x=true) (hy : prefixFits 256 y=true)
    (same : m.run (encode 8 (wordHead x)) = m.run (encode 8 (wordHead y))) :
    shortProfile t x = shortProfile t y := by
  unfold shortProfile
  rw [profile_eq good origin correct (d:=0) hx hy (by decide) (by decide) same,
    profile_eq good origin correct (d:=1) hx hy (by decide) (by decide) same,
    profile_eq good origin correct (d:=2) hx hy (by decide) (by decide) same]

end PassNim.Large
