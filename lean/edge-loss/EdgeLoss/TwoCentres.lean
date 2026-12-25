module

public import Mathlib

@[expose] public section

/-!
# Two groups of even size in the head of a solitaire board

TwoCentres.md projects a game onto a centre, the two neighbours, and
two integral scores. Each side has six local states: occupation of the
neighbour times (even score, odd score, unopened). Here we check the
finite potential inequalities and lift them to arbitrary numbers of
steps and unbounded, possibly negative scores. A zero-cost decrement
accounts for any slack in a local score bound.
-/

namespace EdgeLoss.TwoCentres

abbrev Side := Fin 6
abbrev Mode := Fin 3

structure Frame where
  locked : Bool
  centre : Bool
  left : Side
  right : Side

def Frame.code (s : Frame) : ℕ :=
  72 * s.locked.toNat + 36 * s.centre.toNat + 6 * s.left.val + s.right.val

def leftFactor (m : Mode) : ℤ := if m == 0 then 1 else 2
def rightFactor (m : Mode) : ℤ := if m == 1 then 2 else 1

/-- Packed potential values, offset by 6, five bits per frame.
Generated independently from the game proof. Only local verification matters. -/
def numbers (m : Mode) : ℕ :=
  match m.val with
  | 0 => 0xd10c42949a418e53214849c86418e529d27520a539506210c43949a210a3310c639484318e5394e7418a3294c4210c539484294c4314e7418a5398e63990749ca4318e520ca531063290a4294e6398a4314c5314e641884314c5
  | 1 => 0xd08c22105a51904329ca6204651904221887288441146108c24105a10880308c641042319044110851880210c210882208421846120ce53944128ca320ce53944128ca3104611842110040188c43102020882188c43102020882
  | _ => 0xd0ca32107a394c43ad2752067394c42a569628a53950618ca33107a18c8238ce531863394c649527420a128c8418ca431063210a32910639462310a32910639462310a31888428c4220c8320ce53104128c8220ce53104128c82

def potential (m : Mode) (s : Frame) : ℤ :=
  ((numbers m >>> (5 * s.code) % 32 : ℕ) : ℤ) - 6

structure Change where
  ok : Bool
  next : Frame
  pay : ℤ
  gainL : ℤ
  gainR : ℤ

/-- The first four rules on each side are slack, yxe, xya, exy.
Next comes ayx and finally S or R. The top rules are F or E, and
the jump across the centre. Neither side has an upper bound on its score. -/
def move (special : Bool) (s : Frame) (k : Fin 14) : Change :=
  let e := s.centre
  let t := s.locked
  let i := s.left
  let j := s.right
  if k == 0 then
    ⟨!e || !t, ⟨false, !e, i, j⟩, if e then 0 else 1, 0, 0⟩
  else if k == 1 then
    ⟨e && i.val % 2 != j.val % 2,
      ⟨t, false, Fin.ofNat 6 (i.val ^^^ 1), Fin.ofNat 6 (j.val ^^^ 1)⟩, 0, 0, 0⟩
  else
    let right := decide (8 ≤ k.val)
    let u := if right then j.val else i.val
    let x := u % 2 == 1
    let fresh := decide (4 ≤ u)
    let odd := fresh || u / 2 == 1
    let flip := if odd then 0 else 2
    let make (ok lock centre : Bool) (v : ℕ) (pay gain : ℤ) : Change :=
      if right then ⟨ok, ⟨lock, centre, i, Fin.ofNat 6 v⟩, pay, 0, gain⟩
      else ⟨ok, ⟨lock, centre, Fin.ofNat 6 v, j⟩, pay, gain, 0⟩
    match (k.val - 2) % 6 with
    | 0 => make (!fresh) t e (u ^^^ 2) 0 (-1)
    | 1 => make (x && !e) t true flip 0 (-1)
    | 2 => make (x && !fresh) t e flip 0 1
    | 3 => make (x && !fresh && e) t false flip 0 1
    | 4 =>
      if special && right && fresh then make (!x) t e 1 0 (-3)
      else make (!x) t e (if odd then 3 else 1) 0 (-2)
    | _ => make (e && (!t || !x)) false false (u ^^^ 1) (if x then -1 else 1) 0

/-- A score is charged once in mode 0, twice in mode 1.
Mode 2 doubles only the first score, with a different second arm table. -/
def test (m : Mode) (s : Frame) (k : Fin 14) : Bool :=
  let r := move (m == 2) s k
  !r.ok || decide (potential m r.next + leftFactor m * r.gainL + rightFactor m * r.gainR
      ≤ potential m s + r.pay)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
private theorem local_checks :
    ∀ (m : Mode) (t e : Bool) (i j : Side) (k : Fin 14),
      test m ⟨t, e, i, j⟩ k = true := by
  decide +kernel

structure State where
  frame : Frame
  cost : ℤ
  L : ℤ
  R : ℤ

def start (k : Fin 6) : State :=
  match k.val with
  | 0 => ⟨⟨false, true, 5, 5⟩, 0, 1, 1⟩
  | 1 => ⟨⟨true, false, 5, 5⟩, 0, 1, 1⟩
  | 2 => ⟨⟨true, true, 5, 4⟩, 0, 1, 1⟩
  | 3 => ⟨⟨true, true, 4, 5⟩, 0, 1, 1⟩
  | 4 => ⟨⟨true, true, 5, 1⟩, 0, 1, 0⟩
  | _ => ⟨⟨true, true, 1, 5⟩, 0, 0, 1⟩

def Step (special : Bool) (s t : State) : Prop :=
  ∃ k : Fin 14, let r := move special s.frame k
                r.ok = true ∧
                t = ⟨r.next, s.cost + r.pay, s.L + r.gainL, s.R + r.gainR⟩

def Reach (special : Bool) (s : State) : Prop :=
  ∃ k, Relation.ReflTransGen (Step special) (start k) s

theorem invariant (m : Mode) (s : State) (hs : Reach (m == 2) s) :
    potential m s.frame + leftFactor m * s.L + rightFactor m * s.R ≤ s.cost := by
  obtain ⟨k, p⟩ := hs
  induction p with
  | refl =>
    exact (by decide +kernel : ∀ (u : Mode) (i : Fin 6),
        potential u (start i).frame + leftFactor u * (start i).L +
          rightFactor u * (start i).R ≤ (start i).cost) m k
  | @tail a b _ step ih =>
    obtain ⟨j, ok, rfl⟩ := step
    have ht := local_checks m a.frame.locked a.frame.centre a.frame.left a.frame.right j
    have h : potential m (move (m == 2) a.frame j).next +
        leftFactor m * (move (m == 2) a.frame j).gainL +
        rightFactor m * (move (m == 2) a.frame j).gainR ≤
          potential m a.frame + (move (m == 2) a.frame j).pay := by
      simpa [test, ok] using ht
    dsimp only
    rw [mul_add, mul_add]
    omega

private theorem ordinary_ends :
    ∀ (t e : Bool) (i j : Side), i.val ≤ 1 → j.val ≤ 1 →
      (e = true → i.val + j.val = 0) →
      4 * ((e.toNat : ℤ) + i.val + j.val) - 8 ≤ potential 1 ⟨t,e,i,j⟩ ∧
      (e = false → 2 * ((i.val : ℤ) + j.val) - 2 ≤ potential 0 ⟨t,e,i,j⟩) := by
  decide +kernel

/-- Neither secondary centre is occupied. The final sum identity counts
the excess number of pegs over 3/2 per arm plus two. -/
theorem ordinary (s : State) (d : ℤ) (hs : Reach false s)
    (hl : s.frame.left.val ≤ 1) (hr : s.frame.right.val ≤ 1)
    (he : s.frame.centre = true → s.frame.left.val + s.frame.right.val = 0)
    (total : s.L + s.R + 2 * ((s.frame.centre.toNat : ℤ) + s.frame.left.val +
        s.frame.right.val) = 4 + 2*d) :
    4*d ≤ s.cost ∧ (s.frame.centre = false → 2 + 2*d ≤ s.cost) := by
  have high : potential 1 s.frame + 2 * s.L + 2 * s.R ≤ s.cost := invariant 1 s hs
  have low : potential 0 s.frame + 1 * s.L + 1 * s.R ≤ s.cost := invariant 0 s hs
  obtain ⟨a,b⟩ := ordinary_ends _ _ _ _ hl hr he
  change _ ≤ potential 1 s.frame at a
  change _ → _ ≤ potential 0 s.frame at b
  constructor
  · omega
  intro e
  have h := b e
  have hz : s.frame.centre.toNat = 0 := by simp [e]
  omega

private theorem special_ends :
    ∀ (t e : Bool) (i : Side), i.val ≤ 1 → (e = true → i.val = 0) →
      4 * ((e.toNat : ℤ) + i.val) - 7 + (if e then 0 else 2) ≤
        potential 2 ⟨t,e,i,2⟩ := by decide +kernel

/-- The second secondary centre is occupied. Every adjacent arm then
has at most one peg, so its group's score is at most minus one. -/
theorem special (s : State) (d : ℤ) (hs : Reach true s)
    (hl : s.frame.left.val ≤ 1) (hr : s.frame.right = 2)
    (he : s.frame.centre = true → s.frame.left.val = 0)
    (bound : s.R ≤ -1)
    (total : s.L + s.R + 2 * ((s.frame.centre.toNat : ℤ) + s.frame.left.val)
        = 3 + 2*d) :
    4*d + (if s.frame.centre then 0 else 2) ≤ s.cost := by
  have high : potential 2 s.frame + 2 * s.L + 1 * s.R ≤ s.cost := invariant 2 s hs
  have h := special_ends s.frame.locked _ _ hl he
  rw [← hr] at h
  change _ ≤ potential 2 s.frame at h
  omega

end EdgeLoss.TwoCentres
