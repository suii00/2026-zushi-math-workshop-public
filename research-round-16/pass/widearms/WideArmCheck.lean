import WideArmProfile

namespace PassNim.Large
open PassNim

def head11 (code : Nat) : Heaps := ⟨code / 2^22, (code / 2^11) % 2^11, code % 2^11⟩

def wideFits (h : Heaps) : Bool :=
  let permuted := toTable (shortArm h) h
  h.a < 2048 && h.b < 2048 && h.c < 2048 && permuted.a < 1024 && permuted.b < 1024

def armRecordCut (entry : Nat) : Nat := entry % 2^21
def armRecordCode (entry : Nat) : Nat := (entry / 2^21) % 2^33
def armRecordRank (entry : Nat) : Nat := entry / 2^54

/-- A record gives an archive-order gap between consecutive old response keys. -/
def wideArmCheck (t : Certificate) (base : Nat → Nat) (baseCount : Nat)
    (entries : Nat → Nat) (total i : Nat) : Bool :=
  forceNat (entries i) fun entry =>
  let h := head11 (armRecordCode entry)
  let k := armRecordRank entry
  let cut := armRecordCut entry
  wideFits h && armKey t (shortArm h) h == k && cut ≤ baseCount &&
    (cut == 0 || short10Rank (base (cut-1)) < k) &&
    (cut == baseCount || k < short10Rank (base cut)) &&
    (i+1 >= total || k < armRecordRank (entries (i+1)))

end PassNim.Large
