import Codes31

namespace Gale
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem all_codes_small : rowData31.toList.all (· < 64) = true := by decide +kernel
theorem codes_agree : packRows rowData31.toList = packedCodes31 := by decide +kernel
theorem lookup_code (i : Nat) : rowData31.getD i 0 = digit6 packedCodes31 i := by
  simpa only [Array.getElem?_toList,← Array.getD_eq_getD_getElem?,codes_agree] using
    digit6_lookup rowData31.toList all_codes_small i

def classifyWith (read : Nat → Nat) (x : Pos) : Bool :=
  if terminal x then true else if x.a = 0 then
    if x.b = 0 then false else read (tripleRank x.b x.c x.d) = 1
  else read (tripleRank x.a x.b x.c) = x.d + 2

def checkTile (read : Nat → Nat) (a b : Nat) : Bool :=
  (tileCandidates 31 a b).all fun x =>
    decide (classifyWith read x =
      if terminal x then true else (sortedMoves x).all (fun y => !classifyWith read y))

theorem check_original (a b : Nat) :
    validRowTile rowData31 31 a b = checkTile (digit6 packedCodes31) a b := by
  change checkTile (fun i => rowData31.getD i 0) a b = _
  rw [funext lookup_code]

theorem positive_tile_30 : validRowTile rowData31 31 30 30 = true := by
  rw [check_original]
  decide +kernel

#print axioms lookup_code
#print axioms positive_tile_30
end Gale
