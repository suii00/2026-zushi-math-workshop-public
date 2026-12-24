import PositiveTile

namespace Gale
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem positive_tile_15 : validRowTile rowData31 31 15 15 = true := by
  rw [check_original]
  decide +kernel

#print axioms positive_tile_15
end Gale
