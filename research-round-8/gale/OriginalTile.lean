import PackedFlags
import FastTileCheck

namespace Gale

theorem original_tile_0_15 : validRowTile rowData31 31 0 15 = true := by
  rw [tile_of_flag rowData31 flag31 flags_match]
  exact tile_with_flag_ok

#print axioms original_tile_0_15
end Gale
