import FastTile
import Flags31
namespace Gale
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tile_with_flag_ok : tileWithFlag rowData31 flag31 31 0 15 = true := by decide +kernel
#print axioms tile_with_flag_ok
end Gale
