import Flags31

namespace Gale
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem allFlags31 : rowData31.map (fun n => n == 1) = Array.ofFn (fun i : Fin 5456 => flag31 i.val) := by decide +kernel
end Gale
