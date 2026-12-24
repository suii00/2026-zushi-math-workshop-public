import ProjectedWide
import WideArmProfile
namespace PassNim.Large
open PassNim
set_option maxHeartbeats 0
theorem armSample0 : armKey projectedData (shortArm (⟨1172,597,964⟩ : Heaps)) (⟨1172,597,964⟩ : Heaps) = 0x1203 := by decide +kernel
#print axioms armSample0
theorem armSample1 : armKey projectedData (shortArm (⟨449,1145,887⟩ : Heaps)) (⟨449,1145,887⟩ : Heaps) = 0x485 := by decide +kernel
#print axioms armSample1
theorem armSample2 : armKey projectedData (shortArm (⟨825,588,1198⟩ : Heaps)) (⟨825,588,1198⟩ : Heaps) = 0x1042 := by decide +kernel
#print axioms armSample2
end PassNim.Large
