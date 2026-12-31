module
public import T26.ExposureData

@[expose] public section

namespace T26.Two
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem four_side123 : side1Ok four26 ec23 = true := by decide +kernel
theorem four_side223 : side2Ok four26 ec23 = true := by decide +kernel
theorem four_cross23 : crossOk four26 ec23 = true := by decide +kernel

end T26.Two
