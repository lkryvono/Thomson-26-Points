module
public import T26.ExposureData

@[expose] public section

namespace T26.Two
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem four_side18 : side1Ok four26 ec8 = true := by decide +kernel
theorem four_side28 : side2Ok four26 ec8 = true := by decide +kernel
theorem four_cross8 : crossOk four26 ec8 = true := by decide +kernel

end T26.Two
