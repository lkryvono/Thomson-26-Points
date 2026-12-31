module
public import T26.ExposureData

@[expose] public section

namespace T26.Two
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem four_base : baseOk four26 = true := by decide +kernel
theorem four_free : freeOk four26 = true := by decide +kernel
theorem four_pair : pairOk four26 = true := by decide +kernel
theorem four_total : totalOk four26 = true := by decide +kernel

end T26.Two
