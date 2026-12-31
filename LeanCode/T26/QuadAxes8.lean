module
public import T26.QuadRows

@[expose] public section

namespace T26.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ax8_0 : valid normalH band8.x band8.axis = true := by decide +kernel
theorem ax8_1 : valid mixed band8.x band8.mixed = true := by decide +kernel
theorem ax8_2 : valid yellow band8.x band8.yellow = true := by decide +kernel
theorem ax8 : AxisOK band8 := axis_sound ax8_0 ax8_1 ax8_2
end T26.Quad
