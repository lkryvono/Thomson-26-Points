module
public import T26.QuadRows

@[expose] public section

namespace T26.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem ax11_0 : valid normalH band11.x band11.axis = true := by decide +kernel
theorem ax11_1 : valid mixed band11.x band11.mixed = true := by decide +kernel
theorem ax11_2 : valid yellow band11.x band11.yellow = true := by decide +kernel
theorem ax11 : AxisOK band11 := axis_sound ax11_0 ax11_1 ax11_2
end T26.Quad
