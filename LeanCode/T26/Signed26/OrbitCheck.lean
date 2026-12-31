module
public import T26.Signed26.OrbitKernel

@[expose] public section

namespace Signed26.Orbit
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_regular : regularTest = true := by decide +kernel

theorem checked_step : stepTest = true := by decide +kernel

theorem checked_slope : slopeTest = true := by decide +kernel

theorem checked_energy : energyTest = true := by decide +kernel

theorem checked_gram : gramTest = true := by decide +kernel
theorem checked_high : highTest = true := by decide +kernel
end Signed26.Orbit
