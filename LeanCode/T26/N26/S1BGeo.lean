module
public import T26.N26.S1B

@[expose] public section

namespace N26.S1B
open Net
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem size : Z.sizeOk = true := by decide +kernel
theorem chord : allB Z.chordOk Z.K.n = true := by decide +kernel
theorem lin : Z.K.linOk = true := by decide +kernel
theorem fin : Z.K.endOk = true := by decide +kernel
theorem mul : allB Z.K.gOk Z.K.nl = true := by decide +kernel
theorem fns : allB (Z.fnOk xc 3) Z.K.nl = true := by decide +kernel
theorem cube : allB Z.cubeOk Z.nc = true := by decide +kernel
theorem force : allB Z.forceOk Z.K.n = true := by decide +kernel
theorem nu : Z.nuOk = true := by decide +kernel
theorem energy : Z.energyOk = true := by decide +kernel
end N26.S1B
