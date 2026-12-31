module
public import T26.N26.XB

@[expose] public section

namespace N26.XB
open Net
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem size : Z.sizeOk = true := by decide +kernel
theorem chord : allB Z.chordOk Z.K.n = true := by decide +kernel
theorem lin : Z.K.linOk = true := by decide +kernel
theorem fin : Z.K.endOk = true := by decide +kernel
theorem mul : allB Z.K.gOk Z.K.nl = true := by decide +kernel
theorem fns : allB (Z.fnOk xc 3) Z.K.nl = true := by decide +kernel
end N26.XB
