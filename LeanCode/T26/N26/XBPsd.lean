module
public import T26.N26.XB

@[expose] public section

namespace N26.XB
open Net
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem psd : CAP.BallPSD.check Z.P Z.K.D.rows Z.cols = true := by decide +kernel
end N26.XB
