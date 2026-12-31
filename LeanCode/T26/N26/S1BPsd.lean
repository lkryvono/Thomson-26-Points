module
public import T26.N26.S1B

@[expose] public section

namespace N26.S1B
open Net
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem psd : CAP.BallPSD.check Z.P Z.K.D.rows Z.cols = true := by decide +kernel
end N26.S1B
