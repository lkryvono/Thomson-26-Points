module
public import T26.R6.PlaneT

@[expose] public section
namespace T26.Wide.T
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem gate4 : B.gate 0 4 123163357795528 = true := by decide +kernel
end T26.Wide.T
