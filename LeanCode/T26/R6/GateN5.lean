module
public import T26.R6.PlaneN

@[expose] public section
namespace T26.Wide.N
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem gate5 : B.gate 1 5 118752110490990 = true := by decide +kernel
end T26.Wide.N
