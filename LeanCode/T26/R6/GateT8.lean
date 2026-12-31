module
public import T26.R6.PlaneT

@[expose] public section
namespace T26.Wide.T
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem gate8 : B.gate 4 8 105518535547832 = true := by decide +kernel
end T26.Wide.T
