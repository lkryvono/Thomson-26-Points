module
public import T26.R6.PlaneT

@[expose] public section
namespace T26.Wide.T
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem gate6 : B.gate 2 6 114341208620852 = true := by decide +kernel
end T26.Wide.T
